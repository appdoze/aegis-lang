use crate::ast::*;
use crate::lexer::{tokenize, Token, TokenKind};
use crate::span::{Diagnostic, Span};
use std::collections::{BTreeMap, BTreeSet};

pub fn parse_program(src: &str) -> Result<Program, Diagnostic> {
    let tokens = tokenize(src)?;
    let mut p = Parser { tokens, pos: 0 };
    let mut items = Vec::new();
    while !p.at_eof() {
        items.push(p.parse_item()?);
    }
    Ok(Program { items })
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn peek_next(&self) -> Option<&Token> {
        self.tokens.get(self.pos + 1)
    }

    fn at_eof(&self) -> bool {
        matches!(self.peek().kind, TokenKind::Eof)
    }

    fn bump(&mut self) -> Token {
        let t = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        t
    }

    fn expect(&mut self, expected: &TokenKind, label: &str) -> Result<Token, Diagnostic> {
        if &self.peek().kind == expected {
            Ok(self.bump())
        } else {
            Err(Diagnostic::error(
                "E_PARSE_EXPECTED",
                "parse",
                self.peek().span,
                format!("expected {}, found {:?}", label, self.peek().kind),
            ))
        }
    }

    fn eat(&mut self, kind: &TokenKind) -> bool {
        if &self.peek().kind == kind {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect_ident(&mut self, label: &str) -> Result<(String, Span), Diagnostic> {
        let t = self.peek().clone();
        if let TokenKind::Ident(s) = t.kind {
            self.bump();
            Ok((s, t.span))
        } else {
            Err(Diagnostic::error(
                "E_PARSE_IDENT",
                "parse",
                t.span,
                format!("expected {}, found {:?}", label, t.kind),
            ))
        }
    }

    fn parse_item(&mut self) -> Result<Item, Diagnostic> {
        let attrs = self.parse_attributes()?;
        match self.peek().kind {
            TokenKind::Import => self.parse_import(),
            TokenKind::Type => self.parse_type_alias().map(Item::TypeAlias),
            TokenKind::Struct => self.parse_struct(attrs.layout_binary).map(Item::StructDef),
            TokenKind::Enum => self.parse_enum(attrs.packed_enum).map(Item::EnumDef),
            TokenKind::Trait => self.parse_trait().map(Item::TraitDef),
            TokenKind::Impl => self.parse_impl().map(Item::ImplBlock),
            TokenKind::Fn => self
                .parse_fn(attrs.tier, attrs.checkfree, attrs.checked_overflow)
                .map(Item::Function),
            TokenKind::Spec => self
                .parse_spec_fn(attrs.tier, attrs.checkfree, attrs.checked_overflow)
                .map(Item::SpecFn),
            TokenKind::Extern => self.parse_extern_fn().map(Item::ExternFn),
            TokenKind::Model => self.parse_model().map(Item::ModelCheck),
            _ => Err(Diagnostic::error(
                "E_PARSE_ITEM",
                "parse",
                self.peek().span,
                format!("unexpected token {:?} at top-level", self.peek().kind),
            )),
        }
    }

    fn parse_attributes(&mut self) -> Result<ParsedAttrs, Diagnostic> {
        let mut attrs = ParsedAttrs::default();
        while self.eat(&TokenKind::Hash) {
            self.expect(&TokenKind::LBracket, "'['")?;
            let (attr, span) = self.expect_ident("attribute name")?;
            // Optional `(arg)` e.g. `#[layout(binary)]`
            let mut arg_opt = None;
            if self.eat(&TokenKind::LParen) {
                let (a, _) = self.expect_ident("attribute argument")?;
                self.expect(&TokenKind::RParen, "')'")?;
                arg_opt = Some(a);
            }
            self.expect(&TokenKind::RBracket, "']'")?;
            match (attr.as_str(), arg_opt.as_deref()) {
                ("safe", _) => attrs.tier = VerifyTier::L0Safe,
                ("tested" | "model_check" | "proptest", _) => attrs.tier = VerifyTier::L1Tested,
                ("contract", _) => attrs.tier = VerifyTier::L2Contract,
                ("verified", _) => attrs.tier = VerifyTier::L3Verified,
                ("verified_binary", _) => attrs.tier = VerifyTier::L3VerifiedBinary,
                ("checkfree", _) => {
                    attrs.checkfree = true;
                    if attrs.tier < VerifyTier::L2Contract {
                        attrs.tier = VerifyTier::L2Contract;
                    }
                }
                ("checked_overflow", _) => {
                    attrs.checked_overflow = true;
                    if attrs.tier < VerifyTier::L2Contract {
                        attrs.tier = VerifyTier::L2Contract;
                    }
                }
                ("layout_binary", _) | ("layout", Some("binary")) => attrs.layout_binary = true,
                ("packed_enum", _) => attrs.packed_enum = true,
                (other, _) => {
                    return Err(Diagnostic::error(
                        "E_PARSE_ATTR",
                        "parse",
                        span,
                        format!(
                            "unknown attribute '#[{}]' (expected safe, tested, proptest, contract, verified, verified_binary, checkfree, checked_overflow, layout_binary, packed_enum)",
                            other
                        ),
                    ));
                }
            };
        }
        Ok(attrs)
    }

    fn parse_import(&mut self) -> Result<Item, Diagnostic> {
        let kw = self.expect(&TokenKind::Import, "'import'")?;
        let tok = self.peek().clone();
        let path = match tok.kind {
            TokenKind::StrLit(s) => {
                self.bump();
                s
            }
            _ => {
                return Err(Diagnostic::error(
                    "E_PARSE_IMPORT",
                    "parse",
                    tok.span,
                    "expected quoted module path after `import` (e.g. import \"math.ag\";)",
                ));
            }
        };
        self.eat(&TokenKind::Semi);
        Ok(Item::Import { path, span: kw.span })
    }

    fn parse_type_params(&mut self) -> Result<Vec<String>, Diagnostic> {
        let mut params = Vec::new();
        if self.eat(&TokenKind::Lt) {
            while !matches!(self.peek().kind, TokenKind::Gt | TokenKind::Eof) {
                let (tp, _) = self.expect_ident("type parameter")?;
                params.push(tp);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::Gt, "'>'")?;
        }
        Ok(params)
    }

    fn parse_type_alias(&mut self) -> Result<TypeAlias, Diagnostic> {
        let kw = self.expect(&TokenKind::Type, "'type'")?;
        let (name, _) = self.expect_ident("type name")?;
        self.expect(&TokenKind::Eq, "'='")?;
        let base = self.parse_type()?;
        let refinement = if self.eat(&TokenKind::Where) {
            Some(self.parse_expr()?)
        } else {
            None
        };
        self.eat(&TokenKind::Semi);
        Ok(TypeAlias {
            name,
            base,
            refinement,
            span: kw.span,
        })
    }

    fn parse_struct(&mut self, layout_binary: bool) -> Result<StructDef, Diagnostic> {
        let kw = self.expect(&TokenKind::Struct, "'struct'")?;
        let (name, _) = self.expect_ident("struct name")?;
        let type_params = self.parse_type_params()?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut fields = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let (fname, fspan) = self.expect_ident("field name")?;
            self.expect(&TokenKind::Colon, "':'")?;
            let fty = self.parse_type()?;
            fields.push((fname, fty, fspan));
            self.eat(&TokenKind::Comma);
        }
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(StructDef {
            layout_binary,
            name,
            type_params,
            fields,
            span: kw.span,
        })
    }

    fn parse_enum(&mut self, packed: bool) -> Result<EnumDef, Diagnostic> {
        let kw = self.expect(&TokenKind::Enum, "'enum'")?;
        let (name, _) = self.expect_ident("enum name")?;
        let type_params = self.parse_type_params()?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut variants = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let (vname, vspan) = self.expect_ident("variant name")?;
            let mut fields = Vec::new();
            if self.eat(&TokenKind::LParen) {
                while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
                    fields.push(self.parse_type()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "')'")?;
            }
            variants.push(EnumVariantDef {
                name: vname,
                fields,
                span: vspan,
            });
            self.eat(&TokenKind::Comma);
        }
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(EnumDef {
            packed,
            name,
            type_params,
            variants,
            span: kw.span,
        })
    }

    fn parse_trait(&mut self) -> Result<TraitDef, Diagnostic> {
        let kw = self.expect(&TokenKind::Trait, "'trait'")?;
        let (name, _) = self.expect_ident("trait name")?;
        let type_params = self.parse_type_params()?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut methods = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let mkw = self.expect(&TokenKind::Fn, "'fn'")?;
            let (mname, _) = self.expect_ident("trait method name")?;
            let params = self.parse_params()?;
            let ret_ty = if self.eat(&TokenKind::Arrow) {
                self.parse_type()?
            } else {
                TypeExpr::Unit
            };
            self.eat(&TokenKind::Semi);
            methods.push(TraitMethodSig {
                name: mname,
                params,
                ret_ty,
                span: mkw.span,
            });
        }
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(TraitDef {
            name,
            type_params,
            methods,
            span: kw.span,
        })
    }

    fn parse_impl(&mut self) -> Result<ImplBlock, Diagnostic> {
        let kw = self.expect(&TokenKind::Impl, "'impl'")?;
        let (first, _) = self.expect_ident("trait or type name")?;
        let (trait_name, target_type) = if self.eat(&TokenKind::For) {
            let (tgt, _) = self.expect_ident("target type")?;
            (Some(first), tgt)
        } else {
            (None, first)
        };
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut methods = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            let ma = self.parse_attributes()?;
            methods.push(self.parse_fn(ma.tier, ma.checkfree, ma.checked_overflow)?);
        }
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(ImplBlock {
            trait_name,
            target_type,
            methods,
            span: kw.span,
        })
    }

    fn parse_fn(
        &mut self,
        mut tier: VerifyTier,
        checkfree: bool,
        checked_overflow: bool,
    ) -> Result<Function, Diagnostic> {
        let kw = self.expect(&TokenKind::Fn, "'fn'")?;
        let (name, _) = self.expect_ident("function name")?;
        let type_params = self.parse_type_params()?;
        let params = self.parse_params()?;
        let ret_ty = if self.eat(&TokenKind::Arrow) {
            self.parse_type()?
        } else {
            TypeExpr::Unit
        };
        let clauses = self.parse_clauses()?;
        // Automatically promote to L2Contract if contracts are present on an unannotated function
        if tier == VerifyTier::L0Safe && (!clauses.requires.is_empty() || !clauses.ensures.is_empty()) {
            tier = VerifyTier::L2Contract;
        }
        let body = self.parse_block()?;
        Ok(Function {
            tier,
            checkfree,
            checked_overflow,
            name,
            type_params,
            params,
            ret_ty,
            effects: clauses.effects,
            forbidden_effects: clauses.forbidden_effects,
            resource_limits: clauses.resource_limits,
            raises: clauses.raises,
            requires: clauses.requires,
            ensures: clauses.ensures,
            body,
            span: kw.span,
        })
    }

    fn parse_spec_fn(
        &mut self,
        mut tier: VerifyTier,
        checkfree: bool,
        checked_overflow: bool,
    ) -> Result<SpecFn, Diagnostic> {
        let kw = self.expect(&TokenKind::Spec, "'spec'")?;
        self.expect(&TokenKind::Fn, "'fn'")?;
        let (name, _) = self.expect_ident("spec function name")?;
        let _ = self.parse_type_params()?;
        let params = self.parse_params()?;
        let ret_ty = if self.eat(&TokenKind::Arrow) {
            self.parse_type()?
        } else {
            TypeExpr::Unit
        };
        let clauses = self.parse_clauses()?;
        self.eat(&TokenKind::Semi);
        if tier == VerifyTier::L0Safe && (!clauses.requires.is_empty() || !clauses.ensures.is_empty()) {
            tier = VerifyTier::L2Contract;
        }
        Ok(SpecFn {
            tier,
            checkfree,
            checked_overflow,
            name,
            params,
            ret_ty,
            effects: clauses.effects,
            requires: clauses.requires,
            ensures: clauses.ensures,
            span: kw.span,
        })
    }

    fn parse_extern_fn(&mut self) -> Result<ExternFn, Diagnostic> {
        let kw = self.expect(&TokenKind::Extern, "'extern'")?;
        let abi = match self.peek().kind.clone() {
            TokenKind::StrLit(s) => {
                self.bump();
                s
            }
            _ => "rust".to_string(),
        };
        self.expect(&TokenKind::Fn, "'fn'")?;
        let (name, _) = self.expect_ident("extern function name")?;
        let _ = self.parse_type_params()?;
        let params = self.parse_params()?;
        let ret_ty = if self.eat(&TokenKind::Arrow) {
            self.parse_type()?
        } else {
            TypeExpr::Unit
        };
        let clauses = self.parse_clauses()?;
        self.eat(&TokenKind::Semi);
        Ok(ExternFn {
            abi,
            name,
            params,
            ret_ty,
            effects: clauses.effects,
            requires: clauses.requires,
            ensures: clauses.ensures,
            span: kw.span,
        })
    }

    fn parse_model(&mut self) -> Result<ModelCheckSpec, Diagnostic> {
        let kw = self.expect(&TokenKind::Model, "'model'")?;
        let (name, _) = self.expect_ident("model name")?;
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut state_vars = Vec::new();
        let mut actions = Vec::new();
        let mut invariants = Vec::new();

        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            match self.peek().kind {
                TokenKind::State => {
                    self.bump();
                    self.expect(&TokenKind::LBrace, "'{'")?;
                    while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
                        let (vname, vspan) = self.expect_ident("state var")?;
                        self.expect(&TokenKind::Colon, "':'")?;
                        let vty = self.parse_type()?;
                        self.expect(&TokenKind::Eq, "'='")?;
                        let init = self.parse_expr()?;
                        state_vars.push((vname, vty, init, vspan));
                        self.eat(&TokenKind::Comma);
                    }
                    self.expect(&TokenKind::RBrace, "'}'")?;
                }
                TokenKind::Action => {
                    let act_kw = self.bump();
                    let (aname, _) = self.expect_ident("action name")?;
                    let guard = if self.eat(&TokenKind::When) {
                        self.expect(&TokenKind::LBrace, "'{'")?;
                        let g = self.parse_expr()?;
                        self.expect(&TokenKind::RBrace, "'}'")?;
                        Some(g)
                    } else {
                        None
                    };
                    let body = self.parse_block()?;
                    actions.push(ModelAction {
                        name: aname,
                        guard,
                        body,
                        span: act_kw.span,
                    });
                }
                TokenKind::Invariant => {
                    self.bump();
                    self.expect(&TokenKind::LBrace, "'{'")?;
                    let inv = self.parse_expr()?;
                    self.expect(&TokenKind::RBrace, "'}'")?;
                    invariants.push(inv);
                }
                _ => {
                    return Err(Diagnostic::error(
                        "E_PARSE_MODEL",
                        "parse",
                        self.peek().span,
                        format!("unexpected token {:?} inside model block", self.peek().kind),
                    ));
                }
            }
        }
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(ModelCheckSpec {
            name,
            state_vars,
            actions,
            invariants,
            span: kw.span,
        })
    }

    fn parse_params(&mut self) -> Result<Vec<Param>, Diagnostic> {
        self.expect(&TokenKind::LParen, "'('")?;
        let mut params = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
            let span = self.peek().span;
            let mode = if self.eat(&TokenKind::Mut) {
                ParamMode::Mut
            } else if self.eat(&TokenKind::Move) {
                ParamMode::Move
            } else {
                ParamMode::Borrow
            };
            let (name, _) = self.expect_ident("parameter name")?;
            self.expect(&TokenKind::Colon, "':'")?;
            let ty = self.parse_type()?;
            params.push(Param {
                mode,
                name,
                ty,
                span,
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "')'")?;
        Ok(params)
    }

    fn parse_type(&mut self) -> Result<TypeExpr, Diagnostic> {
        match self.peek().kind.clone() {
            TokenKind::I64 => {
                self.bump();
                Ok(TypeExpr::Int)
            }
            TokenKind::U64 => {
                self.bump();
                Ok(TypeExpr::UInt)
            }
            TokenKind::Bool => {
                self.bump();
                Ok(TypeExpr::Bool)
            }
            TokenKind::Str => {
                self.bump();
                Ok(TypeExpr::Str)
            }
            TokenKind::LParen => {
                self.bump();
                self.expect(&TokenKind::RParen, "')'")?;
                Ok(TypeExpr::Unit)
            }
            TokenKind::View => {
                self.bump();
                Ok(TypeExpr::View(Box::new(self.parse_type()?)))
            }
            TokenKind::Mut => {
                self.bump();
                self.expect(&TokenKind::LBracket, "'[' after `mut` in type")?;
                let inner = self.parse_type()?;
                self.expect(&TokenKind::RBracket, "']'")?;
                Ok(TypeExpr::MutSlice(Box::new(inner)))
            }
            TokenKind::LBracket => {
                self.bump();
                let inner = self.parse_type()?;
                self.expect(&TokenKind::RBracket, "']'")?;
                Ok(TypeExpr::Slice(Box::new(inner)))
            }
            TokenKind::Ident(n) => {
                self.bump();
                match n.as_str() {
                    "u8" => return Ok(TypeExpr::FixedInt { signed: false, bits: 8 }),
                    "u16" => return Ok(TypeExpr::FixedInt { signed: false, bits: 16 }),
                    "u32" => return Ok(TypeExpr::FixedInt { signed: false, bits: 32 }),
                    "i8" => return Ok(TypeExpr::FixedInt { signed: true, bits: 8 }),
                    "i16" => return Ok(TypeExpr::FixedInt { signed: true, bits: 16 }),
                    "i32" => return Ok(TypeExpr::FixedInt { signed: true, bits: 32 }),
                    "u16le" => return Ok(TypeExpr::EndianInt { bits: 16, big_endian: false }),
                    "u16be" => return Ok(TypeExpr::EndianInt { bits: 16, big_endian: true }),
                    "u32le" => return Ok(TypeExpr::EndianInt { bits: 32, big_endian: false }),
                    "u32be" => return Ok(TypeExpr::EndianInt { bits: 32, big_endian: true }),
                    "u64le" => return Ok(TypeExpr::EndianInt { bits: 64, big_endian: false }),
                    "u64be" => return Ok(TypeExpr::EndianInt { bits: 64, big_endian: true }),
                    "f32" => return Ok(TypeExpr::Float(32)),
                    "f64" => return Ok(TypeExpr::Float(64)),
                    "u8x16" => return Ok(TypeExpr::Simd { elem: "u8".into(), lanes: 16 }),
                    "u8x32" => return Ok(TypeExpr::Simd { elem: "u8".into(), lanes: 32 }),
                    "i64x4" => return Ok(TypeExpr::Simd { elem: "i64".into(), lanes: 4 }),
                    "Untrusted" => {
                        self.expect(&TokenKind::Lt, "'<' after Untrusted")?;
                        let inner = self.parse_type()?;
                        self.expect(&TokenKind::Gt, "'>'")?;
                        return Ok(TypeExpr::Untrusted(Box::new(inner)));
                    }
                    _ => {}
                }
                if self.eat(&TokenKind::Lt) {
                    let mut args = Vec::new();
                    while !matches!(self.peek().kind, TokenKind::Gt | TokenKind::Eof) {
                        args.push(self.parse_type()?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::Gt, "'>'")?;
                    Ok(TypeExpr::Generic(n, args))
                } else {
                    Ok(TypeExpr::Named(n))
                }
            }
            other => Err(Diagnostic::error(
                "E_PARSE_TYPE",
                "parse",
                self.peek().span,
                format!("expected type, found {:?}", other),
            )),
        }
    }

    fn parse_clauses(&mut self) -> Result<ParsedClauses, Diagnostic> {
        let mut out = ParsedClauses::default();
        loop {
            match self.peek().kind {
                TokenKind::Needs => {
                    self.bump();
                    self.expect(&TokenKind::LBrace, "'{'")?;
                    while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
                        if self.eat(&TokenKind::Bang) {
                            let (eff, _) = self.expect_ident("forbidden effect name")?;
                            out.forbidden_effects.insert(eff);
                        } else {
                            let (eff, _) = self.expect_ident("effect name")?;
                            if self.eat(&TokenKind::LParen) {
                                // Resource effect limit: e.g. `Fuel(10000)` or `Alloc(65536)`
                                if let TokenKind::IntLit(lim) = self.peek().kind {
                                    self.bump();
                                    out.resource_limits.insert(eff.clone(), lim);
                                }
                                self.expect(&TokenKind::RParen, "')'")?;
                            }
                            out.effects.insert(eff);
                        }
                        self.eat(&TokenKind::Comma);
                    }
                    self.expect(&TokenKind::RBrace, "'}'")?;
                }
                TokenKind::Raises => {
                    self.bump();
                    self.expect(&TokenKind::LBrace, "'{'")?;
                    while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
                        let (err_ty, _) = self.expect_ident("error type")?;
                        out.raises.push(err_ty);
                        self.eat(&TokenKind::Comma);
                    }
                    self.expect(&TokenKind::RBrace, "'}'")?;
                }
                TokenKind::Requires => {
                    self.bump();
                    self.expect(&TokenKind::LBrace, "'{'")?;
                    out.requires.push(self.parse_expr()?);
                    self.expect(&TokenKind::RBrace, "'}'")?;
                }
                TokenKind::Ensures => {
                    self.bump();
                    self.expect(&TokenKind::LBrace, "'{'")?;
                    out.ensures.push(self.parse_expr()?);
                    self.expect(&TokenKind::RBrace, "'}'")?;
                }
                _ => break,
            }
        }
        Ok(out)
    }

    fn parse_block(&mut self) -> Result<Vec<Stmt>, Diagnostic> {
        self.expect(&TokenKind::LBrace, "'{'")?;
        let mut stmts = Vec::new();
        while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
            stmts.push(self.parse_stmt()?);
        }
        self.expect(&TokenKind::RBrace, "'}'")?;
        Ok(stmts)
    }

    fn parse_stmt(&mut self) -> Result<Stmt, Diagnostic> {
        let span = self.peek().span;
        match self.peek().kind.clone() {
            TokenKind::Let => {
                self.bump();
                let mutable = self.eat(&TokenKind::Mut);
                let (name, _) = self.expect_ident("variable name")?;
                let ty = if self.eat(&TokenKind::Colon) {
                    Some(self.parse_type()?)
                } else {
                    None
                };
                self.expect(&TokenKind::Eq, "'='")?;
                let value = self.parse_expr()?;
                self.eat(&TokenKind::Semi);
                Ok(Stmt::Let {
                    mutable,
                    name,
                    ty,
                    value,
                    span,
                })
            }
            TokenKind::Return => {
                self.bump();
                let value = if matches!(self.peek().kind, TokenKind::Semi | TokenKind::RBrace) {
                    None
                } else {
                    Some(self.parse_expr()?)
                };
                self.eat(&TokenKind::Semi);
                Ok(Stmt::Return { value, span })
            }
            TokenKind::Assert => {
                self.bump();
                let cond = self.parse_expr()?;
                self.eat(&TokenKind::Semi);
                Ok(Stmt::Assert { cond, span })
            }
            TokenKind::Assume => {
                self.bump();
                let cond = self.parse_expr()?;
                self.eat(&TokenKind::Semi);
                Ok(Stmt::Assume { cond, span })
            }
            TokenKind::If => {
                self.bump();
                let cond = self.parse_expr()?;
                let then_body = self.parse_block()?;
                let else_body = if self.eat(&TokenKind::Else) {
                    if matches!(self.peek().kind, TokenKind::If) {
                        vec![self.parse_stmt()?]
                    } else {
                        self.parse_block()?
                    }
                } else {
                    Vec::new()
                };
                Ok(Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    span,
                })
            }
            TokenKind::While => {
                self.bump();
                let cond = self.parse_expr()?;
                let mut invariant = None;
                let mut decreases = None;
                loop {
                    if self.eat(&TokenKind::Invariant) {
                        self.expect(&TokenKind::LBrace, "'{'")?;
                        invariant = Some(self.parse_expr()?);
                        self.expect(&TokenKind::RBrace, "'}'")?;
                    } else if self.eat(&TokenKind::Decreases) {
                        self.expect(&TokenKind::LBrace, "'{'")?;
                        decreases = Some(self.parse_expr()?);
                        self.expect(&TokenKind::RBrace, "'}'")?;
                    } else {
                        break;
                    }
                }
                let body = self.parse_block()?;
                Ok(Stmt::While {
                    cond,
                    invariant,
                    decreases,
                    body,
                    span,
                })
            }
            TokenKind::Arena => {
                self.bump();
                let name = if let TokenKind::Ident(n) = self.peek().kind.clone() {
                    self.bump();
                    Some(n)
                } else {
                    None
                };
                let body = self.parse_block()?;
                Ok(Stmt::Arena { name, body, span })
            }
            TokenKind::Match => {
                self.bump();
                let scrutinee = self.parse_expr()?;
                self.expect(&TokenKind::LBrace, "'{'")?;
                let mut arms = Vec::new();
                while !matches!(self.peek().kind, TokenKind::RBrace | TokenKind::Eof) {
                    let arm_span = self.peek().span;
                    let pattern = self.parse_pattern()?;
                    self.expect(&TokenKind::FatArrow, "'=>'")?;
                    let body = if matches!(self.peek().kind, TokenKind::LBrace) {
                        self.parse_block()?
                    } else {
                        vec![self.parse_stmt()?]
                    };
                    self.eat(&TokenKind::Comma);
                    arms.push(MatchArm {
                        pattern,
                        body,
                        span: arm_span,
                    });
                }
                self.expect(&TokenKind::RBrace, "'}'")?;
                Ok(Stmt::Match {
                    scrutinee,
                    arms,
                    span,
                })
            }
            TokenKind::Ident(target)
                if matches!(self.peek_next().map(|t| &t.kind), Some(TokenKind::Eq)) =>
            {
                self.bump();
                self.bump(); // '='
                let value = self.parse_expr()?;
                self.eat(&TokenKind::Semi);
                Ok(Stmt::Assign {
                    target,
                    value,
                    span,
                })
            }
            _ => {
                let expr = self.parse_expr()?;
                if let ExprKind::Index { ref base, ref index } = expr.kind {
                    if let ExprKind::Var(ref target) = base.kind {
                        if self.eat(&TokenKind::Eq) {
                            let value = self.parse_expr()?;
                            self.eat(&TokenKind::Semi);
                            return Ok(Stmt::IndexAssign {
                                target: target.clone(),
                                index: (**index).clone(),
                                value,
                                span,
                            });
                        }
                    }
                }
                self.eat(&TokenKind::Semi);
                Ok(Stmt::ExprStmt { expr, span })
            }
        }
    }

    fn parse_expr(&mut self) -> Result<Expr, Diagnostic> {
        self.parse_implies()
    }

    fn parse_implies(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_or()?;
        while self.eat(&TokenKind::Implies) {
            let right = self.parse_or()?;
            let span = left.span;
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Implies,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_or(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_and()?;
        while self.eat(&TokenKind::OrOr) {
            let right = self.parse_and()?;
            let span = left.span;
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Or,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_and(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_cmp()?;
        while self.eat(&TokenKind::AndAnd) {
            let right = self.parse_cmp()?;
            let span = left.span;
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_cmp(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_bitor()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::EqEq => BinOp::Eq,
                TokenKind::NotEq => BinOp::Ne,
                TokenKind::Lt => BinOp::Lt,
                TokenKind::Le => BinOp::Le,
                TokenKind::Gt => BinOp::Gt,
                TokenKind::Ge => BinOp::Ge,
                _ => break,
            };
            self.bump();
            let right = self.parse_bitor()?;
            let span = left.span;
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_bitor(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_bitxor()?;
        while self.eat(&TokenKind::Pipe) {
            let right = self.parse_bitxor()?;
            let span = left.span;
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitOr,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_bitxor(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_bitand()?;
        while self.eat(&TokenKind::Caret) {
            let right = self.parse_bitand()?;
            let span = left.span;
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitXor,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_bitand(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_shift()?;
        while self.eat(&TokenKind::Amp) {
            let right = self.parse_shift()?;
            let span = left.span;
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitAnd,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_shift(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_add()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Shl => BinOp::Shl,
                TokenKind::Shr => BinOp::Shr,
                _ => break,
            };
            self.bump();
            let right = self.parse_add()?;
            let span = left.span;
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_add(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_mul()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Plus => BinOp::Add,
                TokenKind::Minus => BinOp::Sub,
                TokenKind::WrapAdd => BinOp::WrapAdd,
                TokenKind::WrapSub => BinOp::WrapSub,
                _ => break,
            };
            self.bump();
            let right = self.parse_mul()?;
            let span = left.span;
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_mul(&mut self) -> Result<Expr, Diagnostic> {
        let mut left = self.parse_unary()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Star => BinOp::Mul,
                TokenKind::WrapMul => BinOp::WrapMul,
                TokenKind::Slash => BinOp::Div,
                TokenKind::Percent => BinOp::Mod,
                _ => break,
            };
            self.bump();
            let right = self.parse_unary()?;
            let span = left.span;
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Result<Expr, Diagnostic> {
        let span = self.peek().span;
        if self.eat(&TokenKind::Minus) {
            let e = self.parse_unary()?;
            return Ok(Expr {
                kind: ExprKind::Unary {
                    op: UnOp::Neg,
                    expr: Box::new(e),
                },
                span,
            });
        }
        if self.eat(&TokenKind::Tilde) {
            let e = self.parse_unary()?;
            return Ok(Expr {
                kind: ExprKind::Unary {
                    op: UnOp::BitNot,
                    expr: Box::new(e),
                },
                span,
            });
        }
        if self.eat(&TokenKind::Bang) {
            let e = self.parse_unary()?;
            return Ok(Expr {
                kind: ExprKind::Unary {
                    op: UnOp::Not,
                    expr: Box::new(e),
                },
                span,
            });
        }
        if self.eat(&TokenKind::Move) {
            let (v, _) = self.expect_ident("variable to move")?;
            return Ok(Expr {
                kind: ExprKind::Move(v),
                span,
            });
        }
        if self.eat(&TokenKind::View) {
            let e = self.parse_unary()?;
            return Ok(Expr {
                kind: ExprKind::View(Box::new(e)),
                span,
            });
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> Result<Expr, Diagnostic> {
        let mut expr = self.parse_primary()?;
        loop {
            if self.eat(&TokenKind::LBracket) {
                let first = self.parse_expr()?;
                if self.eat(&TokenKind::DotDot) {
                    // First-class bit-slice: `word[hi..lo]` (e.g. `insn[31..25]`)
                    let second = self.parse_expr()?;
                    self.expect(&TokenKind::RBracket, "']'")?;
                    let span = expr.span;
                    let (hi, lo) = match (&first.kind, &second.kind) {
                        (ExprKind::IntLit(a), ExprKind::IntLit(b)) if *a >= 0 && *b >= 0 && *a <= 63 && *b <= 63 => {
                            if a >= b { (*a as u8, *b as u8) } else { (*b as u8, *a as u8) }
                        }
                        _ => {
                            return Err(Diagnostic::error(
                                "E_PARSE_BITSLICE",
                                "parse",
                                span,
                                "bit-slice bounds must be constant bit indices in 0..63 (e.g. word[31..25])",
                            ));
                        }
                    };
                    expr = Expr {
                        kind: ExprKind::BitSlice {
                            base: Box::new(expr),
                            hi,
                            lo,
                        },
                        span,
                    };
                } else {
                    self.expect(&TokenKind::RBracket, "']'")?;
                    let span = expr.span;
                    expr = Expr {
                        kind: ExprKind::Index {
                            base: Box::new(expr),
                            index: Box::new(first),
                        },
                        span,
                    };
                }
            } else if self.eat(&TokenKind::Dot) {
                let (field, _) = self.expect_ident("field or method name")?;
                let span = expr.span;
                if self.eat(&TokenKind::LParen) {
                    let mut args = Vec::new();
                    while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
                        args.push(self.parse_expr()?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RParen, "')'")?;
                    if let ExprKind::Var(ref name) = expr.kind {
                        if name.chars().next().map(|c| c.is_uppercase()).unwrap_or(false) {
                            expr = Expr {
                                kind: ExprKind::EffectCall {
                                    effect: name.clone(),
                                    op: field,
                                    args,
                                },
                                span,
                            };
                            continue;
                        }
                    }
                    // Method sugar `x.len()` -> `len(x)`
                    let mut call_args = vec![CallArg {
                        mode: ParamMode::Borrow,
                        expr,
                    }];
                    for a in args {
                        call_args.push(CallArg {
                            mode: ParamMode::Borrow,
                            expr: a,
                        });
                    }
                    expr = Expr {
                        kind: ExprKind::Call {
                            callee: field,
                            args: call_args,
                        },
                        span,
                    };
                } else {
                    expr = Expr {
                        kind: ExprKind::Field {
                            base: Box::new(expr),
                            field,
                        },
                        span,
                    };
                }
            } else {
                break;
            }
        }
        Ok(expr)
    }

    fn parse_primary(&mut self) -> Result<Expr, Diagnostic> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::IntLit(n) => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::IntLit(n),
                    span: tok.span,
                })
            }
            TokenKind::True => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::BoolLit(true),
                    span: tok.span,
                })
            }
            TokenKind::False => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::BoolLit(false),
                    span: tok.span,
                })
            }
            TokenKind::StrLit(s) => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::StrLit(s),
                    span: tok.span,
                })
            }
            TokenKind::Result => {
                self.bump();
                Ok(Expr {
                    kind: ExprKind::Result,
                    span: tok.span,
                })
            }
            TokenKind::Old => {
                self.bump();
                self.expect(&TokenKind::LParen, "'('")?;
                let inner = self.parse_expr()?;
                self.expect(&TokenKind::RParen, "')'")?;
                Ok(Expr {
                    kind: ExprKind::Old(Box::new(inner)),
                    span: tok.span,
                })
            }
            TokenKind::If => {
                self.bump();
                let cond = self.parse_expr()?;
                self.expect(&TokenKind::LBrace, "'{'")?;
                let then_expr = self.parse_expr()?;
                self.expect(&TokenKind::RBrace, "'}'")?;
                self.expect(&TokenKind::Else, "'else'")?;
                self.expect(&TokenKind::LBrace, "'{'")?;
                let else_expr = self.parse_expr()?;
                self.expect(&TokenKind::RBrace, "'}'")?;
                Ok(Expr {
                    kind: ExprKind::IfExpr {
                        cond: Box::new(cond),
                        then_expr: Box::new(then_expr),
                        else_expr: Box::new(else_expr),
                    },
                    span: tok.span,
                })
            }
            TokenKind::Forall => {
                self.bump();
                self.expect(&TokenKind::LParen, "'(' after forall")?;
                let (var, _) = self.expect_ident("quantified variable")?;
                self.expect(&TokenKind::In, "'in' in forall")?;
                let lo = self.parse_expr()?;
                self.expect(&TokenKind::DotDot, "'..' in forall range")?;
                let hi = self.parse_expr()?;
                self.expect(&TokenKind::RParen, "')'")?;
                self.expect(&TokenKind::LBrace, "'{'")?;
                let body = self.parse_expr()?;
                self.expect(&TokenKind::RBrace, "'}'")?;
                Ok(Expr {
                    kind: ExprKind::Forall {
                        var,
                        lo: Box::new(lo),
                        hi: Box::new(hi),
                        body: Box::new(body),
                    },
                    span: tok.span,
                })
            }
            TokenKind::LParen => {
                self.bump();
                let e = self.parse_expr()?;
                self.expect(&TokenKind::RParen, "')'")?;
                Ok(e)
            }
            TokenKind::LBracket => {
                self.bump();
                let mut items = Vec::new();
                while !matches!(self.peek().kind, TokenKind::RBracket | TokenKind::Eof) {
                    items.push(self.parse_expr()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RBracket, "']'")?;
                Ok(Expr {
                    kind: ExprKind::ArrayLit(items),
                    span: tok.span,
                })
            }
            TokenKind::Ident(name) => {
                self.bump();
                if self.eat(&TokenKind::ColonColon) {
                    // Enum variant construction `Enum::Variant` or `Enum::Variant(a, b)`
                    let (variant, _) = self.expect_ident("variant name")?;
                    let mut args = Vec::new();
                    if self.eat(&TokenKind::LParen) {
                        while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
                            args.push(self.parse_expr()?);
                            if !self.eat(&TokenKind::Comma) {
                                break;
                            }
                        }
                        self.expect(&TokenKind::RParen, "')'")?;
                    }
                    Ok(Expr {
                        kind: ExprKind::EnumVariant {
                            enum_name: name,
                            variant,
                            args,
                        },
                        span: tok.span,
                    })
                } else if self.eat(&TokenKind::LParen) {
                    let mut args = Vec::new();
                    while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
                        let mode = if self.eat(&TokenKind::Mut) {
                            ParamMode::Mut
                        } else if self.eat(&TokenKind::Move) {
                            ParamMode::Move
                        } else {
                            ParamMode::Borrow
                        };
                        let e = self.parse_expr()?;
                        args.push(CallArg { mode, expr: e });
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RParen, "')'")?;
                    Ok(Expr {
                        kind: ExprKind::Call { callee: name, args },
                        span: tok.span,
                    })
                } else {
                    Ok(Expr {
                        kind: ExprKind::Var(name),
                        span: tok.span,
                    })
                }
            }
            other => Err(Diagnostic::error(
                "E_PARSE_EXPR",
                "parse",
                tok.span,
                format!("unexpected token {:?} in expression", other),
            )),
        }
    }

    fn parse_pattern(&mut self) -> Result<Pattern, Diagnostic> {
        let tok = self.peek().clone();
        match tok.kind {
            TokenKind::IntLit(n) => {
                self.bump();
                Ok(Pattern::IntLit(n))
            }
            TokenKind::True => {
                self.bump();
                Ok(Pattern::BoolLit(true))
            }
            TokenKind::False => {
                self.bump();
                Ok(Pattern::BoolLit(false))
            }
            TokenKind::Ident(ref s) if s == "_" => {
                self.bump();
                Ok(Pattern::Wildcard)
            }
            TokenKind::Ident(enum_name) => {
                self.bump();
                self.expect(&TokenKind::ColonColon, "'::' in enum pattern")?;
                let (variant, _) = self.expect_ident("variant name")?;
                let mut bindings = Vec::new();
                if self.eat(&TokenKind::LParen) {
                    while !matches!(self.peek().kind, TokenKind::RParen | TokenKind::Eof) {
                        let (b, _) = self.expect_ident("pattern binding")?;
                        bindings.push(b);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RParen, "')'")?;
                }
                Ok(Pattern::Variant {
                    enum_name,
                    variant,
                    bindings,
                })
            }
            other => Err(Diagnostic::error(
                "E_PARSE_PATTERN",
                "parse",
                tok.span,
                format!("expected match pattern, found {:?}", other),
            )),
        }
    }
}

struct ParsedAttrs {
    tier: VerifyTier,
    checkfree: bool,
    checked_overflow: bool,
    layout_binary: bool,
    packed_enum: bool,
}

impl Default for ParsedAttrs {
    fn default() -> Self {
        Self {
            tier: VerifyTier::L0Safe,
            checkfree: false,
            checked_overflow: false,
            layout_binary: false,
            packed_enum: false,
        }
    }
}

#[derive(Default)]
struct ParsedClauses {
    effects: BTreeSet<String>,
    forbidden_effects: BTreeSet<String>,
    resource_limits: BTreeMap<String, i64>,
    raises: Vec<String>,
    requires: Vec<Expr>,
    ensures: Vec<Expr>,
}
