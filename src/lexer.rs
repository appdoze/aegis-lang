use crate::span::{Diagnostic, Span};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // Keywords
    Fn,
    Spec,
    Extern,
    Struct,
    Enum,
    Match,
    Trait,
    Impl,
    For,
    Import,
    Raises,
    Type,
    Where,
    Model,
    State,
    Action,
    When,
    Invariant,
    Decreases,
    Forall,
    In,
    Let,
    Mut,
    Move,
    View,
    If,
    Else,
    While,
    Arena,
    Return,
    Assert,
    Assume,
    Needs,
    Requires,
    Ensures,
    Old,
    Result,
    True,
    False,
    // Types
    I64,
    U64,
    Bool,
    Str,
    // Identifiers & literals
    Ident(String),
    IntLit(i64),
    StrLit(String),
    // Symbols
    Hash,      // #
    LParen,    // (
    RParen,    // )
    LBrace,    // {
    RBrace,    // }
    LBracket,  // [
    RBracket,  // ]
    Comma,     // ,
    Colon,     // :
    ColonColon,// ::
    Semi,      // ;
    Dot,       // .
    DotDot,    // ..
    Arrow,     // ->
    FatArrow,  // =>
    Implies,   // ==>
    EqEq,      // ==
    NotEq,     // !=
    Le,        // <=
    Ge,        // >=
    Lt,        // <
    Gt,        // >
    Shl,       // <<
    Shr,       // >>
    Eq,        // =
    AndAnd,    // &&
    OrOr,      // ||
    Amp,       // &
    Pipe,      // |
    Caret,     // ^
    Tilde,     // ~
    Bang,      // !
    WrapAdd,   // +%
    WrapSub,   // -%
    WrapMul,   // *%
    Plus,      // +
    Minus,     // -
    Star,      // *
    Slash,     // /
    Percent,   // %
    Eof,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

pub fn tokenize(src: &str) -> Result<Vec<Token>, Diagnostic> {
    let bytes = src.as_bytes();
    let mut pos = 0;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut tokens = Vec::new();

    while pos < bytes.len() {
        let ch = bytes[pos];
        match ch {
            b' ' | b'\t' | b'\r' => {
                pos += 1;
                col += 1;
            }
            b'\n' => {
                pos += 1;
                line += 1;
                col = 1;
            }
            b'/' if pos + 1 < bytes.len() && bytes[pos + 1] == b'/' => {
                while pos < bytes.len() && bytes[pos] != b'\n' {
                    pos += 1;
                    col += 1;
                }
            }
            b'/' if pos + 1 < bytes.len() && bytes[pos + 1] == b'*' => {
                pos += 2;
                col += 2;
                while pos + 1 < bytes.len() && !(bytes[pos] == b'*' && bytes[pos + 1] == b'/') {
                    if bytes[pos] == b'\n' {
                        line += 1;
                        col = 1;
                    } else {
                        col += 1;
                    }
                    pos += 1;
                }
                if pos + 1 < bytes.len() {
                    pos += 2;
                    col += 2;
                }
            }
            b'"' => {
                let start = pos;
                let start_col = col;
                pos += 1;
                col += 1;
                let mut s = String::new();
                let mut closed = false;
                while pos < bytes.len() {
                    let c = bytes[pos];
                    pos += 1;
                    col += 1;
                    if c == b'"' {
                        closed = true;
                        break;
                    } else if c == b'\\' && pos < bytes.len() {
                        let esc = bytes[pos];
                        pos += 1;
                        col += 1;
                        match esc {
                            b'n' => s.push('\n'),
                            b't' => s.push('\t'),
                            b'"' => s.push('"'),
                            b'\\' => s.push('\\'),
                            other => s.push(other as char),
                        }
                    } else {
                        s.push(c as char);
                    }
                }
                if !closed {
                    return Err(Diagnostic::error(
                        "E_LEX_STRING",
                        "parse",
                        Span::new(line, start_col, start, pos),
                        "unterminated string literal",
                    ));
                }
                tokens.push(Token {
                    kind: TokenKind::StrLit(s),
                    span: Span::new(line, start_col, start, pos),
                });
            }
            b'0'..=b'9' => {
                let start = pos;
                let start_col = col;
                let val: i64 = if ch == b'0'
                    && pos + 1 < bytes.len()
                    && (bytes[pos + 1] == b'x' || bytes[pos + 1] == b'X')
                {
                    pos += 2;
                    col += 2;
                    let mut hex = String::new();
                    while pos < bytes.len() && (bytes[pos].is_ascii_hexdigit() || bytes[pos] == b'_') {
                        if bytes[pos] != b'_' {
                            hex.push(bytes[pos] as char);
                        }
                        pos += 1;
                        col += 1;
                    }
                    u64::from_str_radix(&hex, 16).map(|v| v as i64).map_err(|_| {
                        Diagnostic::error(
                            "E_LEX_INT",
                            "parse",
                            Span::new(line, start_col, start, pos),
                            format!("invalid hex literal '0x{}'", hex),
                        )
                    })?
                } else if ch == b'0'
                    && pos + 1 < bytes.len()
                    && (bytes[pos + 1] == b'b' || bytes[pos + 1] == b'B')
                {
                    pos += 2;
                    col += 2;
                    let mut bin = String::new();
                    while pos < bytes.len() && (bytes[pos] == b'0' || bytes[pos] == b'1' || bytes[pos] == b'_') {
                        if bytes[pos] != b'_' {
                            bin.push(bytes[pos] as char);
                        }
                        pos += 1;
                        col += 1;
                    }
                    u64::from_str_radix(&bin, 2).map(|v| v as i64).map_err(|_| {
                        Diagnostic::error(
                            "E_LEX_INT",
                            "parse",
                            Span::new(line, start_col, start, pos),
                            format!("invalid binary literal '0b{}'", bin),
                        )
                    })?
                } else {
                    let mut digits = String::new();
                    while pos < bytes.len() && (bytes[pos].is_ascii_digit() || bytes[pos] == b'_') {
                        if bytes[pos] != b'_' {
                            digits.push(bytes[pos] as char);
                        }
                        pos += 1;
                        col += 1;
                    }
                    digits.parse().map_err(|_| {
                        Diagnostic::error(
                            "E_LEX_INT",
                            "parse",
                            Span::new(line, start_col, start, pos),
                            format!("invalid integer literal '{}'", digits),
                        )
                    })?
                };
                tokens.push(Token {
                    kind: TokenKind::IntLit(val),
                    span: Span::new(line, start_col, start, pos),
                });
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                let start = pos;
                let start_col = col;
                while pos < bytes.len()
                    && (bytes[pos].is_ascii_alphanumeric() || bytes[pos] == b'_')
                {
                    pos += 1;
                    col += 1;
                }
                let text = &src[start..pos];
                let kind = match text {
                    "fn" => TokenKind::Fn,
                    "spec" => TokenKind::Spec,
                    "extern" => TokenKind::Extern,
                    "struct" => TokenKind::Struct,
                    "enum" => TokenKind::Enum,
                    "match" => TokenKind::Match,
                    "trait" => TokenKind::Trait,
                    "impl" => TokenKind::Impl,
                    "for" => TokenKind::For,
                    "import" => TokenKind::Import,
                    "raises" => TokenKind::Raises,
                    "type" => TokenKind::Type,
                    "where" => TokenKind::Where,
                    "model" => TokenKind::Model,
                    "state" => TokenKind::State,
                    "action" => TokenKind::Action,
                    "when" => TokenKind::When,
                    "invariant" => TokenKind::Invariant,
                    "decreases" => TokenKind::Decreases,
                    "forall" => TokenKind::Forall,
                    "in" => TokenKind::In,
                    "let" => TokenKind::Let,
                    "mut" => TokenKind::Mut,
                    "move" => TokenKind::Move,
                    "view" => TokenKind::View,
                    "if" => TokenKind::If,
                    "else" => TokenKind::Else,
                    "while" => TokenKind::While,
                    "arena" => TokenKind::Arena,
                    "return" => TokenKind::Return,
                    "assert" => TokenKind::Assert,
                    "assume" => TokenKind::Assume,
                    "needs" => TokenKind::Needs,
                    "requires" => TokenKind::Requires,
                    "ensures" => TokenKind::Ensures,
                    "old" => TokenKind::Old,
                    "result" => TokenKind::Result,
                    "true" => TokenKind::True,
                    "false" => TokenKind::False,
                    "i64" => TokenKind::I64,
                    "u64" => TokenKind::U64,
                    "bool" => TokenKind::Bool,
                    "str" => TokenKind::Str,
                    _ => TokenKind::Ident(text.to_string()),
                };
                tokens.push(Token {
                    kind,
                    span: Span::new(line, start_col, start, pos),
                });
            }
            _ => {
                let start = pos;
                let start_col = col;
                let rest = &bytes[pos..];
                let (kind, len) = if rest.starts_with(b"==>") {
                    (TokenKind::Implies, 3)
                } else if rest.starts_with(b"=>") {
                    (TokenKind::FatArrow, 2)
                } else if rest.starts_with(b"->") {
                    (TokenKind::Arrow, 2)
                } else if rest.starts_with(b"::") {
                    (TokenKind::ColonColon, 2)
                } else if rest.starts_with(b"..") {
                    (TokenKind::DotDot, 2)
                } else if rest.starts_with(b"<<") {
                    (TokenKind::Shl, 2)
                } else if rest.starts_with(b">>") {
                    (TokenKind::Shr, 2)
                } else if rest.starts_with(b"+%") {
                    (TokenKind::WrapAdd, 2)
                } else if rest.starts_with(b"-%") {
                    (TokenKind::WrapSub, 2)
                } else if rest.starts_with(b"*%") {
                    (TokenKind::WrapMul, 2)
                } else if rest.starts_with(b"==") {
                    (TokenKind::EqEq, 2)
                } else if rest.starts_with(b"!=") {
                    (TokenKind::NotEq, 2)
                } else if rest.starts_with(b"<=") {
                    (TokenKind::Le, 2)
                } else if rest.starts_with(b">=") {
                    (TokenKind::Ge, 2)
                } else if rest.starts_with(b"&&") {
                    (TokenKind::AndAnd, 2)
                } else if rest.starts_with(b"||") {
                    (TokenKind::OrOr, 2)
                } else {
                    match ch {
                        b'#' => (TokenKind::Hash, 1),
                        b'(' => (TokenKind::LParen, 1),
                        b')' => (TokenKind::RParen, 1),
                        b'{' => (TokenKind::LBrace, 1),
                        b'}' => (TokenKind::RBrace, 1),
                        b'[' => (TokenKind::LBracket, 1),
                        b']' => (TokenKind::RBracket, 1),
                        b',' => (TokenKind::Comma, 1),
                        b':' => (TokenKind::Colon, 1),
                        b';' => (TokenKind::Semi, 1),
                        b'.' => (TokenKind::Dot, 1),
                        b'<' => (TokenKind::Lt, 1),
                        b'>' => (TokenKind::Gt, 1),
                        b'=' => (TokenKind::Eq, 1),
                        b'&' => (TokenKind::Amp, 1),
                        b'|' => (TokenKind::Pipe, 1),
                        b'^' => (TokenKind::Caret, 1),
                        b'~' => (TokenKind::Tilde, 1),
                        b'!' => (TokenKind::Bang, 1),
                        b'+' => (TokenKind::Plus, 1),
                        b'-' => (TokenKind::Minus, 1),
                        b'*' => (TokenKind::Star, 1),
                        b'/' => (TokenKind::Slash, 1),
                        b'%' => (TokenKind::Percent, 1),
                        _ => {
                            return Err(Diagnostic::error(
                                "E_LEX_CHAR",
                                "parse",
                                Span::new(line, start_col, start, start + 1),
                                format!("unexpected character '{}'", ch as char),
                            ));
                        }
                    }
                };
                pos += len;
                col += len;
                tokens.push(Token {
                    kind,
                    span: Span::new(line, start_col, start, pos),
                });
            }
        }
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: Span::new(line, col, pos, pos),
    });
    Ok(tokens)
}
