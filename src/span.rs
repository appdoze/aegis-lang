use std::collections::BTreeMap;
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Span {
    pub line: usize,
    pub col: usize,
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(line: usize, col: usize, start: usize, end: usize) -> Self {
        Self { line, col, start, end }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
    Info,
}

impl Severity {
    pub fn as_str(&self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Info => "info",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: String,
    pub severity: Severity,
    pub tier: String,
    pub function: Option<String>,
    pub span: Span,
    pub message: String,
    pub counterexample: Option<BTreeMap<String, String>>,
    pub hint: Option<String>,
}

impl Diagnostic {
    pub fn error(code: &str, tier: &str, span: Span, message: impl Into<String>) -> Self {
        Self {
            code: code.to_string(),
            severity: Severity::Error,
            tier: tier.to_string(),
            function: None,
            span,
            message: message.into(),
            counterexample: None,
            hint: None,
        }
    }

    pub fn warning(code: &str, tier: &str, span: Span, message: impl Into<String>) -> Self {
        Self {
            code: code.to_string(),
            severity: Severity::Warning,
            tier: tier.to_string(),
            function: None,
            span,
            message: message.into(),
            counterexample: None,
            hint: None,
        }
    }

    pub fn with_fn(mut self, name: impl Into<String>) -> Self {
        self.function = Some(name.into());
        self
    }

    pub fn with_counterexample(mut self, ce: BTreeMap<String, String>) -> Self {
        self.counterexample = Some(ce);
        self
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    pub fn to_json(&self) -> JsonValue {
        let mut obj = BTreeMap::new();
        obj.insert("code".into(), JsonValue::Str(self.code.clone()));
        obj.insert("severity".into(), JsonValue::Str(self.severity.as_str().into()));
        obj.insert("tier".into(), JsonValue::Str(self.tier.clone()));
        if let Some(f) = &self.function {
            obj.insert("function".into(), JsonValue::Str(f.clone()));
        }
        obj.insert("line".into(), JsonValue::Int(self.span.line as i64));
        obj.insert("col".into(), JsonValue::Int(self.span.col as i64));
        obj.insert("message".into(), JsonValue::Str(self.message.clone()));
        if let Some(ce) = &self.counterexample {
            let mut ce_obj = BTreeMap::new();
            for (k, v) in ce {
                ce_obj.insert(k.clone(), JsonValue::Str(v.clone()));
            }
            obj.insert("counterexample".into(), JsonValue::Obj(ce_obj));
        }
        if let Some(h) = &self.hint {
            obj.insert("hint".into(), JsonValue::Str(h.clone()));
        }
        JsonValue::Obj(obj)
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}[{}] ({}) at {}:{}: {}",
            self.severity.as_str(),
            self.code,
            self.tier,
            self.span.line,
            self.span.col,
            self.message
        )?;
        if let Some(ce) = &self.counterexample {
            write!(f, "\n  counterexample: {{ ")?;
            for (i, (k, v)) in ce.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{} = {}", k, v)?;
            }
            write!(f, " }}")?;
        }
        if let Some(h) = &self.hint {
            write!(f, "\n  hint: {}", h)?;
        }
        Ok(())
    }
}

/// Minimal zero-dependency JSON value for deterministic agent-oracle & trust.json output.
#[derive(Debug, Clone, PartialEq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Arr(Vec<JsonValue>),
    Obj(BTreeMap<String, JsonValue>),
}

impl JsonValue {
    pub fn to_string_compact(&self) -> String {
        let mut out = String::new();
        self.write_to(&mut out, false, 0);
        out
    }

    pub fn to_string_pretty(&self) -> String {
        let mut out = String::new();
        self.write_to(&mut out, true, 0);
        out
    }

    fn write_to(&self, out: &mut String, pretty: bool, indent: usize) {
        match self {
            JsonValue::Null => out.push_str("null"),
            JsonValue::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            JsonValue::Int(n) => out.push_str(&n.to_string()),
            JsonValue::Float(n) => {
                if n.is_finite() {
                    out.push_str(&format!("{}", n));
                } else {
                    out.push_str("null");
                }
            }
            JsonValue::Str(s) => {
                out.push('"');
                for ch in s.chars() {
                    match ch {
                        '"' => out.push_str("\\\""),
                        '\\' => out.push_str("\\\\"),
                        '\n' => out.push_str("\\n"),
                        '\r' => out.push_str("\\r"),
                        '\t' => out.push_str("\\t"),
                        c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
                        c => out.push(c),
                    }
                }
                out.push('"');
            }
            JsonValue::Arr(items) => {
                if items.is_empty() {
                    out.push_str("[]");
                    return;
                }
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    if pretty {
                        out.push('\n');
                        out.push_str(&"  ".repeat(indent + 1));
                    }
                    item.write_to(out, pretty, indent + 1);
                }
                if pretty {
                    out.push('\n');
                    out.push_str(&"  ".repeat(indent));
                }
                out.push(']');
            }
            JsonValue::Obj(map) => {
                if map.is_empty() {
                    out.push_str("{}");
                    return;
                }
                out.push('{');
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    if pretty {
                        out.push('\n');
                        out.push_str(&"  ".repeat(indent + 1));
                    }
                    JsonValue::Str(k.clone()).write_to(out, false, 0);
                    out.push(':');
                    if pretty {
                        out.push(' ');
                    }
                    v.write_to(out, pretty, indent + 1);
                }
                if pretty {
                    out.push('\n');
                    out.push_str(&"  ".repeat(indent));
                }
                out.push('}');
            }
        }
    }
}

/// Minimal JSON parser for MCP JSON-RPC requests (zero external deps).
pub fn parse_json(input: &str) -> Result<JsonValue, String> {
    let bytes = input.as_bytes();
    let mut pos = 0;
    let val = parse_val(bytes, &mut pos)?;
    skip_ws(bytes, &mut pos);
    if pos != bytes.len() {
        return Err(format!("trailing characters at byte {}", pos));
    }
    Ok(val)
}

fn skip_ws(b: &[u8], pos: &mut usize) {
    while *pos < b.len() && matches!(b[*pos], b' ' | b'\t' | b'\r' | b'\n') {
        *pos += 1;
    }
}

fn parse_val(b: &[u8], pos: &mut usize) -> Result<JsonValue, String> {
    skip_ws(b, pos);
    if *pos >= b.len() {
        return Err("unexpected EOF".into());
    }
    match b[*pos] {
        b'n' => {
            if b[*pos..].starts_with(b"null") {
                *pos += 4;
                Ok(JsonValue::Null)
            } else {
                Err("invalid token".into())
            }
        }
        b't' => {
            if b[*pos..].starts_with(b"true") {
                *pos += 4;
                Ok(JsonValue::Bool(true))
            } else {
                Err("invalid token".into())
            }
        }
        b'f' => {
            if b[*pos..].starts_with(b"false") {
                *pos += 5;
                Ok(JsonValue::Bool(false))
            } else {
                Err("invalid token".into())
            }
        }
        b'"' => Ok(JsonValue::Str(parse_str(b, pos)?)),
        b'[' => {
            *pos += 1;
            let mut items = Vec::new();
            skip_ws(b, pos);
            if *pos < b.len() && b[*pos] == b']' {
                *pos += 1;
                return Ok(JsonValue::Arr(items));
            }
            loop {
                items.push(parse_val(b, pos)?);
                skip_ws(b, pos);
                if *pos < b.len() && b[*pos] == b',' {
                    *pos += 1;
                } else if *pos < b.len() && b[*pos] == b']' {
                    *pos += 1;
                    break;
                } else {
                    return Err("expected ',' or ']'".into());
                }
            }
            Ok(JsonValue::Arr(items))
        }
        b'{' => {
            *pos += 1;
            let mut map = BTreeMap::new();
            skip_ws(b, pos);
            if *pos < b.len() && b[*pos] == b'}' {
                *pos += 1;
                return Ok(JsonValue::Obj(map));
            }
            loop {
                skip_ws(b, pos);
                let key = parse_str(b, pos)?;
                skip_ws(b, pos);
                if *pos >= b.len() || b[*pos] != b':' {
                    return Err("expected ':'".into());
                }
                *pos += 1;
                let val = parse_val(b, pos)?;
                map.insert(key, val);
                skip_ws(b, pos);
                if *pos < b.len() && b[*pos] == b',' {
                    *pos += 1;
                } else if *pos < b.len() && b[*pos] == b'}' {
                    *pos += 1;
                    break;
                } else {
                    return Err("expected ',' or '}'".into());
                }
            }
            Ok(JsonValue::Obj(map))
        }
        b'-' | b'0'..=b'9' => {
            let start = *pos;
            if b[*pos] == b'-' {
                *pos += 1;
            }
            let mut is_float = false;
            while *pos < b.len() && matches!(b[*pos], b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-')
            {
                if matches!(b[*pos], b'.' | b'e' | b'E') {
                    is_float = true;
                }
                *pos += 1;
            }
            let s = std::str::from_utf8(&b[start..*pos]).map_err(|e| e.to_string())?;
            if is_float {
                let v: f64 = s.parse().map_err(|_| format!("invalid float {}", s))?;
                Ok(JsonValue::Float(v))
            } else {
                let v: i64 = s.parse().map_err(|_| format!("invalid int {}", s))?;
                Ok(JsonValue::Int(v))
            }
        }
        c => Err(format!("unexpected char '{}'", c as char)),
    }
}

fn parse_str(b: &[u8], pos: &mut usize) -> Result<String, String> {
    if *pos >= b.len() || b[*pos] != b'"' {
        return Err("expected '\"'".into());
    }
    *pos += 1;
    let mut s = String::new();
    while *pos < b.len() {
        let c = b[*pos];
        *pos += 1;
        match c {
            b'"' => return Ok(s),
            b'\\' => {
                if *pos >= b.len() {
                    return Err("unterminated escape".into());
                }
                let esc = b[*pos];
                *pos += 1;
                match esc {
                    b'"' => s.push('"'),
                    b'\\' => s.push('\\'),
                    b'/' => s.push('/'),
                    b'n' => s.push('\n'),
                    b'r' => s.push('\r'),
                    b't' => s.push('\t'),
                    _ => return Err(format!("unsupported escape \\{}", esc as char)),
                }
            }
            byte => {
                // Handle UTF-8 slices safely
                let start = *pos - 1;
                let rest = std::str::from_utf8(&b[start..]).map_err(|e| e.to_string())?;
                let ch = rest.chars().next().ok_or("eof")?;
                s.push(ch);
                *pos = start + ch.len_utf8();
                let _ = byte;
            }
        }
    }
    Err("unterminated string".into())
}
