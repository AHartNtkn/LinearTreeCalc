use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    pub line: usize,
    pub col: usize,
}

impl fmt::Display for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // Top-level structural keywords only (no expression-level built-ins or lambdas)
    Def,
    Norm,
    Import,
    From,
    As,
    Bin,
    Eval,

    // Sole calculus primitive
    Delta, // Δ

    // Identifiers and paths
    Ident(String),
    StringLit(String),

    // Punctuation
    LParen,
    RParen,
    Comma,
    Dot,
    Slash,
    Star,
    Eq,
    Semi,

    Eof,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LexError {
    pub span: Span,
    pub message: String,
}

impl fmt::Display for LexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "lex error at {}: {}", self.span, self.message)
    }
}

impl std::error::Error for LexError {}

pub fn lex(src: &str) -> Result<Vec<Token>, LexError> {
    let mut tokens = Vec::new();
    let mut chars = src.chars().peekable();
    let mut line = 1usize;
    let mut col = 1usize;

    let bump = |chars: &mut std::iter::Peekable<std::str::Chars<'_>>,
                line: &mut usize,
                col: &mut usize|
     -> Option<char> {
        let ch = chars.next()?;
        if ch == '\n' {
            *line += 1;
            *col = 1;
        } else {
            *col += 1;
        }
        Some(ch)
    };

    while let Some(&ch) = chars.peek() {
        if ch.is_whitespace() {
            bump(&mut chars, &mut line, &mut col);
            continue;
        }
        if ch == '#' {
            while let Some(c) = bump(&mut chars, &mut line, &mut col) {
                if c == '\n' {
                    break;
                }
            }
            continue;
        }

        let span = Span { line, col };
        match ch {
            '(' => {
                bump(&mut chars, &mut line, &mut col);
                tokens.push(Token { kind: TokenKind::LParen, span });
            }
            ')' => {
                bump(&mut chars, &mut line, &mut col);
                tokens.push(Token { kind: TokenKind::RParen, span });
            }
            ',' => {
                bump(&mut chars, &mut line, &mut col);
                tokens.push(Token { kind: TokenKind::Comma, span });
            }
            '.' => {
                bump(&mut chars, &mut line, &mut col);
                tokens.push(Token { kind: TokenKind::Dot, span });
            }
            '/' => {
                bump(&mut chars, &mut line, &mut col);
                tokens.push(Token { kind: TokenKind::Slash, span });
            }
            '*' => {
                bump(&mut chars, &mut line, &mut col);
                tokens.push(Token { kind: TokenKind::Star, span });
            }
            '=' => {
                bump(&mut chars, &mut line, &mut col);
                tokens.push(Token { kind: TokenKind::Eq, span });
            }
            ';' => {
                bump(&mut chars, &mut line, &mut col);
                tokens.push(Token { kind: TokenKind::Semi, span });
            }
            'Δ' => {
                bump(&mut chars, &mut line, &mut col);
                tokens.push(Token { kind: TokenKind::Delta, span });
            }
            '"' => {
                bump(&mut chars, &mut line, &mut col);
                let mut s = String::new();
                let mut closed = false;
                while let Some(c) = bump(&mut chars, &mut line, &mut col) {
                    if c == '"' {
                        closed = true;
                        break;
                    }
                    if c == '\\' {
                        match bump(&mut chars, &mut line, &mut col) {
                            Some('n') => s.push('\n'),
                            Some('t') => s.push('\t'),
                            Some('r') => s.push('\r'),
                            Some('\\') => s.push('\\'),
                            Some('"') => s.push('"'),
                            Some(other) => {
                                return Err(LexError {
                                    span: Span { line, col },
                                    message: format!("unknown escape `\\{}`", other),
                                });
                            }
                            None => break,
                        }
                    } else {
                        s.push(c);
                    }
                }
                if !closed {
                    return Err(LexError {
                        span,
                        message: "unterminated string literal".to_string(),
                    });
                }
                tokens.push(Token { kind: TokenKind::StringLit(s), span });
            }
            c if is_ident_start(c) => {
                let mut ident = String::new();
                while let Some(&c2) = chars.peek() {
                    if is_ident_cont(c2) {
                        ident.push(c2);
                        bump(&mut chars, &mut line, &mut col);
                    } else {
                        break;
                    }
                }
                let kind = match ident.as_str() {
                    "def" => TokenKind::Def,
                    "norm" => TokenKind::Norm,
                    "import" => TokenKind::Import,
                    "from" => TokenKind::From,
                    "as" => TokenKind::As,
                    "bin" => TokenKind::Bin,
                    "eval" => TokenKind::Eval,
                    _ => TokenKind::Ident(ident),
                };
                tokens.push(Token { kind, span });
            }
            other => {
                return Err(LexError {
                    span,
                    message: format!("unexpected character `{}`", other),
                });
            }
        }
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: Span { line, col },
    });
    Ok(tokens)
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

fn is_ident_cont(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\''
}
