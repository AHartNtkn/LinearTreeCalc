use crate::lexer::{lex, Span, Token, TokenKind};
use std::fmt;

/// Strictly minimal expression AST: ONLY `Δ`, references to definitions, and application.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    Delta,
    Ref(String),
    Qualified(String, String),
    App(Box<Expr>, Box<Expr>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImportSpec {
    Module {
        path: String,
        alias: Option<String>,
    },
    From {
        path: String,
        items: FromItems,
    },
    Binary {
        path: String,
        name: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FromItems {
    All,
    Named(Vec<(String, Option<String>)>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stmt {
    Import(ImportSpec, Span),
    Def {
        name: String,
        body: Expr,
        normalize: bool,
        span: Span,
    },
    Eval(Expr, Span),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Program {
    pub stmts: Vec<Stmt>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub span: Span,
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "parse error at {}: {}", self.span, self.message)
    }
}

impl std::error::Error for ParseError {}

pub fn parse_program(src: &str) -> Result<Program, String> {
    let tokens = lex(src).map_err(|e| e.to_string())?;
    let mut p = Parser::new(tokens);
    p.parse_program().map_err(|e| e.to_string())
}

pub fn parse_expr(src: &str) -> Result<Expr, String> {
    let tokens = lex(src).map_err(|e| e.to_string())?;
    let mut p = Parser::new(tokens);
    let expr = p.parse_expr().map_err(|e| e.to_string())?;
    p.skip_semis();
    if !matches!(p.peek().kind, TokenKind::Eof) {
        return Err(ParseError {
            span: p.peek().span,
            message: format!("unexpected trailing token `{:?}`", p.peek().kind),
        }
        .to_string());
    }
    Ok(expr)
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Self { tokens, pos: 0 }
    }

    fn peek(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn peek_next(&self) -> Option<&Token> {
        self.tokens.get(self.pos + 1)
    }

    fn bump(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn skip_semis(&mut self) {
        while matches!(self.peek().kind, TokenKind::Semi) {
            self.bump();
        }
    }

    fn expect(&mut self, expected: &TokenKind, desc: &str) -> Result<Token, ParseError> {
        if &self.peek().kind == expected {
            Ok(self.bump())
        } else {
            Err(ParseError {
                span: self.peek().span,
                message: format!("expected {}, found `{:?}`", desc, self.peek().kind),
            })
        }
    }

    fn expect_ident(&mut self, desc: &str) -> Result<String, ParseError> {
        match &self.peek().kind {
            TokenKind::Ident(s) => {
                let s = s.clone();
                self.bump();
                Ok(s)
            }
            other => Err(ParseError {
                span: self.peek().span,
                message: format!("expected {}, found `{:?}`", desc, other),
            }),
        }
    }

    fn parse_program(&mut self) -> Result<Program, ParseError> {
        let mut stmts = Vec::new();
        loop {
            self.skip_semis();
            match self.peek().kind {
                TokenKind::Eof => break,
                TokenKind::Import => stmts.push(self.parse_import()?),
                TokenKind::From => stmts.push(self.parse_from_import()?),
                TokenKind::Norm => {
                    let span = self.bump().span;
                    self.expect(&TokenKind::Def, "`def` after `norm`")?;
                    stmts.push(self.parse_def_body(true, span)?);
                }
                TokenKind::Def => {
                    let span = self.bump().span;
                    stmts.push(self.parse_def_body(false, span)?);
                }
                TokenKind::Eval => {
                    let span = self.bump().span;
                    let expr = self.parse_expr()?;
                    stmts.push(Stmt::Eval(expr, span));
                }
                _ => {
                    return Err(ParseError {
                        span: self.peek().span,
                        message: format!(
                            "expected top-level statement (`import`, `from`, `def`, `norm def`, or `eval`), found `{:?}`",
                            self.peek().kind
                        ),
                    });
                }
            }
        }
        Ok(Program { stmts })
    }

    fn parse_module_path(&mut self) -> Result<String, ParseError> {
        match &self.peek().kind {
            TokenKind::StringLit(s) => {
                let s = s.clone();
                self.bump();
                Ok(s)
            }
            TokenKind::Ident(_) => {
                let mut parts = vec![self.expect_ident("module path")?];
                while matches!(self.peek().kind, TokenKind::Slash) {
                    self.bump();
                    parts.push(self.expect_ident("module path segment")?);
                }
                Ok(parts.join("/"))
            }
            other => Err(ParseError {
                span: self.peek().span,
                message: format!("expected module path or string literal, found `{:?}`", other),
            }),
        }
    }

    fn parse_import(&mut self) -> Result<Stmt, ParseError> {
        let span = self.bump().span;
        if matches!(self.peek().kind, TokenKind::Bin) {
            self.bump();
            let path = match &self.peek().kind {
                TokenKind::StringLit(s) => {
                    let s = s.clone();
                    self.bump();
                    s
                }
                other => {
                    return Err(ParseError {
                        span: self.peek().span,
                        message: format!(
                            "expected string path after `import bin`, found `{:?}`",
                            other
                        ),
                    });
                }
            };
            self.expect(&TokenKind::As, "`as` in `import bin`")?;
            let name = self.expect_ident("binding name")?;
            return Ok(Stmt::Import(ImportSpec::Binary { path, name }, span));
        }

        let path = self.parse_module_path()?;
        let alias = if matches!(self.peek().kind, TokenKind::As) {
            self.bump();
            Some(self.expect_ident("module alias")?)
        } else {
            None
        };
        Ok(Stmt::Import(ImportSpec::Module { path, alias }, span))
    }

    fn parse_from_import(&mut self) -> Result<Stmt, ParseError> {
        let span = self.bump().span;
        let path = self.parse_module_path()?;
        self.expect(&TokenKind::Import, "`import` in `from ... import`")?;
        let items = if matches!(self.peek().kind, TokenKind::Star) {
            self.bump();
            FromItems::All
        } else {
            let mut list = Vec::new();
            loop {
                let name = self.expect_ident("imported symbol")?;
                let alias = if matches!(self.peek().kind, TokenKind::As) {
                    self.bump();
                    Some(self.expect_ident("symbol alias")?)
                } else {
                    None
                };
                list.push((name, alias));
                if matches!(self.peek().kind, TokenKind::Comma) {
                    self.bump();
                } else {
                    break;
                }
            }
            FromItems::Named(list)
        };
        Ok(Stmt::Import(ImportSpec::From { path, items }, span))
    }

    fn parse_def_body(&mut self, normalize: bool, span: Span) -> Result<Stmt, ParseError> {
        let name = self.expect_ident("definition name")?;
        self.expect(&TokenKind::Eq, "`=` in `def name = expr`")?;
        let body = self.parse_expr()?;
        Ok(Stmt::Def {
            name,
            body,
            normalize,
            span,
        })
    }

    fn parse_expr(&mut self) -> Result<Expr, ParseError> {
        let mut acc = self.parse_atom()?;
        loop {
            match self.peek().kind {
                TokenKind::Delta | TokenKind::Ident(_) | TokenKind::LParen => {
                    let arg = self.parse_atom()?;
                    acc = Expr::App(Box::new(acc), Box::new(arg));
                }
                _ => break,
            }
        }
        Ok(acc)
    }

    fn parse_atom(&mut self) -> Result<Expr, ParseError> {
        match self.peek().kind.clone() {
            TokenKind::Delta => {
                self.bump();
                Ok(Expr::Delta)
            }
            TokenKind::Ident(name) => {
                self.bump();
                if matches!(self.peek().kind, TokenKind::Dot)
                    && matches!(self.peek_next().map(|t| &t.kind), Some(TokenKind::Ident(_)))
                {
                    self.bump();
                    let member = self.expect_ident("qualified member")?;
                    Ok(Expr::Qualified(name, member))
                } else {
                    Ok(Expr::Ref(name))
                }
            }
            TokenKind::LParen => {
                self.bump();
                let e = self.parse_expr()?;
                self.expect(&TokenKind::RParen, "`)`")?;
                Ok(e)
            }
            other => Err(ParseError {
                span: self.peek().span,
                message: format!("expected expression, found `{:?}`", other),
            }),
        }
    }
}
