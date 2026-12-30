//! Parse TypeScript source into SWC AST modules with spanned syntax diagnostics.
use perry_parser::{Spanned, parse_typescript_with_cache, swc_ecma_ast as ast};
use perry_wit_diagnostics::Result;
use perry_wit_diagnostics::{Diagnostic, SourceSpan, codes};
use swc_ecma_parser::{Parser, Syntax, TsSyntax, error::SyntaxError, lexer::Lexer};
use swc_ecma_visit::VisitMutWith;

fn parser(source: &str, syntax: Syntax) -> Parser<Lexer<'_>> {
    let end = swc_common::BytePos(source.len() as u32 + 1);
    let input = swc_common::input::StringInput::new(source, swc_common::BytePos(1), end);
    Parser::new_from(Lexer::new(syntax, Default::default(), input, None))
}

/// The parser reports these in sloppy code too, where some of them are allowed.
const JUDGED_BY_EARLY_ERRORS: [&str; 2] = [
    "Declaration is not allowed",
    "Function cannot be labelled in strict mode",
];

pub(super) fn is_script(source: &str) -> bool {
    let mut parser = parser(source, Syntax::default());
    let Ok(script) = parser.parse_script() else {
        return false;
    };
    let sloppy = !super::scripts::is_strict(&script.body);
    let module = ast::Module {
        span: script.span,
        body: script.body.into_iter().map(ast::ModuleItem::Stmt).collect(),
        shebang: None,
    };
    let left_to_early_errors =
        |error: &swc_ecma_parser::error::Error| matches!(error.kind(), SyntaxError::DeclNotAllowed);
    parser.take_errors().iter().all(left_to_early_errors)
        && super::early_errors::first(&module, sloppy).is_none()
}

pub(crate) fn parse(source: &str, identity: &str) -> Result<ast::Module> {
    let mut cache = Default::default();
    let mut parsed = parse_typescript_with_cache(source, &format!("{identity}.mts"), &mut cache)
        .map_err(|error| {
            // The pinned wrapper discards fatal spans; recover SWC metadata directly.
            let mut diagnostic =
                Diagnostic::new(codes::PARSE_ERROR, format!("Parsing {identity}: {error}"));
            let syntax = Syntax::Typescript(TsSyntax::default());
            if let Err(failure) = parser(source, syntax).parse_module() {
                let span = failure.span();
                diagnostic = diagnostic.with_span(SourceSpan::new(
                    identity,
                    source,
                    span.lo.0.saturating_sub(1) as usize,
                    span.hi.0.saturating_sub(1) as usize,
                ));
            }
            diagnostic
        })?;
    let sloppy = super::scripts::is_sloppy(&parsed.module, identity);
    let early = super::early_errors::first(&parsed.module, sloppy);
    parsed
        .module
        .visit_mut_with(&mut super::switches::DeclareAhead);
    if sloppy {
        super::scripts::desugar(&mut parsed.module, identity);
    }
    let mut reported = parsed.diagnostics.iter();
    let rejected = reported
        .find(|diagnostic| !(sloppy && JUDGED_BY_EARLY_ERRORS.contains(&&*diagnostic.message)));
    let error = rejected
        .map(|error| (error.message.clone(), error.span.start, error.span.end))
        .or_else(|| early.map(|(span, message)| (message, span.lo.0, span.hi.0)));
    if let Some((message, start, end)) = error {
        return Err(
            Diagnostic::new(codes::PARSE_ERROR, format!("Parsing {identity}: {message}"))
                .with_span(SourceSpan::new(
                    identity,
                    source,
                    start.saturating_sub(1) as usize,
                    end.saturating_sub(1) as usize,
                )),
        );
    }
    Ok(parsed.module)
}
