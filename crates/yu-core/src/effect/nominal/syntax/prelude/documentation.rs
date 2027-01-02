//! Read the lossless trees before surface projection strips the documents.
use super::{Module, PRELUDE, Prelude, ScriptModule, TESTING, packed};
use std::sync::Arc;
use yu_syntax::{
    SyntaxNode,
    documentation::{Declaration, declarations},
    parse_file, scan_header,
};

impl Prelude {
    fn source_declarations(
        &self,
        file: &str,
        text: Arc<str>,
        private: bool,
    ) -> Result<Vec<Declaration>, String> {
        let parsed = parse_file(
            text.clone(),
            Arc::new(scan_header(text.clone())),
            self.syntax.clone(),
        );
        if let Some(error) = parsed.structural_recoveries().first() {
            return Err(format!("{file}: {error:?}"));
        }
        if let Some(error) = parsed
            .syntax_diagnostics()
            .map_err(|e| format!("{file}: {e:?}"))?
            .first()
        {
            return Err(format!("{file}: {error:?}"));
        }
        declarations(
            file,
            &SyntaxNode::new_root(parsed.green().clone()),
            &text,
            private,
        )
    }

    /// Use the source and operators shipped with this executable, even
    /// when the current directory contains a different copy of lib/std.
    pub fn standard_declarations(
        private: bool,
    ) -> Result<Vec<(&'static str, Vec<Declaration>)>, String> {
        let lib = Self::standard().map_err(|e| format!("prelude: {e:?}"))?;
        let (base, testing) = packed::bootstrap();
        let mut sources = vec![(
            "list.yu",
            lib.source_declarations(
                "list.yu",
                include_str!("../../../../../../../lib/std/list.yu").into(),
                private,
            )?,
        )];
        let roots = [
            ("prelude.yu", PRELUDE, base),
            ("testing.yu", TESTING, testing),
        ];
        for (file, text, tree) in roots
            .into_iter()
            .chain(Module::ALL.iter().map(|m| (m.file(), m.source(), m.tree())))
            .chain(
                ScriptModule::ALL
                    .iter()
                    .map(|m| (m.file(), m.source(), m.tree())),
            )
        {
            sources.push((
                file,
                declarations(file, &SyntaxNode::new_root(tree), text, private)?,
            ));
        }
        sources.sort_unstable_by_key(|(file, _)| std::path::Path::new(*file));
        Ok(sources)
    }
}
