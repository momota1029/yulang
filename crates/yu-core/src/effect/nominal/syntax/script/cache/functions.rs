//! A private, locally verified interface. The linker still runs on every
//! lookup, including version selection and whole-release source validation.
//! Nothing in a downloaded manifest can install an inferred type.
use super::{Buffer, LIMIT, Link, Slot, absolute, enabled};
use crate::effect::nominal::syntax::{K, surface::Surface};
use serde::{Serialize, de::DeserializeOwned};

const VERSION: &[u8] = concat!("YUFN03", env!("YULANG_IMAGE_BUILD")).as_bytes();

pub(in super::super) struct Functions {
    slot: Slot,
    inputs: Buffer,
    staged: bool,
    #[cfg(test)]
    pub(in super::super) restored: Vec<String>,
}

impl Functions {
    #[cfg(test)]
    pub(in super::super) fn isolated(root: &std::path::Path) -> Self {
        Self {
            slot: Slot::at(&root.join("cache"), &root.join("main.yu")),
            inputs: Buffer(VERSION.to_vec()),
            staged: false,
            restored: Vec::new(),
        }
    }

    pub(in super::super) fn new(link: &Link, surface: &Surface, cps: bool) -> Option<Self> {
        if link.sources.is_empty()
            || link.searches.is_empty()
            || !surface.sites.local_libraries.is_empty()
            || !surface.sites.programs.is_empty()
            || !link.searches.iter().all(|s| s.in_release())
            || !enabled()
        {
            return None;
        }

        let directory = link.disk_entry.as_ref()?.parent()?;

        // Only ordinary bindings and expressions may vary between clients.
        // The solver always checks those, including their initialization.
        // Operators, types, casts and instances could affect other components.
        let mut imports = Vec::new();
        for node in surface.root.children() {
            match node.kind() {
                K::UseDeclaration => imports.push((
                    u32::from(node.text_range().start()),
                    node.text().to_string(),
                )),
                K::BindingStatement | K::OperatorChain | K::BlockStatementSeparator => (),
                _ => return None,
            }
        }
        if imports.is_empty() {
            return None;
        }

        let mut files = Vec::with_capacity(link.sources.len());
        let mut size = 0usize;
        for (root, file) in &link.sources {
            size = size.checked_add(file.text().len())?;
            if size > LIMIT
                || !root.children().all(|n| match n.kind() {
                    K::BindingStatement | K::OperatorChain => true,
                    K::ModDeclaration => !n.children().any(|c| {
                        matches!(c.kind(), K::IndentedStatementBlock | K::TestModuleMarker)
                    }),
                    K::UseDeclaration | K::BlockStatementSeparator => true,
                    _ => false,
                })
            {
                return None;
            }
            files.push((absolute(file)?, file.text()));
        }
        let slot = Slot::for_library(&files.first()?.0)?;
        // Observations can also activate standard declarations implicitly.
        let switches = [
            surface.handlers,
            surface.flow,
            surface.args,
            surface.float_rows,
            surface.hdf5,
            surface.read_stream,
            surface.time,
            surface.files,
            surface.net,
            surface.config,
            surface.testing,
            surface.math,
            surface.math_type,
            surface.sites.control_names,
            surface.sites.parser_actions,
        ];
        let context = (cps, switches, directory, imports, &link.searches, files);
        let mut inputs = Buffer(VERSION.to_vec());
        postcard::to_io(&context, &mut inputs).ok()?;
        Some(Self {
            slot,
            inputs,
            staged: false,
            #[cfg(test)]
            restored: Vec::new(),
        })
    }

    // Records arrive in producer solve order. Decode only into private
    // storage. The caller drops that storage on any failure, even at EOF.
    pub(in super::super) fn load<T: DeserializeOwned>(
        &self,
        candidates: usize,
        mut accept: impl FnMut(T) -> Option<()>,
    ) -> Option<()> {
        let raw = self.slot.read()?;
        let data = raw.strip_prefix(self.inputs.0.as_slice())?;
        let (size, mut data) = postcard::take_from_bytes::<usize>(data).ok()?;
        if candidates != size || data.is_empty() {
            return None;
        }
        for _ in 0..candidates {
            let (record, tail) = postcard::take_from_bytes(data).ok()?;
            accept(record)?;
            data = tail;
            if data.is_empty() {
                return Some(());
            }
        }
        None
    }

    // Hand the bounded buffer to the schedule. Only one graph needs to
    // be serialized at a time, even if the whole group exceeds LIMIT.
    pub(in super::super) fn writer(&mut self, candidates: usize) -> Option<FunctionWriter> {
        let mut buffer = Buffer(std::mem::take(&mut self.inputs.0));
        postcard::to_io(&candidates, &mut buffer).ok()?;
        Some(FunctionWriter { buffer, any: false })
    }

    pub(in super::super) fn stage(&mut self, writer: FunctionWriter) {
        self.staged = writer.any;
        self.inputs = writer.buffer;
    }

    // The remaining checks of the client, including lowering, may fail.
    pub(in super::super) fn publish(batch: Option<Self>) {
        if let Some(batch) = batch
            && batch.staged
        {
            let _ = batch.slot.replace(&batch.inputs.0);
        }
    }
}

pub(in super::super) struct FunctionWriter {
    buffer: Buffer,
    any: bool,
}

impl FunctionWriter {
    // Consume the writer so that a truncated record cannot be published.
    pub(in super::super) fn append(mut self, record: &impl Serialize) -> Option<Self> {
        postcard::to_io(record, &mut self.buffer).ok()?;
        self.any = true;
        Some(self)
    }
}

#[test]
fn a_truncated_batch_cannot_replace_an_earlier_success() {
    let dir = tempfile::tempdir().unwrap();
    let batch = || Functions::isolated(dir.path());
    let mut first = batch();
    let writer = first.writer(2).unwrap().append(&7u8).unwrap();
    first.stage(writer);
    Functions::publish(Some(first));

    let mut second = batch();
    let mut writer = second.writer(2).unwrap().append(&3u8).unwrap();
    writer.buffer.0.resize(LIMIT, 0);
    assert!(writer.append(&4u8).is_none());
    Functions::publish(Some(second));
    let mut found = Vec::new();
    batch()
        .load(2, |n: u8| {
            found.push(n);
            Some(())
        })
        .unwrap();
    assert_eq!(found, [7]);
    assert!(batch().load(1, |_: u8| Some(())).is_none());
}
