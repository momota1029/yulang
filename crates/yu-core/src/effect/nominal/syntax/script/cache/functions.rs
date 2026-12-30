//! A private, locally verified interface. The linker still runs on every
//! lookup, including version selection and whole-release source validation.
//! Nothing in a downloaded manifest can install an inferred type.
use super::{Buffer, LIMIT, Link, Slot, absolute, enabled};
use crate::effect::nominal::syntax::{K, surface::Surface};
use serde::{Serialize, de::DeserializeOwned};

const VERSION: &[u8] = concat!("YUFN02", env!("YULANG_IMAGE_BUILD")).as_bytes();

pub(in super::super) struct Functions {
    slot: Slot,
    inputs: Buffer,
    staged: bool,
}

impl Functions {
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
        })
    }

    // One optional record per release candidate in order. Decode into
    // detached schemes first, leaving the driver's headers untouched.
    pub(in super::super) fn load<T: DeserializeOwned, R>(
        &self,
        count: usize,
        mut restore: impl FnMut(usize, T) -> Option<R>,
    ) -> Option<Vec<R>> {
        let raw = self.slot.read()?;
        let mut data = raw.strip_prefix(self.inputs.0.as_slice())?;
        let mut values = Vec::with_capacity(count);
        for i in 0..count {
            let (record, tail) = postcard::take_from_bytes(data).ok()?;
            values.push(restore(i, record)?);
            data = tail;
        }
        data.is_empty().then_some(values)
    }

    // Missing entries are deliberate. A failed write invalidates the entire
    // batch. Avoid replacing a slot if no component can be reused.
    pub(in super::super) fn stage<T: Serialize>(
        &mut self,
        mut records: impl Iterator<Item = Option<T>>,
    ) {
        let mut any = false;
        self.staged = records.all(|record| {
            any |= record.is_some();
            postcard::to_io(&record, &mut self.inputs).is_ok()
        }) && any;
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
