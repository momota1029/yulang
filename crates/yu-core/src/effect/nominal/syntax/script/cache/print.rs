//! The print CLI may reuse checked code, never output. The ordinary
//! renderer receives the current arguments, resources, fonts and host.
use super::super::{Event, Program, Script, Step};
use super::super::{
    HashMap, Prelude,
    document::{Inputs, print::Window},
    host, render,
};
use super::{Buffer, Lock, Manifest, Request, saved};
use crate::effect::nominal::syntax::SourceFile;
use std::{cell::OnceCell, collections::BTreeSet, io::Write, sync::Arc};

mod bundled;
pub(in super::super) use bundled::restore;
mod tape;

const VERSION: &[u8] = concat!("YUPRINT8", env!("YULANG_IMAGE_BUILD")).as_bytes();

#[derive(Default)]
pub(in super::super) struct Capture(OnceCell<Buffer>);

type Sites = Vec<(usize, host::Labels)>;

impl Capture {
    // Run before the VM prepares sums, assignments and selections.
    pub(in super::super) fn record(
        &self,
        code: &Program,
        steps: &[Step],
        events: &[Event],
        sites: &HashMap<usize, host::Location>,
        window: Option<Window>,
    ) -> Option<()> {
        let mut out = Buffer(Vec::new());
        let mut labels = sites
            .iter()
            .map(|(&pc, site)| (pc, site.labels()))
            .collect::<Vec<_>>();
        labels.sort_unstable_by_key(|&(pc, _)| pc);
        postcard::to_io(&window, &mut out).ok()?;
        tape::encode(&mut out, |writer| {
            postcard::to_io(&(steps, events, &labels), &mut *writer).ok()?;
            code.image().save_print(writer)
        })?;
        self.0.set(out).ok()
    }
}

pub(in super::super) struct Checked {
    pub(in super::super) script: Script,
    pub(in super::super) strings: BTreeSet<String>,
}

impl Request<'_> {
    pub(in super::super) fn publish_print(
        &self,
        link: &super::Link,
        capture: &Capture,
        strings: &BTreeSet<String>,
    ) -> Option<()> {
        let code = capture.0.get()?;
        let manifest = self.input_manifest(link)?;
        let mut out = Buffer(VERSION.to_vec());
        postcard::to_io(&(&manifest, strings), &mut out).ok()?;
        out.write_all(&code.0).ok()?;
        saved(&self.path, self.text)?;
        manifest.check(&self.path, self.text)?;
        self.slot.replace(&out.0)
    }

    pub(in super::super) fn load_print(
        &self,
        lib: &Prelude,
        file: &std::path::Path,
        lock: Option<&mut Lock>,
    ) -> Option<Checked> {
        let bytes = self.slot.read()?;
        let source = bytes.strip_prefix(VERSION)?;
        let ((manifest, mut strings), code): ((Manifest<'_>, _), _) =
            postcard::take_from_bytes(source).ok()?;
        let mut staged = lock.as_deref().map(Lock::for_replay);
        let (window, code): (Option<Window>, _) = postcard::take_from_bytes(code).ok()?;
        let edit = if manifest.text == self.text {
            manifest.replay(&self.path, self.text, staged.as_mut())?;
            None
        } else {
            let window = window?;
            // Recheck the archived revision's complete set of inputs.
            // Only the new revision's lock can be published to the caller.
            let mut previous = lock.as_deref().map(Lock::for_replay);
            manifest.replay(&self.path, manifest.text, previous.as_mut())?;
            let before = lib
                .surface_for_lock(Arc::from(manifest.text), Some(file), previous.as_mut())
                .ok()?;
            let surface = lib
                .surface_for_lock(Arc::from(self.text), Some(file), staged.as_mut())
                .ok()?;
            // A first or last formula changes surface features. In this
            // case link both inputs to check the actual math dependency.
            let local = before.math == surface.math
                && manifest.modules.is_empty()
                && manifest.searches.is_empty()
                && Inputs::local_projection(&before, &surface);
            let revision = |surface, text: &str, plan: Option<&mut Lock>| {
                if local {
                    let (key, inputs) = Inputs::local_plan(surface, text, window.paper)?;
                    return Some((key, inputs, None));
                }
                let link = lib
                    .link_with_lock(surface, Some(file), false, None, None, plan)
                    .ok()??;
                let current = self.input_manifest(&link)?;
                if current.resolved != manifest.resolved || current.modules != manifest.modules {
                    return None;
                }
                let (key, inputs) = Inputs::printable(surface, text, &link)?;
                Some((key, inputs, Some(link)))
            };
            let (old, ..) = revision(&before, manifest.text, previous.as_mut())?;
            let (new, inputs, link) = revision(&surface, self.text, staged.as_mut())?;
            if old != new {
                return None;
            }
            strings = BTreeSet::new();
            render::math_literals(&surface.root, link.as_ref(), |s| {
                strings.insert(s.to_owned());
            });
            Some((window, inputs))
        };
        let mut script = decode(code)?;
        if let Some((window, inputs)) = edit {
            script = window.bind(script, &inputs)?;
        }
        script.render_sources = manifest
            .modules
            .into_iter()
            .map(|(path, text)| SourceFile(Arc::new((path, Arc::from(text)))))
            .collect();
        if let (Some(plan), Some(replayed)) = (lock, staged) {
            *plan = replayed;
        }
        Some(Checked { script, strings })
    }
}

fn decode(code: &[u8]) -> Option<Script> {
    let code = tape::decode(code)?;
    let (mut steps, rest) = column::<Step>(&code)?;
    let (events, rest) = column::<Event>(rest)?;
    let (sites, image) = postcard::take_from_bytes::<Sites>(rest).ok()?;
    let program = Program::from_print_image(image, events.len())?;
    drop(code);
    if !program.check_steps(&mut steps, |i| Event::kind(&events, i)) {
        return None;
    }
    let mut script = Script::new(program, steps, events);
    script.host_sites = sites
        .into_iter()
        .map(|(pc, labels)| (pc, host::Location::Printed(Box::new(labels))))
        .collect();
    Some(script)
}

// Standard article columns exceed serde's 1 MiB initial reservation.
// Ask postcard for the ordinary sequence length, keeping its native
// width and truncation checks. Only the reservation is capped.
fn column<'a, T: serde::Deserialize<'a>>(bytes: &'a [u8]) -> Option<(Vec<T>, &'a [u8])> {
    use serde::{Deserializer, de::SeqAccess};
    use std::marker::PhantomData;

    struct Column<T>(PhantomData<T>);

    impl<'de, T: serde::Deserialize<'de>> serde::de::Visitor<'de> for Column<T> {
        type Value = Vec<T>;

        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a sequence of print instructions or events")
        }

        fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Vec<T>, A::Error> {
            let mut values = Vec::with_capacity(seq.size_hint().unwrap_or(0).min(1 << 18));
            while let Some(value) = seq.next_element()? {
                values.push(value);
            }
            Ok(values)
        }
    }

    let mut input = postcard::Deserializer::from_bytes(bytes);
    let values = input.deserialize_seq(Column(PhantomData)).ok()?;
    Some((values, input.finalize().ok()?))
}

#[cfg(test)]
mod tests {
    use super::{Event, Step, column};
    use crate::{interval::Base, recursive::branch::handlers::Kind};

    #[test]
    fn print_columns_consume_exactly_their_serialized_elements() {
        let steps = [Step::Eval(300), Step::Jump(1)];
        let events = [Event::Private, Event::Root];
        let bytes = postcard::to_stdvec(&(&steps[..], &events[..], 99u8)).unwrap();
        let (read, tail) = column::<Step>(&bytes).unwrap();
        assert!(matches!(read.as_slice(), [Step::Eval(300), Step::Jump(1)]));
        let (read, tail) = column::<Event>(tail).unwrap();
        assert!(matches!(read.as_slice(), [Event::Private, Event::Root]));
        assert_eq!(tail, &[99]);
        let empty = column::<Event>(&[0, 99]).unwrap();
        assert!(empty.0.is_empty());
        assert_eq!(empty.1, &[99]);
        for end in 0..postcard::to_stdvec(&steps[..]).unwrap().len() {
            assert!(column::<Step>(&bytes[..end]).is_none());
        }
        assert!(column::<Event>(&postcard::to_stdvec(&usize::MAX).unwrap()).is_none());
        assert!(column::<Event>(&[1, 127]).is_none());
        let mut overlong = vec![0x80; (usize::BITS as usize).div_ceil(7)];
        overlong.push(0);
        assert!(column::<Event>(&overlong).is_none());
    }

    #[test]
    fn print_events_drop_only_compiler_metadata() {
        let events = [
            Event::Private,
            Event::List {
                writer: None,
                tag: Some(Base::Int),
            },
            Event::Opaque(Kind::Queue(3, 7)),
            Event::Root,
            Event::ScalarRoot,
            Event::Write,
            Event::Destination,
            Event::Command,
        ];
        let bytes = postcard::to_stdvec(&events).unwrap();
        let restored: [Event; 8] = postcard::from_bytes(&bytes).unwrap();
        assert!(matches!(
            restored,
            [
                Event::Private,
                Event::List {
                    writer: None,
                    tag: None
                },
                Event::Opaque(Kind::Queue(3, 7)),
                Event::Root,
                Event::ScalarRoot,
                Event::Write,
                Event::Destination,
                Event::Command,
            ]
        ));
        assert!(postcard::to_stdvec(&Event::Pending(0)).is_err());
    }
}
