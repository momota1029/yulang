//! The print CLI may reuse checked code, never output. The ordinary
//! renderer receives the current arguments, resources, fonts and host.
use super::super::{Event, Kind, Program, Script, Step};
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

const VERSION: &[u8] = concat!("YUPRINT7", env!("YULANG_IMAGE_BUILD")).as_bytes();

#[derive(Default)]
pub(in super::super) struct Capture(OnceCell<Buffer>);

type Instructions = (Vec<Step>, Vec<Action>, Vec<(usize, host::Labels)>);

#[derive(serde::Serialize, serde::Deserialize)]
enum Action {
    Private,
    List,
    Opaque(Kind),
    Root,
    ScalarRoot,
    Write,
    Destination,
    Command,
}

impl Action {
    fn save(event: &Event) -> Option<Self> {
        Some(match event {
            Event::Private => Self::Private,
            Event::Pending(_) => return None,
            Event::List { .. } => Self::List,
            Event::Opaque(kind) => Self::Opaque(*kind),
            Event::Root => Self::Root,
            Event::ScalarRoot => Self::ScalarRoot,
            Event::Write => Self::Write,
            Event::Destination => Self::Destination,
            Event::Command => Self::Command,
        })
    }

    fn restore(self) -> Event {
        match self {
            Self::Private => Event::Private,
            Self::List => Event::List {
                writer: None,
                tag: None,
            },
            Self::Opaque(kind) => Event::Opaque(kind),
            Self::Root => Event::Root,
            Self::ScalarRoot => Event::ScalarRoot,
            Self::Write => Event::Write,
            Self::Destination => Event::Destination,
            Self::Command => Event::Command,
        }
    }
}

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
        let slots = events
            .iter()
            .map(Action::save)
            .collect::<Option<Vec<_>>>()?;
        let mut labels = sites
            .iter()
            .map(|(&pc, site)| (pc, site.labels()))
            .collect::<Vec<_>>();
        labels.sort_unstable_by_key(|&(pc, _)| pc);
        postcard::to_io(&window, &mut out).ok()?;
        tape::encode(&mut out, |writer| {
            postcard::to_io(&(steps, &slots, &labels), &mut *writer).ok()?;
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
    let ((mut steps, actions, sites), image): (Instructions, _) =
        postcard::take_from_bytes(&code).ok()?;
    let program = Program::from_print_image(image, actions.len())?;
    drop(code);
    let events = actions.into_iter().map(Action::restore).collect::<Vec<_>>();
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
