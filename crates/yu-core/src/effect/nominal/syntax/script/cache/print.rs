//! The print CLI may reuse checked code, never output. The ordinary
//! renderer receives the current arguments, resources, fonts and host.
use super::super::{Event, Kind, Program, Script, Step};
use super::super::{HashMap, host};
use super::{Buffer, Lock, Manifest, Request, saved};
use crate::effect::nominal::syntax::SourceFile;
use std::{cell::OnceCell, collections::BTreeSet, io::Write, sync::Arc};

const VERSION: &[u8] = concat!("YUPRINT3", env!("YULANG_IMAGE_BUILD")).as_bytes();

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
        postcard::to_io(&(steps, &slots, &labels), &mut out).ok()?;
        code.image().save_print(&mut out)?;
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

    pub(in super::super) fn load_print(&self, lock: Option<&mut Lock>) -> Option<Checked> {
        let bytes = self.slot.read()?;
        let source = bytes.strip_prefix(VERSION)?;
        let ((manifest, strings), code): ((Manifest<'_>, _), _) =
            postcard::take_from_bytes(source).ok()?;
        let mut staged = lock.as_deref().map(Lock::for_replay);
        manifest.replay(&self.path, self.text, staged.as_mut())?;
        let ((mut steps, actions, sites), image): (Instructions, _) =
            postcard::take_from_bytes(code).ok()?;
        let program = Program::from_print_image(image, actions.len())?;
        let events = actions.into_iter().map(Action::restore).collect::<Vec<_>>();
        if !program.check_steps(&mut steps, |i| Event::kind(&events, i)) {
            return None;
        }
        let mut script = Script::new(program, steps, events);
        script.host_sites = sites
            .into_iter()
            .map(|(pc, labels)| (pc, host::Location::Printed(Box::new(labels))))
            .collect();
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
