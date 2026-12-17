//! Replay every observed transfer starting at its originating bodies.
//! Only port graphs, ordered link endpoints and argument tags are inputs.
//! No previous answers or cached bit masks enter the reference computation.
use super::*;

#[derive(Default)]
pub(super) struct Reports {
    accepted: BTreeSet<String>,
    altered: BTreeSet<String>,
    dropped: bool,
    redirected: bool,
    invented: bool,
    high_bit: bool,
    ancestor: bool,
    depth: usize,
}

#[derive(Clone)]
pub(in super::super) struct Sent {
    parent: String,
    links: String,
}

fn bytes(xs: &[(Id, Flags)]) -> Vec<(Id, u8)> {
    xs.iter().map(|&(i, v)| (i, v.0)).collect()
}

pub(in super::super) fn sent(parent: &str, links: &[(Id, Id)], values: &[(Id, Flags)]) -> Sent {
    REPORT.with_borrow_mut(|report| {
        let Some(r) = report else { return };
        r.paths.delivery(parent, links, &bytes(values));
    });
    Sent {
        parent: parent.to_owned(),
        links: format!("{links:?}"),
    }
}

pub(super) struct Frame {
    entries: Vec<String>,
    previous: Option<Sent>,
    received: Vec<(Id, u8)>,
}

impl Frame {
    pub(super) fn new(supplied: Option<&Arguments>, received: &[(Id, Flags)]) -> Self {
        Self {
            entries: Vec::new(),
            previous: supplied.map(|a| a.prior.clone().expect("unrecorded argument origin")),
            received: bytes(received),
        }
    }

    pub(super) fn entry(&mut self, i: Id, b: Base) {
        self.entries.push(format!("({i},.{})", b.name()));
    }
}

impl Reports {
    fn delivery(&mut self, parent: &str, links: &[(Id, Id)], values: &[(Id, u8)]) {
        let send = |v: &[(Id, u8)], expected| {
            format!(
                "example : checkSend [{parent}] {links:?} {v:?} = {expected} := by decide +kernel\n"
            )
        };
        self.accepted.insert(send(values, true));
        if values.is_empty() && !self.invented {
            self.altered.insert(send(&[(0, 1)], false));
            self.invented = true;
        }
        if let Some(&(first, _)) = values.first() {
            if !self.dropped {
                self.altered.insert(send(&values[1..], false));
                self.dropped = true;
            }
            if !self.redirected
                && let Some(&(_, dst)) = links.iter().find(|x| x.1 != first)
            {
                let mut other = values.to_vec();
                other[0].0 = dst;
                self.altered.insert(send(&other, false));
                self.redirected = true;
            }
        }
    }

    pub(super) fn observe(
        &mut self,
        snapshot: &str,
        mut frame: Frame,
        targets: &[&str],
        table: Option<&[Flags]>,
    ) -> String {
        let (parent, links) = frame
            .previous
            .map(|s| (s.parent, s.links))
            .unwrap_or_else(|| (String::new(), "[]".to_owned()));
        frame.entries.sort_unstable();
        let current = format!("⟨{snapshot}, [{}], {links}⟩", frame.entries.join(","));
        let check = |fs: &str, tab: Option<&[Flags]>, expected| {
            let words = match tab {
                Some(t) => format!("some {:?}", t.iter().map(|v| v.0).collect::<Vec<_>>()),
                None => "none".to_owned(),
            };
            format!(
                "example : check {current} [{fs}] ({:?},[{}],{words}) = {expected} := by decide +kernel\n",
                frame.received,
                targets.join(",")
            )
        };
        self.accepted.insert(check(&parent, table, true));
        if !self.high_bit
            && let Some(t) = table
            && !t.is_empty()
        {
            let mut other = t.to_vec();
            other[0].0 |= 16;
            self.altered.insert(check(&parent, Some(&other), false));
            self.high_bit = true;
        }
        if !self.ancestor && !parent.is_empty() {
            self.altered.insert(check("", table, false));
            self.ancestor = true;
        }
        let path = if parent.is_empty() {
            current
        } else {
            format!("{current},{parent}")
        };
        self.depth = self.depth.max(path.matches("⟨⟨#[").count());
        path
    }

    pub(super) fn write(self) {
        if let Some(path) = std::env::var_os("YULANG_CHAIN_REPORT") {
            let mut out = String::from(
                "import Yulang.ChainReplay\nopen Yulang.UnifiedInference.ChainReplay\n",
            );
            out.extend(self.accepted);
            out.extend(self.altered);
            std::fs::write(path, out).unwrap();
        }
        assert!(self.depth >= 3, "depth {}", self.depth);
        assert!(
            self.dropped && self.invented && self.redirected && self.ancestor && self.high_bit,
            "drop {} invent {} redirect {} ancestor {} high {}",
            self.dropped,
            self.invented,
            self.redirected,
            self.ancestor,
            self.high_bit
        );
    }
}
