//! Compare one lookup per line against lean/RunMethods.lean.

#[path = "check_methods/program.rs"]
mod program;

use serde::Deserialize;
use std::collections::HashSet;
use std::io::{self, BufRead};
use yu_core::method::block::{Head, Member, Snapshot};
use yu_core::method::feedback::{self, Site, Watch};
use yu_core::method::{Direct, Scope, Selection, Slot, Target, parents};

#[derive(Deserialize)]
enum Sample {
    Program(Box<program::Sample>),
    Row(Query),
    Block(Block),
    Feedback(Feedback),
    Demands {
        edges: Vec<(u64, u64)>,
        items: Vec<yu_core::method::demand::Demand>,
        groups: Vec<(u64, Vec<usize>)>,
    },
}

#[derive(Deserialize)]
struct Block {
    members: Vec<Member>,
    effect_methods: Methods,
    name: u64,
    expected: Option<Vec<Answer>>,
}

#[derive(Deserialize)]
struct Answer {
    owner: u64,
    heads: HashSet<Head>,
    target: Selection<Target>,
}

impl Block {
    fn check(self) -> bool {
        let actual = Snapshot::finish(&self.members);
        assert_eq!(
            actual.is_some(),
            self.expected.is_some(),
            "{:?}",
            self.members
        );
        let Some(answers) = self.expected else {
            return false;
        };
        let actual = actual.unwrap();
        let scope = Scope {
            effect_methods: self.effect_methods.into_iter().collect(),
            ..Scope::default()
        };
        assert!(
            answers
                .iter()
                .map(|a| a.owner)
                .eq(self.members.iter().map(|m| m.name))
        );
        for a in answers {
            assert_eq!(actual.heads(a.owner).collect::<HashSet<_>>(), a.heads);
            assert_eq!(actual.resolve(a.owner, &scope, self.name, None), a.target);
        }
        true
    }
}

#[derive(Deserialize)]
struct Feedback {
    members: Vec<Member>,
    effect_methods: Methods,
    sites: Vec<[u64; 3]>,
    answers: Vec<Selection<Target>>,
    valid: bool,
    rounds: usize,
    heads: HashSet<(u64, Head)>,
}

impl Feedback {
    fn check(self) {
        let scope = Scope {
            effect_methods: self.effect_methods.into_iter().collect(),
            ..Scope::default()
        };
        let watches: Vec<_> = self
            .sites
            .into_iter()
            .map(|[caller, producer, name]| Watch {
                caller,
                producer,
                site: Site {
                    scope: &scope,
                    name,
                    receiver: None,
                },
            })
            .collect();
        let r = feedback::resolve(&self.members, &watches);
        assert_eq!(r.answers, self.answers, "{:?}", self.members);
        assert_eq!(r.annotations_valid, self.valid);
        assert_eq!(r.rounds, self.rounds);
        let owners = self
            .members
            .iter()
            .map(|m| m.name)
            .chain(watches.iter().map(|w| w.caller));
        let heads: HashSet<_> = owners
            .flat_map(|i| r.rows.heads(i).map(move |h| (i, h)))
            .collect();
        assert_eq!(heads, self.heads);
    }
}

type Methods = Vec<((u64, u64), u64)>;

#[derive(Debug, Deserialize)]
struct Query {
    name: u64,
    receiver: Option<Vec<Direct>>,
    roles: Vec<u64>,
    role_methods: Methods,
    effect_methods: Methods,
    slots: Vec<Slot<[i64; 2]>>,
    visible: Vec<u64>,
    expected: Selection<Target>,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut count = 0;
    let mut program_ok = 0;
    let mut program_err = 0;
    let mut waves = 0;
    let mut partitions = 0;
    let mut accepted = 0;
    let mut rejected = 0;
    let mut kinds = [false; 6];
    for line in io::stdin().lock().lines() {
        let q = match serde_json::from_str(&line?)? {
            Sample::Row(q) => q,
            Sample::Program(p) => {
                if p.check() {
                    program_ok += 1;
                } else {
                    program_err += 1;
                }
                continue;
            }
            Sample::Demands {
                edges,
                items,
                mut groups,
            } => {
                let mut graph = yu_core::method::demand::Requirements::default();
                for (role, need) in edges {
                    graph.require(role, need);
                }
                let mut found: Vec<_> = graph
                    .group(&items)
                    .into_iter()
                    .map(|g| (g.role, g.origins))
                    .collect();
                found.sort_unstable();
                groups.sort_unstable();
                assert_eq!(found, groups, "{items:?}");
                partitions += 1;
                continue;
            }
            Sample::Feedback(f) => {
                f.check();
                waves += 1;
                continue;
            }
            Sample::Block(b) => {
                if b.check() {
                    accepted += 1;
                } else {
                    rejected += 1;
                }
                continue;
            }
        };
        let scope = Scope {
            roles: q.roles,
            role_methods: q.role_methods.into_iter().collect(),
            effect_methods: q.effect_methods.into_iter().collect(),
        };
        assert!(
            parents(&q.slots).eq(q.visible),
            "visible parents for {:?}",
            q.slots
        );
        let found = scope.resolve(q.name, q.receiver.as_deref(), parents(&q.slots));
        assert_eq!(
            found,
            q.expected,
            "lookup {} for {:?} on {:?}",
            count + 1,
            q.name,
            q.slots
        );
        kinds[match found {
            Selection::Missing => 0,
            Selection::Ambiguous => 1,
            Selection::Unique(Target::Direct(_)) => 2,
            Selection::Unique(Target::Role(..)) => 3,
            Selection::Unique(Target::Effect(..)) => 4,
            Selection::Unique(Target::RequireField) => 5,
        }] = true;
        count += 1;
    }
    if kinds.contains(&false) {
        return Err("expected every kind of method selection".into());
    }
    if accepted == 0 || rejected == 0 {
        return Err("expected both accepted and rejected blocks".into());
    }
    if waves == 0 {
        return Err("expected recursive feedback cases".into());
    }
    if program_ok == 0 || program_err == 0 {
        return Err("expected accepted and rejected demand programs".into());
    }
    println!(
        "{program_ok} accepted, {program_err} rejected component demand programs matched Lean"
    );
    println!(
        "{partitions} demand partitions, {count} method selections, {accepted} accepted and {rejected} rejected row blocks, {waves} feedback blocks matched Lean"
    );
    Ok(())
}
