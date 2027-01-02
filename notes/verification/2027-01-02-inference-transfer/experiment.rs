//! Private archive only. Test independent declarations using real row inference.
//! Each lane owns its driver and syntax cursors. Only closed schemes cross.
use super::*;

#[derive(Clone)]
pub struct Input(rowan::GreenNode);

pub struct Local {
    driver: Driver<'static>,
    functions: Vec<Rc<Definition>>,
}

pub struct Output {
    offset: usize,
    schemes: Vec<Arc<Scheme>>,
    sites: Vec<Vec<u8>>,
}

// The two families below are the only ones this experiment admits.
// Include parameter patterns: a join may attach its layout to a parameter.
#[derive(serde::Serialize, serde::Deserialize)]
struct Decision {
    index: usize,
    numeric: Option<Base>,
    column: Option<ColumnPlan>,
}

fn collect_sites(f: &Definition, d: &Decisions) -> (Vec<u8>, [usize; 4]) {
    let mut records = Vec::new();
    let mut counts = [0; 4];
    for (index, node) in library::library_sites(f).enumerate() {
        let numeric = d.representations.get(&node).copied();
        let column = d.column_plans.get(&node).cloned();
        if numeric.is_some() || column.is_some() {
            counts[0] += numeric.is_some() as usize;
            counts[3] += column.is_some() as usize;
            records.push(Decision {
                index,
                numeric,
                column,
            });
        }
    }
    let bytes = if records.is_empty() {
        Vec::new()
    } else {
        postcard::to_stdvec(&records).unwrap()
    };
    (bytes, counts)
}

// Independent verification walk. A Mapper contains a hash table whose
// bucket order can change on deserialization. Compare all keys and values.
fn checked_sites(f: &Definition, d: &Decisions) -> (Vec<u8>, [usize; 4]) {
    let mut sites = Vec::new();
    let mut counts = [0; 4];
    for (i, node) in library::library_sites(f).enumerate() {
        let numeric = d.representations.get(&node);
        let column = d.column_plans.get(&node).map(|plan| match plan {
            ColumnPlan::Mapper(mapper, origins) => {
                let sorted: std::collections::BTreeMap<_, _> = origins.iter().collect();
                (true, postcard::to_stdvec(&(mapper, sorted)).unwrap())
            }
            other => (false, postcard::to_stdvec(other).unwrap()),
        });
        if numeric.is_some() || column.is_some() {
            counts[0] += numeric.is_some() as usize;
            counts[3] += column.is_some() as usize;
            sites.push((i, numeric, column));
        }
    }
    (postcard::to_stdvec(&sites).unwrap(), counts)
}

fn lib() -> &'static Prelude {
    Prelude::standard().unwrap()
}

impl Input {
    pub fn parse(text: Arc<str>) -> Self {
        Self(lib().surface(text).unwrap().root.green().into_owned())
    }

    // Use the full parent and the original item index for every definition.
    pub fn open(&self, start: usize, count: usize) -> Local {
        let mut d = lib().script_driver(|_| false).unwrap();
        d.interfaces = text::Lookup::new(lib());
        let root = Node::new_root(self.0.clone());
        let functions = root
            .children()
            .enumerate()
            .skip(start)
            .take(count)
            .map(|(i, item)| {
                assert_eq!(item.kind(), K::BindingStatement);
                assert!(crate::effect::nominal::syntax::modules::function(&item));
                let (_, value) = d.binding(&mut Env::at(Some(i)), &item, None).unwrap();
                let f = value.row_definition().unwrap();
                assert!(
                    f.module_binding
                        && f.receiver.is_none()
                        && f.local_loop.is_none()
                        && f.clauses.is_empty()
                        && !f.recursive.get()
                );
                assert!(f.references.is_empty(), "external references at {i}");
                f.clone()
            })
            .collect::<Vec<_>>();
        assert_eq!(functions.len(), count);
        Local {
            driver: d,
            functions,
        }
    }

    pub fn worker(&self, offset: usize, count: usize) -> Output {
        let mut local = self.open(offset, count);
        let mut output = local.infer(0, count);
        output.offset = offset;
        output
    }
}

impl Local {
    pub fn infer(&mut self, offset: usize, count: usize) -> Output {
        let d = &mut self.driver;
        let mut schemes = Vec::with_capacity(count);
        let mut sites = Vec::with_capacity(count);
        let mut buffers = graph::Buffers::default();
        let mut schedule = Schedule::default();
        schedule.transferring = true;
        schedule.edges = Rc::new(vec![Candidates::new()]);
        for f in self.functions[offset..offset + count].iter().rev() {
            schedule.ids.clear();
            schedule.ids.insert(Rc::as_ptr(f), 0);
            let before = d.decisions.transfer_counts();
            let result = source::component(d, &[f.as_ref()], &mut schedule, &mut buffers);
            assert!(schedule.transferring, "nonportable graph");
            let scheme = Arc::new(result.expect("no scheme").unwrap().pop().unwrap());
            assert!(scheme.closed_header() && schedule.independent() && !d.missed_slot.get());
            let after = d.decisions.transfer_counts();
            let bytes = if before == after {
                Vec::new()
            } else {
                let (bytes, counts) = collect_sites(f, &d.decisions);
                assert_eq!(
                    after,
                    std::array::from_fn(|i| before[i] + counts[i]),
                    "unsupported decision sites"
                );
                bytes
            };
            sites.push(bytes);
            d.stored.note(&scheme);
            assert!(f.inferred.set(scheme.clone()).is_ok());
            schemes.push(scheme);
        }
        if let Some(lookup) = d.interfaces.take() {
            lookup.finish().unwrap();
        }
        Output {
            offset,
            schemes,
            sites,
        }
    }

    pub fn install(&mut self, output: Output) {
        let Output {
            offset,
            schemes,
            sites,
        } = output;
        assert_eq!(schemes.len(), sites.len());
        for ((f, s), record) in self.functions[offset..offset + schemes.len()]
            .iter()
            .rev()
            .zip(schemes)
            .zip(sites)
        {
            assert!(s.closed_header());
            if !record.is_empty() {
                let table: Vec<Decision> = postcard::from_bytes(&record).unwrap();
                let mut nodes = library::library_sites(f).enumerate();
                let d = &mut self.driver.decisions;
                for item in table {
                    let (_, node) = nodes.find(|(i, _)| *i == item.index).unwrap();
                    if let Some(base) = item.numeric {
                        assert!(d.representations.insert(node.clone(), base).is_none());
                    }
                    if let Some(plan) = item.column {
                        assert!(d.column_plans.insert(node, plan).is_none());
                    }
                }
            }
            self.driver.stored.note(&s);
            assert!(f.inferred.set(s).is_ok());
        }
    }

    // Reference schedule, and a timed baseline without any result packaging.
    pub fn ordinary(&mut self, start: usize, len: usize) {
        self.driver
            .infer_linked_rows(&self.functions[start..start + len], None)
            .unwrap();
        if let Some(lookup) = self.driver.interfaces.take() {
            lookup.finish().unwrap();
        }
    }

    // Compare every serialized scheme (including dispatch) outside the timer.
    pub fn image(&self) -> (Vec<Vec<u8>>, [usize; 4], Vec<Vec<u8>>) {
        let schemes = self
            .functions
            .iter()
            .map(|f| {
                let s = f.inferred.get().unwrap();
                graph::representations::image::encode(&[], || postcard::to_stdvec(s.as_ref()).ok())
                    .expect("scheme needs external context")
            })
            .collect();
        let mut totals = [0; 4];
        let sites = self
            .functions
            .iter()
            .map(|f| {
                let (record, counts) = checked_sites(f, &self.driver.decisions);
                for (a, b) in totals.iter_mut().zip(counts) {
                    *a += b;
                }
                record
            })
            .collect();
        let baseline = lib()
            .script_driver(|_| false)
            .unwrap()
            .decisions
            .transfer_counts();
        assert_eq!(
            self.driver.decisions.transfer_counts(),
            std::array::from_fn(|i| baseline[i] + totals[i])
        );
        (schemes, totals, sites)
    }
}

impl Output {
    pub fn site_bytes(&self) -> usize {
        self.sites.iter().map(Vec::len).sum()
    }
}
