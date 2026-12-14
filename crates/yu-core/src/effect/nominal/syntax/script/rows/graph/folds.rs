//! §6.3. Each loop needs one Fold dictionary. Use the same role
//! solver as an explicit method demand, including transitive sharing
//! through associated outputs. See Fresh.RoleDemand.order.
use super::*;
use crate::method::demand::{Bounds, Demand, Requirements};

pub(super) fn group(demands: Vec<Fold>, values: &mut HashMap<Id, Vec<Id>>) -> Option<Vec<Fold>> {
    // A single acyclic demand already has the desired representation.
    if let [fold] = demands.as_slice() {
        return (!fold.inputs.contains(&fold.item)).then_some(demands);
    }
    // Local signature with one role and one output. Even identifiers
    // are graph variables, odd ones are the private argument centers.
    const FOLD: u64 = 0;
    const ITEM: u64 = 0;
    let variable = |i: Id| 2 * (i as u64);
    let requests: Vec<_> = demands
        .iter()
        .enumerate()
        .map(|(index, d)| Demand {
            role: FOLD,
            inputs: vec![Bounds {
                lower: d.inputs.iter().copied().map(variable).collect(),
                ..Bounds::at(variable(index) + 1)
            }],
            outputs: vec![(ITEM, Bounds::at(variable(d.item)))],
        })
        .collect();
    let groups = Requirements::default().group(&requests);
    let mut owners = HashMap::new();
    for (i, group) in groups.iter().enumerate() {
        for &origin in &group.origins {
            owners.insert(demands[origin].item, i);
        }
    }
    let item = |i: usize| demands[groups[i].origins[0]].item;
    let alias = |id| owners.get(&id).map_or(id, |&i| item(i));
    for vars in values.values_mut() {
        for v in vars {
            *v = alias(*v);
        }
    }

    // Order the constraints by the items they need. A dependency
    // cycle cannot be generalized by assuming its own output.
    let mut ready = VecDeque::new();
    let mut pending = vec![0; groups.len()];
    let mut children = vec![Vec::new(); groups.len()];
    let mut arguments = Vec::with_capacity(groups.len());
    for (i, group) in groups.iter().enumerate() {
        let mut inputs: Vec<_> = group
            .origins
            .iter()
            .flat_map(|&j| demands[j].inputs.iter().copied().map(alias))
            .collect();
        inputs.sort_unstable();
        inputs.dedup();
        for v in &inputs {
            if let Some(&parent) = owners.get(v) {
                children[parent].push(i);
                pending[i] += 1;
            }
        }
        arguments.push(inputs);
        if pending[i] == 0 {
            ready.push_back(i);
        }
    }
    let mut result = Vec::with_capacity(groups.len());
    while let Some(i) = ready.pop_front() {
        // The receiver determines sharing. Only afterwards does the
        // associated item acquire all its uses' bounds (RoleDemand.associated).
        let upper = groups[i]
            .origins
            .iter()
            .filter_map(|&j| demands[j].upper)
            .reduce(Bound::meet);
        result.push(Fold {
            inputs: std::mem::take(&mut arguments[i]),
            item: item(i),
            upper,
        });
        for &j in &children[i] {
            pending[j] -= 1;
            if pending[j] == 0 {
                ready.push_back(j);
            }
        }
    }
    (result.len() == groups.len()).then_some(result)
}
