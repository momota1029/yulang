//! Capture the entire immutable input, including unreachable ports.
//! Lean obtains reachability and possible substitutions independently.
use super::super::routes::observations::scc::lower;
use super::*;

pub(super) fn read(
    g: &Graph,
    input: Id,
    open: &HashSet<Id>,
    read: &Result<(outputs::Reading, Option<Id>), Selection>,
    accumulated: outputs::Reading,
) {
    attached::output_replay::observe(|log| {
        let edges = g.ports.iter().map(|p| &p.before).collect::<Vec<_>>();
        let snapshot = |freeze: Option<Id>, hide: Option<Id>, drop: Option<Id>| {
            let ports = g
                .ports
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let cap = g
                        .assumed
                        .premises
                        .get(&i)
                        .filter(|_| freeze != Some(i))
                        .map_or_else(|| "none".into(), |b| format!("some .{}", b.name()));
                    let rigid = g.rigid.iter().any(|&(id, _)| id == i);
                    let annotated = p.annotated && hide != Some(i);
                    format!(
                        "⟨{},{cap},{},{annotated},{rigid}⟩",
                        lower(p.lower),
                        (open.contains(&i) && drop != Some(i)) || p.dividing
                    )
                })
                .collect::<Vec<_>>()
                .join(",");
            format!("⟨#{edges:?},{input},#[{ports}]⟩")
        };
        let original = snapshot(None, None, None);
        let blocked = !matches!(read, Ok((_, None)));
        let result = read.as_ref().map_or(accumulated, |(bounds, _)| *bounds);
        let hi = lower(result.greatest);
        let exact = result
            .exact()
            .map_or_else(|| "none".into(), |b| format!("some {}", lower(b)));
        let answer = format!("⟨{blocked},{hi},{exact}⟩");
        attached::output_replay::grounded::read(input, &original, &answer);
        log.insert(format!("check {original} {answer} = true"));
        if let Some(root) = g.initializer {
            // Lean reconstructs exposed fields and all signed paths
            // from the raw tables. The Rust traversal is a certificate.
            let mut order = Vec::new();
            let mut negative = None;
            g.interface([root], |i, pos| {
                order.push(2 * i + usize::from(!pos));
                if !pos && !g.ports[i].dividing {
                    negative = Some(i);
                }
            });
            if let Some(port) = negative {
                let raw = super::super::routes::observations::ports::full(g);
                let check = format!(
                    "Yulang.UnifiedInference.InitializerInputs.check {raw} {root} {order:?}"
                );
                log.cover("binding argument", g.is_arrow(root));
                log.cover("stored callback argument", g.products.contains_key(&root));
                log.insert(format!("{check} {original} {answer} = true"));
                let lost = snapshot(None, None, Some(port));
                log.insert(format!("{check} {lost} {answer} = false"));
            }
        }

        // Mutate one side only. In particular, treating caps as fixed
        // producers must change a varying read even with identical bits.
        if blocked {
            log.cover("pending", read.is_err() && g.rigid.is_empty());
            log.cover("rigid", read.is_ok());
            log.insert(format!("check {original} ⟨false,{hi},{exact}⟩ = false"));
        } else if result.exact().is_none() {
            log.cover("varying", true);
            log.cover("paired", g.assumed.premises.len() > 1);
            log.insert(format!("check {original} ⟨false,{hi},some {hi}⟩ = false"));
            // In these programs each varying source independently
            // stabilizes the key if its cap is mistaken for a literal.
            for &id in g.assumed.premises.keys() {
                let fixed = snapshot(Some(id), None, None);
                log.insert(format!("check {fixed} {answer} = false"));
            }
        } else {
            log.cover("resolved", result.greatest != Bound::NEVER);
            if open.contains(&input) && g.ports[input].annotated {
                log.cover("annotated", true);
                let hidden = snapshot(None, Some(input), None);
                log.insert(format!("check {hidden} {answer} = false"));
            }
        }
    });
}
