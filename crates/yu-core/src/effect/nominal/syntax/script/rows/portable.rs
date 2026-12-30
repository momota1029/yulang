//! Closed first-order interfaces for a verified local library revision.
//! Retain the original quantifiers even when their printed types coincide.
use super::*;
use crate::effect::nominal::syntax::SourceFile;
use graph::representations::portable::{Dispatch, Targets};
use serde::{Deserialize, Serialize};

mod operations;

#[derive(Serialize, Deserialize)]
pub(super) struct Scalar {
    inputs: Vec<(Id, Option<Union>)>,
    output: (Vec<Id>, Union),
    annotations: Vec<(Id, Union, std::ops::Range<usize>)>,
    dispatch: Option<Dispatch>,
    operations: operations::Operations,
}

impl Scalar {
    #[cfg(test)]
    fn capture(s: &Scheme, source: Option<&SourceFile>) -> Option<Self> {
        Self::capture_with(s, source, &Targets::default())
    }

    pub(super) fn capture_with(
        s: &Scheme,
        source: Option<&SourceFile>,
        targets: &Targets<'_>,
    ) -> Option<Self> {
        if s.result_requirements.is_some()
            || s.higher.is_some()
            || s.constructor_demands.is_some()
            || !s.error_lifts.is_empty()
            || s.live_variables
            || !s.pure_rows.is_empty()
            || !s.callback_sources.is_empty()
            || !s.fresh_callbacks.is_empty()
            || !s.scalar_bindings.is_empty()
            || s.stored.is_some()
            || s.captures.is_some()
            || !s.weak_names.is_empty()
            || s.value_record_presence.is_some()
            || !matches!(&s.elements, Requirements::All(v) if v.is_empty())
            || !s.displays.is_empty()
            || s.forwarding.is_some()
            || s.saved.is_some()
            || s.has_origins
            || s.template.is_some()
        {
            return None;
        }
        let mut ty = &s.ty;
        let mut inputs = Vec::new();
        while let Ty::Arrow(arg, row, next) = ty {
            let Ty::Input(i, upper) = **arg else {
                return None;
            };
            if !pure(row) {
                return None;
            }
            inputs.push((
                i,
                match upper {
                    Some(bound) => Some(scalar(bound)?),
                    None => None,
                },
            ));
            ty = next;
        }
        let Ty::Output(ids, lower) = ty else {
            return None;
        };
        let mut annotations = Vec::with_capacity(s.demands.len());
        for (i, site) in &s.demands {
            let (bound, range) = site.annotation(source)?;
            annotations.push((*i, scalar(bound)?, range));
        }
        let operations = operations::Operations::capture(s)?;
        let dispatch = match &s.dispatch {
            Some(b) => Some(Dispatch::capture(b, targets)?),
            None => None,
        };
        let saved = Self {
            inputs,
            output: (ids.clone(), scalar(*lower)?),
            annotations,
            dispatch,
            operations,
        };
        saved.closed(source, targets).then_some(saved)
    }

    // The image comes from an authenticated local save. Still bound the
    // depth of the rebuilt arrow and require local witnesses for all IDs.
    fn closed(&self, source: Option<&SourceFile>, targets: &Targets<'_>) -> bool {
        !self.inputs.is_empty()
            && self.inputs.len() <= 128
            && self.operations.closed(self, source, targets)
            && self
                .annotations
                .iter()
                .all(|(i, bound, _)| self.inputs.contains(&(*i, Some(*bound))))
    }

    #[cfg(test)]
    fn restore(self, source: Option<&SourceFile>) -> Option<Scheme> {
        self.restore_with(source, &Targets::default())
    }

    pub(super) fn restore_with(
        self,
        source: Option<&SourceFile>,
        targets: &Targets<'_>,
    ) -> Option<Scheme> {
        if !self.closed(source, targets) {
            return None;
        }
        let mut ty = Ty::Output(self.output.0, bound(self.output.1)?);
        for (i, upper) in self.inputs.into_iter().rev() {
            let arg = Ty::Input(
                i,
                match upper {
                    Some(mask) => Some(bound(mask)?),
                    None => None,
                },
            );
            ty = Ty::Arrow(
                Arc::new(arg),
                Arc::new(ArrowRows::pure_application()),
                Arc::new(ty),
            );
        }
        let mut demands = Vec::with_capacity(self.annotations.len());
        for (i, mask, range) in self.annotations {
            demands.push((
                i,
                graph::DemandSite::from_annotation(source, bound(mask)?, range)?,
            ));
        }
        let dispatch = match self.dispatch {
            Some(s) => Some(s.restore(targets)?),
            None => None,
        };
        let mut scheme = Scheme::scalar_function(ty, dispatch, demands.into_boxed_slice());
        self.operations.install(&mut scheme)?;
        Some(scheme)
    }
}

fn scalar(bound: Bound) -> Option<Union> {
    (!bound.range && !bound.unit).then_some(bound.scalars)
}

fn bound(scalars: Union) -> Option<Bound> {
    (scalars.join(Union::ALL) == Union::ALL).then_some(Bound {
        scalars,
        ..Bound::NEVER
    })
}

fn pure(row: &ArrowRows) -> bool {
    !row.block_document
        && row.output_record_presence.is_none()
        && row.last.is_none()
        && row.replay.is_none()
        && row.arguments.is_empty()
        && !row.named_input
        && row.result.is_empty()
        && row.families.is_empty()
        && row.packets.is_empty()
        && row.repeated.is_empty()
        && row.suffixes.is_empty()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip_retains_the_quantifiers_sites_and_annotation_witnesses() {
        let lib = Prelude::standard().unwrap();
        for body in [
            "(x:int)=x",
            "(x:int)=x+1",
            "x=x",
            "(x:float)=x/2.0",
            "(x:int) (y:int)=x+y",
            "x y=x",
            "x=x+1",
            "x y=x+y",
            "x=x+x",
            "x y=y-x",
            "x y=x*y",
        ] {
            let image = lib.compile_script(format!("pub f {body}").into()).unwrap();
            let original = &image.schemes()[0].1;
            let save = |s| postcard::to_stdvec(&Scalar::capture(s, None).unwrap()).unwrap();
            let bytes = save(original);
            if body.starts_with("(x:int)") {
                assert!(!original.demands.is_empty());
            }
            let saved: Scalar = postcard::from_bytes(&bytes).unwrap();
            let restored = saved.restore(None).unwrap();
            assert_eq!(original.to_string(), restored.to_string(), "{body}");
            assert_eq!(restored.demands.len(), original.demands.len());
            assert_eq!(
                format!("{:?}", original.arithmetic),
                format!("{:?}", restored.arithmetic),
                "{body}",
            );
            assert_eq!(
                format!("{:?}", original.orders),
                format!("{:?}", restored.orders),
                "{body}",
            );
            assert!(restored.dispatch.is_some());
            assert_eq!(save(&restored), bytes, "{body}");
        }
    }

    #[test]
    fn a_band_reexport_rebinds_the_original_diagnostic_span() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("helper.yu");
        let text = "pub bump (x:int) = x+1";
        std::fs::write(&file, text).unwrap();
        let revision = SourceFile(Arc::new((file.canonicalize().unwrap(), text.into())));
        let image = Prelude::standard()
            .unwrap()
            .compile_at(
                "pub use realm/helper::bump".into(),
                Some(&dir.path().join("entry.yu")),
                false,
            )
            .unwrap();
        let original = &image.schemes()[0].1;
        assert!(Scalar::capture(original, None).is_none());
        let saved = Scalar::capture(original, Some(&revision)).unwrap();
        let restored = saved.restore(Some(&revision)).unwrap();
        let (_, range) = restored.demands[0].1.annotation(Some(&revision)).unwrap();
        assert_eq!(&text[range], "int");
    }

    #[test]
    fn unsupported_obligations_are_a_miss() {
        let lib = Prelude::standard().unwrap();
        for body in ["x=(x,x)", "x=[x]", "k x=k x", "x=say x", "x y=x/y"] {
            let image = lib.compile_script(format!("pub f {body}").into()).unwrap();
            assert!(
                Scalar::capture(&image.schemes()[0].1, None).is_none(),
                "{body}"
            );
        }
    }
}
