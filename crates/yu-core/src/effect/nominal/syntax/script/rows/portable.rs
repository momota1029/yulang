//! Closed first-order interfaces for a verified local library revision.
//! Retain the original quantifiers even when their printed types coincide.
use super::*;
use crate::effect::nominal::syntax::SourceFile;
use graph::representations::portable::{Dispatch, Targets};
use serde::{Deserialize, Serialize};

mod operations;
mod signature;
use signature::Signature;

#[derive(Serialize, Deserialize)]
pub(super) struct Function {
    signature: Signature,
    annotations: Vec<(Id, Union, std::ops::Range<usize>)>,
    dispatch: Dispatch,
    operations: operations::Operations,
}

impl Function {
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
        let signature = Signature::capture(&s.ty)?;
        let mut annotations = Vec::with_capacity(s.demands.len());
        for (i, site) in &s.demands {
            let (bound, range) = site.annotation(source)?;
            annotations.push((*i, scalar(bound)?, range));
        }
        let operations = operations::Operations::capture(s)?;
        let dispatch = Dispatch::capture(s.dispatch.as_ref()?, targets)?;
        let saved = Self {
            signature,
            annotations,
            dispatch,
            operations,
        };
        saved.closed(source, targets).then_some(saved)
    }

    // The image comes from an authenticated local save. Still bound the
    // depth of the rebuilt arrow and require local witnesses for all IDs.
    fn closed(&self, source: Option<&SourceFile>, targets: &Targets<'_>) -> bool {
        self.operations.closed(self, source, targets)
            && self
                .annotations
                .iter()
                .all(|&(i, bound, _)| self.signature.annotated(i, bound))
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
        let ty = self.signature.restore()?;
        let mut demands = Vec::with_capacity(self.annotations.len());
        for (i, mask, range) in self.annotations {
            demands.push((
                i,
                graph::DemandSite::from_annotation(source, bound(mask)?, range)?,
            ));
        }
        let dispatch = self.dispatch.restore(targets)?;
        let mut scheme = Scheme::scalar_function(ty, Some(dispatch), demands.into_boxed_slice());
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

    // Store::public omits a primitive order until its domain is known.
    // Exercise the internal header consumed by the importer.
    pub(super) fn original(body: &str) -> Arc<Scheme> {
        let lib = Prelude::standard().unwrap();
        let mut d = lib.driver().unwrap();
        lib.open_roles(&mut d, |_| false).unwrap();
        let source = lib.surface(format!("pub f {body}").into()).unwrap();
        let item = source.root.first_child().unwrap();
        let (_, value) = d.binding(&mut Env::at(Some(0)), &item, None).unwrap();
        let f = value.row_definition().unwrap();
        d.infer_linked_rows(std::slice::from_ref(f), None).unwrap();
        f.inferred.get().unwrap().clone()
    }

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
            let save = |s| postcard::to_stdvec(&Function::capture(s, None).unwrap()).unwrap();
            let bytes = save(original);
            if body.starts_with("(x:int)") {
                assert!(!original.demands.is_empty());
            }
            let saved: Function = postcard::from_bytes(&bytes).unwrap();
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
        assert!(Function::capture(original, None).is_none());
        let saved = Function::capture(original, Some(&revision)).unwrap();
        let restored = saved.restore(Some(&revision)).unwrap();
        let (_, range) = restored.demands[0].1.annotation(Some(&revision)).unwrap();
        assert_eq!(&text[range], "int");
    }

    #[test]
    fn structural_signatures_preserve_all_ports_layouts_and_intervals() {
        let lib = Prelude::standard().unwrap();
        for body in [
            "x=(x,x)",
            "x=[x]",
            "x=[]",
            "x=[1,x]",
            "x=[(x,2)]",
            "x={z:x,y:1}",
            "x=(x+1,x)",
            "x=([x],x)",
            "(x:list int)=x",
            "(x:array int)=x",
            "(x:list int)=[x]",
            "(x:list int)=x[0]",
            "(x:list int)=1",
            "(x:(int,str))=x",
            "(x:(int,str))=x.0",
            "(x:{n:int})=x.n",
            "(x:list (list int))=x",
            "(x:list {n:int})=1",
            "(x:list int)=(x,x)",
            "x y=[x,y]",
            "x y=[x+1,y+2]",
            "x=[x+1]",
            "(x:int)=[x]",
            "x=[[]]",
        ] {
            let image = lib.compile_script(format!("pub f {body}").into()).unwrap();
            let original = &image.schemes()[0].1;
            assert_round_trip(body, original);
        }
    }

    #[test]
    fn declared_product_elements_require_closed_annotation_ids() {
        // Projection preserves each fixed scalar but erases its port.
        // A diagnostic referring to that port has no local witness.
        let lib = Prelude::standard().unwrap();
        let body = "(x:list (int,int))=x";
        assert_round_trip(body, &original(body));
        let image = lib.compile_script(format!("pub f {body}").into()).unwrap();
        let annotated = &image.schemes()[0].1;
        assert!(!annotated.demands.is_empty());
        assert!(Function::capture(annotated, None).is_none());
    }

    fn assert_round_trip(body: &str, original: &Scheme) {
        let save = |s| {
            let wire = Function::capture(s, None)
                .unwrap_or_else(|| panic!("{body} {:?} {:?}", original.ty, original.demands));
            postcard::to_stdvec(&wire).unwrap()
        };
        let bytes = save(original);
        let wire: Function = postcard::from_bytes(&bytes).unwrap();
        let restored = wire.restore(None).unwrap();
        assert_eq!(
            format!("{:?}", original.ty),
            format!("{:?}", restored.ty),
            "{body}"
        );
        assert_eq!(save(&restored), bytes, "{body}");
    }

    #[test]
    fn unsupported_obligations_are_a_miss() {
        let lib = Prelude::standard().unwrap();
        for body in [
            "k x=k x",
            "x=say x",
            "x y=x/y",
            "x y=[x/y]",
            "x=x.name",
            "(x:{n:int})=x",
        ] {
            let image = lib.compile_script(format!("pub f {body}").into()).unwrap();
            assert!(
                Function::capture(&image.schemes()[0].1, None).is_none(),
                "{body}"
            );
        }
    }
}
