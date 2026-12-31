use super::*;

fn roundtrip<T: Serialize + serde::de::DeserializeOwned>(t: &T) -> Option<T> {
    let bytes = encode(&[], || postcard::to_stdvec(t).ok())?;
    decode(&[], &bytes, |payload| postcard::from_bytes(payload).ok())
}

const SITE: Site = Site(32, 4, K::FieldTail);

fn binding() -> Bindings {
    Bindings {
        cache: Arc::new(Cache {
            columns: Default::default(),
            after: Successors {
                offsets: vec![0, 1, 1],
                edges: vec![1],
            },
            snapshot: None,
            base: Table(vec![Flags(0), Flags(5)]),
            has_wide: true,
            requests: None,
            sites: [(SITE, 1)].into_iter().collect(),
            calls: FxHashMap::default(),
        }),
        body: 17,
        inputs: Box::new([("x".to_owned(), 0)]),
        shared: None,
    }
}

fn link(b: &Bindings) -> Links {
    Links {
        root: 1,
        callee: Arc::downgrade(&b.cache),
        names: Box::new([(0, 1)]),
    }
}

fn arguments(b: &Bindings) -> Arguments {
    Arguments {
        callee: Arc::downgrade(&b.cache),
        values: Rc::from([(0, Flags(13))]),
        prior: None,
    }
}

#[test]
fn callers_before_owners_keep_exact_dispatch_identity() {
    let target = binding();
    let mut caller = binding();
    Arc::get_mut(&mut caller.cache)
        .unwrap()
        .calls
        .insert(SITE, link(&target));
    let input = (
        caller,
        link(&target),
        arguments(&target),
        target.clone(),
        target,
    );
    let (caller, forward, sent, left, right) = roundtrip(&input).unwrap();
    assert!(Arc::ptr_eq(&left.cache, &right.cache));
    assert!(!Arc::ptr_eq(&left.cache, &caller.cache));
    assert!(!Arc::ptr_eq(&left.cache, &input.3.cache));
    let call = &caller.cache.calls[&SITE];
    assert!(call.callee.ptr_eq(&Arc::downgrade(&left.cache)));
    assert!(forward.callee.ptr_eq(&call.callee));
    assert!(sent == arguments(&right));
    assert_eq!(caller.body, 17);
    assert_eq!(caller.inputs, input.0.inputs);
    assert_eq!(caller.cache.sites[&SITE], 1);
    assert_eq!(caller.cache.after[0], [1]);
    assert_eq!(caller.cache.base.flags(1), Flags(5));
    drop((left, right));
    assert!(!call.linked());
    assert!(!sent.linked());
}

#[test]
fn a_live_external_callee_prevents_publication_even_inside_a_cache() {
    let outside = binding();
    assert!(roundtrip(&arguments(&outside)).is_none());
    assert!(roundtrip(&link(&outside)).is_none());
    let mut caller = binding();
    Arc::get_mut(&mut caller.cache)
        .unwrap()
        .calls
        .insert(SITE, link(&outside));
    assert!(roundtrip(&caller).is_none());
    drop(outside);
    let restored = roundtrip(&caller).unwrap();
    assert!(!restored.cache.calls[&SITE].linked());
    let a = arguments(&binding());
    let b = arguments(&binding());
    let [first, second, third] = roundtrip(&[a.clone(), a, b]).unwrap();
    assert!(!first.linked() && !third.linked());
    assert!(first == second && first != third);
}

#[test]
fn calls_into_the_prelude_use_current_instances() {
    let build = || {
        let image = Prelude::standard()
            .unwrap()
            .compile_script("pub bump (x:int) = x+1".into())
            .unwrap();
        image.schemes()[0].1.clone()
    };
    let before = build();
    let after = build();
    let old = before.dispatch.as_ref().unwrap();
    let current = after.dispatch.as_ref().unwrap();
    assert!(!Arc::ptr_eq(&old.cache, &current.cache));
    let bytes = encode(&[&before], || postcard::to_stdvec(&arguments(old)).ok()).unwrap();
    assert!(decode(&[], &bytes, |_| Some(())).is_none());
    let sent: Arguments = decode(&[&after], &bytes, |payload| {
        postcard::from_bytes(payload).ok()
    })
    .unwrap();
    assert!(sent == arguments(current));
}

#[test]
fn role_requests_retain_their_routes_and_group_sources() {
    let source = "role F 'a:
    type v
    our a.f: v
impl F int {type v=bool; our x.f=true}
impl F float {type v=int; our x.f=99}
pub tag x=x.f";
    let image = Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .unwrap();
    let binding = image
        .schemes()
        .iter()
        .find(|(name, _)| name == "tag")
        .unwrap()
        .1
        .dispatch
        .as_ref()
        .unwrap();
    let restored = roundtrip(binding).unwrap();
    assert!(restored.cache.tracks_roles());
    let shared = restored.shared.as_ref().unwrap();
    let base = &restored.cache.base;
    let choices = shared.select(
        base,
        &Incoming::Dense(Table(base.0.clone())),
        Some(&HashMap::from([(0, Base::Float)])),
    );
    assert!(
        restored
            .cache
            .sites
            .keys()
            .any(|site| choices.get(site) == Some(Some(Base::Float)))
    );
}

#[test]
fn failed_and_nested_images_do_not_leak_their_tables() {
    let b = binding();
    assert!(postcard::to_stdvec(&b).is_err());
    assert!(
        encode(&[], || {
            let _ = postcard::to_stdvec(&b).ok()?;
            None
        })
        .is_none()
    );
    assert!(roundtrip(&arguments(&b)).is_none());
    let bytes = encode(&[], || {
        assert!(roundtrip(&b).is_none());
        postcard::to_stdvec(&b).ok()
    })
    .unwrap();
    assert!(
        decode(&[], &bytes[..bytes.len() - 1], |input| {
            postcard::from_bytes::<Bindings>(input).ok()
        })
        .is_none()
    );
    assert!(roundtrip(&b).is_some());
}
