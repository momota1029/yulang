use yumark_app::App;

const SPHERE: &str = include_str!("../examples/variance.yu");

fn session(test: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(test)
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn every_precomputed_transition_agrees_with_a_live_click() {
    session(|| {
        let pages = App::new(SPHERE).unwrap().precompute().unwrap();
        assert_eq!(pages.len(), 4);
        let mut live = App::new(SPHERE).unwrap();
        assert_eq!(live.screen(), pages[0].screen);
        for (from, page) in pages.iter().enumerate() {
            assert_eq!(page.next.len(), 4);
            for (id, target) in &page.next {
                let jump = pages[0].next.iter().find(|(_, to)| **to == from).unwrap().0;
                live.click(live.revision(), jump).unwrap();
                assert_eq!(live.screen(), page.screen);
                live.click(live.revision(), id).unwrap();
                assert_eq!(live.screen(), pages[*target].screen);
            }
        }
    });
}

#[test]
fn equal_screens_can_have_distinct_future_clicks() {
    session(|| {
        let (preamble, _) = SPHERE.split_once("my unit =").unwrap();
        let source = preamble.replace("select k() next", "select k() (if n < 4: n + 1 else: 2)")
            + r#"
my label = if n < 4: "wait" else: "ready"

show_app [n.show]: \f -> f.render manuscript::get()

...

\button("next", "scale", dimension {n:2,})[Next]

\editor("status", label)
"#;
        let pages = App::new(&source).unwrap().precompute().unwrap();
        let first = &pages[0];
        let second = &pages[first.next["next"]];
        let third = &pages[second.next["next"]];
        assert_eq!(pages.len(), 3);
        assert_eq!(first.screen, second.screen);
        assert_ne!(second.screen, third.screen);
        assert_eq!(third.next["next"], 0);
    });
}

#[test]
fn no_partial_output_for_free_input_unbounded_state_or_a_rejected_button() {
    session(|| {
        let failure = |source| App::new(source).unwrap().precompute().err().unwrap();
        assert!(failure(include_str!("../examples/book.yu")).contains("free input"));
        let unbounded = SPHERE.replace("select k() next", "select k() (next + n)");
        assert!(failure(&unbounded).contains("64 pages"));
        let rejects = SPHERE.replace("{n:10,}", "{n:0,}");
        let message = failure(&rejects);
        assert!(
            message.contains("n10") && message.contains("n > 0"),
            "{message}"
        );
    });
}
