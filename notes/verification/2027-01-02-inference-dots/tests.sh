timeout 500 cargo test --locked -p yu-core --features syntax --lib -j4 -- \
    'graph::width::' 'graph::envelope::' 'source::handler::supplied::tests::' --test-threads=2
timeout 450 cargo test --locked -p yu-core --features syntax -j4 --test script_rows --test script_casts -- \
    'products::' 'parametric::' 'fields::' 'companions::' 'defaults::' 'spread' 'tuple' --test-threads=2
