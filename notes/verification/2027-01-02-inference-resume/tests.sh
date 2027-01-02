timeout 560 cargo test --locked -p yu-core --features syntax --lib -j4 -- \
    'graph::default_shapes::' 'graph::envelope::' 'graph::joins::' 'graph::width::' --test-threads=2
timeout 560 cargo test --locked -p yu-core --features syntax -j4 --test script_rows --test script_casts -- \
    'products::' 'parametric::' 'fields::' 'companions::' 'defaults::' 'spread' 'tuple' \
    'list_equality::' 'fold::' 'rows::' --test-threads=2
