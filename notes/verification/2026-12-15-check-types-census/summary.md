# check --types census

| corpus | files | ok | ok with … | errors by family |
|---|---|---|---|---|
| main__examples | 34 | 16 | 1 | Unsupported(..) 8, Unknown(..) 4, Syntax 4, ModuleLoad 1 |
| main__tests_yulang_regressions_diagnostics | 54 | 6 | 1 | Unsupported(..) 19, Unknown(..) 11, Syntax 9, InconsistentTypes 5, Arity 3 |
| main__tests_yulang_regressions_effect | 13 | 2 | 3 | Unsupported(..) 3, InconsistentTypes 3, Unknown(..) 2 |
| main__tests_yulang_regressions_runtime | 128 | 17 | 0 | Unsupported(..) 70, Unknown(..) 25, InconsistentTypes 9, Syntax 4, Unhandled(..) 2, NonExhaustiveCase 1 |
| main__tests_yulang_yulang-adversarial-corpus | 8 | 1 | 0 | Unsupported(..) 4, Unhandled(..) 1, BeforeInitialization(..) 1, InconsistentTypes 1 |
| playground | 11 | 8 | 0 | InconsistentTypes 2, Arity 1 |
| spec | 169 | 44 | 1 | Unknown(..) 50, Unsupported(..) 36, Syntax 32, BeforeInitialization(..) 2, InconsistentTypes 2, ModuleLoad 1, Unhandled(..) 1 |
| stripped__examples | 34 | 16 | 1 | Unsupported(..) 7, Unknown(..) 5, Syntax 4, ModuleLoad 1 |
| stripped__tests_yulang_regressions_effect | 13 | 2 | 3 | Unsupported(..) 3, InconsistentTypes 3, Unknown(..) 2 |
| stripped__tests_yulang_regressions_runtime | 128 | 24 | 0 | Unknown(..) 47, Unsupported(..) 40, InconsistentTypes 10, Syntax 4, Unhandled(..) 2, NonExhaustiveCase 1 |
| stripped__tests_yulang_yulang-adversarial-corpus | 8 | 1 | 0 | Unsupported(..) 4, Unhandled(..) 1, BeforeInitialization(..) 1, InconsistentTypes 1 |

## Causes with examples

### main__examples

- 16 × `ok` — `01_struct_with.yu`; `02_refs.yu`; `03_for_last.yu`
- 4 × `Unsupported(TypeExpression)` — `effect-hygiene_02_local_sub_handler.yu` at `"[_] 'a"`; `state_handler_escape_repro.yu` at `'[log] unit'`; `yumark_typed_structure_poc.yu` at `"render_yumark 'format repr -> ['e] repr"`
- 4 × `Syntax` — `yumark_lowering_plain_text_poc.yu` at `"'"`; `yumark_static_vocab_poc.yu` at `'()'`; `yumark_typed_static_vocab_poc.yu` at `' { children: text_children "emphasis" }'`
- 3 × `Unknown("std")` — `clock_effect_direct_repro.yu` at `'std::time::clock'`; `clock_effect_field_repro.yu` at `'std::time::clock'`; `yumark_effectful_injection_capstone.yu` at `'std::time::clock'`
- 3 × `Unsupported(DocCommentDeclaration)` — `config-file-text_config_read.yu` at `'-- Read a tiny .conf file, skip comments'`; `config-file-text_file_edit.yu` at `'-- Edit a todo file through the durable '`; `config-file-text_log_stats.yu` at `'-- Summarize GET access-log lines for /a'`
- 1 × `ok_ellipsis` — `10_effect_handler.yu`
- 1 × `Unsupported(TypeDeclaration)` — `effect-hygiene_03_data_position_private_tail.yu` at `"type box 'e 'a with:\n    struct self:\n  "`
- 1 × `Unknown("math")` — `realm-band-cache_main.yu` at `'math'`
- 1 × `ModuleLoad` — `realm-band-cache_math.yu` at `'mod consts;'`

### main__tests_yulang_regressions_diagnostics

- 9 × `Syntax` — `case_missing_arm_body.yu`; `case_missing_arm_pattern.yu`; `catch_missing_arm_body.yu`
- 6 × `ok` — `derive_unknown_via_field.yu`; `derive_unresolved_role.yu`; `derive_unsatisfied_field.yu`
- 5 × `InconsistentTypes` — `missing_implicit_cast_ordinary.yu` at `'f(42)'`; `missing_implicit_cast_parameter_use_site.yu` at `'f(42)'`; `subtype_tuple_cross_shape.yu` at `'2'`
- 5 × `Unknown("hidden")` — `my_private_module_sibling.yu` at `'owner'`; `my_private_module_unrelated.yu` at `'owner'`; `my_private_use_sibling.yu` at `'use owner::hidden'`
- 4 × `Unsupported(TypeDeclaration)` — `derive_invalid_target.yu` at `'type point = int derives Eq'`; `my_private_type_declaration.yu` at `'my type hidden = int'`; `my_private_type_unrelated.yu` at `'my type hidden = int'`
- 3 × `Arity` — `subtype_tuple_arity.yu` at `'(1, 2, 3)'`; `subtype_tuple_generic.yu` at `'(id (1, 2, 3))'`; `subtype_tuple_nested.yu` at `'((1, 2, 3), 4)'`
- 2 × `Unknown("a")` — `subtype_record_field.yu` at `'a'`; `unsupported_record_type_annotation.yu` at `'a'`
- 1 × `Unsupported(CaseExpression)` — `case_missing_scrutinee.yu` at `'case:\n  _ -> 1'`
- 1 × `Unsupported(CatchExpression)` — `catch_missing_scrutinee.yu` at `'catch:\n    value -> 1'`
- 1 × `Unsupported(ImplDeclaration)` — `derive_explicit_ambiguity.yu` at `'impl point: Eq:\n    our x.eq y = true'`
- 1 × `ok_ellipsis` — `derive_generic_field.yu`
- 1 × `Unsupported(StructField)` — `derive_invalid_via_target.yu` at `'int'`
- 1 × `Unsupported(IndexTail)` — `missing_index_argument.yu` at `'[]'`
- 1 × `Unsupported(BindingStatement)` — `missing_local_binding_body.yu` at `'my x'`
- 1 × `Unsupported(BindingHeader)` — `my_private_act_operation_catch.yu` at `'my ping: () -> unit'`
- 1 × `Unsupported(ActDeclaration)` — `my_private_act_operation_unrelated.yu` at `'pub act effect:\n    my ping: () -> unit'`
- 1 × `Unknown("owner")` — `my_private_constructor_pattern.yu` at `'owner'`
- 1 × `Unsupported(EnumDeclaration)` — `my_private_enum_declaration.yu` at `'my enum hidden = value int'`
- 1 × `Unsupported(ErrorDeclaration)` — `my_private_error_declaration.yu` at `'my error hidden:\n    failed int'`
- 1 × `Unknown("private")` — `my_private_module_mid_prefix.yu` at `'owner'`
- 1 × `Unsupported(RoleDeclaration)` — `my_private_role_declaration.yu` at `'my role hidden;'`
- 1 × `Unsupported(StructDeclaration)` — `my_private_struct_declaration.yu` at `'my struct hidden { value: int }'`
- 1 × `Unknown("value")` — `my_private_use_declaration.yu` at `'::value'`
- 1 × `Unsupported(UseDeclaration)` — `my_use_reexport_closure.yu` at `'pub use hidden'`
- 1 × `Unsupported(RuleQuantifier)` — `rule_lazy_quantifier.yu` at `'*?'`
- 1 × `Unsupported(RuleExpression)` — `rule_rest_non_terminal.yu` at `'rule { .. "tail" }'`
- 1 × `Unknown("missing")` — `unresolved_value_name.yu` at `'missing'`

### main__tests_yulang_regressions_effect

- 3 × `ok_ellipsis` — `assert_eq_generic_public_signature.yu`; `nested_handler_contract_public_signatures.yu`; `parser_pattern_public_signature.yu`
- 3 × `InconsistentTypes` — `for_callback_residual_with_println.yu` at `'sub:\n    for i in 0:\n        h i\n    ret'`; `sub_return_callback_public_signature.yu` at `'sub:\n    for i in 0:\n        h i\n    ret'`; `sub_return_through_for_callback.yu` at `'sub:\n    for i in 0:\n        h i\n    ret'`
- 2 × `Unsupported(TypeDeclaration)` — `data_position_effect_function_public_signature.yu` at `"type box 'e 'a with:\n  struct self:\n    "`; `effectful_parameter_forwarding.yu` at `'type handled'`
- 2 × `ok` — `public_type_display_order_signatures.yu`; `record_spread_whole_public_signature.yu`
- 1 × `Unknown("assert")` — `assert_effect_public_signature.yu` at `'assert'`
- 1 × `Unknown("assert_eq")` — `assert_eq_effect_public_signature.yu` at `'assert_eq'`
- 1 × `Unsupported(ActDeclaration)` — `nested_data_position_effect_function_public_signature.yu` at `"act pulse 'a:\n    pub fire: 'a -> 'a"`

### main__tests_yulang_regressions_runtime

- 39 × `Unsupported(UseDeclaration)` — `do_binding_state_protocol.yu` at `'use std::control::var::*'`; `file_line_range_for_loop_native.yu` at `'use std::control::var::*'`; `file_line_view_ref_update_native.yu` at `'use std::control::var::*'`
- 17 × `ok` — `attached_impl_pick.yu`; `block_ref_loop_console_20000.yu`; `config_missing_lookup.yu`
- 17 × `Unsupported(PathTail)` — `clock_now_native.yu` at `'::clock'`; `clock_now_unsupported_host.yu` at `'::clock'`; `console_unsupported_host.yu` at `'::console'`
- 9 × `InconsistentTypes` — `nondet_each_method_list.yu` at `'([1, 2].each).list'`; `not_callable_error.yu` at `'2'`; `server_unscoped_listen_accept_echo_mock_server.yu` at `'net::listen 8080'`
- 5 × `Unsupported(TypeExpression)` — `ambiguous_method_error.yu` at `"R 'a"`; `error_auto_up_row_var_unchanged.yu` at `"'e"`; `subtype_fallthrough_con_to_fun.yu` at `' unit'`
- 5 × `Unsupported(Pattern)` — `clock_mock_now_handler.yu` at `'std::time::clock::now()'`; `console_mock_out_handler.yu` at `'std::io::console::out::write text'`; `file_meta_kind.yu` at `'std::io::file::file::meta path'`
- 5 × `Unknown("file")` — `file_native_meta_file.yu` at `'file'`; `file_native_protocol_load_store_meta.yu` at `'file'`; `file_text_with_native_rollback_on_error.yu` at `'file'`
- 4 × `Unknown("missing_file")` — `file_native_helper_typed_failures.yu` at `'missing_file'`; `file_native_meta_missing.yu` at `'missing_file'`; `file_native_protocol_typed_failures.yu` at `'missing_file'`
- 4 × `Syntax` — `file_text_mock_ambient_typed_not_found.yu` at `'std::text::str::to_bytes "/mock"'`; `file_text_with_nested_cross_file.yu` at `'b'`; `file_text_with_nested_state_var.yu` at `'b'`
- 2 × `Unsupported(DerivesClause)` — `derive_debug_structural.yu` at `' derives Debug'`; `derive_eq_structural.yu` at `' derives Eq'`
- 2 × `Unknown("path")` — `file_native_invalid_path_typed_failure.yu` at `'::path'`; `path_display.yu` at `'::path'`
- 2 × `Unknown("a")` — `missing_record_field_error.yu` at `'a'`; `not_record_error.yu` at `'.a'`
- 1 × `Unknown("assert_eq")` — `assert_eq_not_forced_in_normal_run.yu` at `'assert_eq'`
- 1 × `Unknown("assert")` — `assert_not_forced_in_normal_run.yu` at `'assert'`
- 1 × `Unknown("load")` — `config_load_native.yu` at `'::load'`
- 1 × `Unknown("sections")` — `config_parse_basic.yu` at `'.sections'`
- 1 × `Unhandled(Mark { parent: 5, op: 1, weight: [] })` — `error_display.yu` at `'display_err'`
- 1 × `Unknown("directory")` — `file_native_meta_directory.yu` at `'directory'`
- 1 × `Unknown("file_a")` — `file_text_with_native_nested_cross_file.yu` at `'file_a'`
- 1 × `Unknown("first")` — `list_first_last.yu` at `'.first'`
- 1 × `Unknown("branch")` — `marked_force_nondet_materialized_tail_reentry.yu` at `'branch'`
- 1 × `Unsupported(StructDeclaration)` — `my_private_method_selection_deferred.yu` at `'pub struct point { x: int } with:\n    my'`
- 1 × `Unknown("parse")` — `parser_pattern_case.yu` at `'parse char str_error (int, int) (str, in'`
- 1 × `NonExhaustiveCase` — `pattern_mismatch_error.yu` at `':\n  2 -> 3'`
- 1 × `Unknown("eq")` — `record_literal_method_receiver_error.yu` at `'.eq'`
- 1 × `Unknown("map")` — `result_api.yu` at `'.map'`
- 1 × `Unknown("find")` — `str_api_v1.yu` at `'::find'`
- 1 × `Unhandled(Mark { parent: 4, op: 0, weight: [] })` — `unhandled_nondet_effect_error.yu` at `'[1, 2]'`
- 1 × `Unsupported(FieldTail)` — `unresolved_method_error.yu` at `'.show'`

### main__tests_yulang_yulang-adversarial-corpus

- 2 × `Unsupported(TypeDeclaration)` — `01_recursive_data_position_replay.yu` at `"type box 'e 'a with:\n    struct self:\n  "`; `08_two_private_data_tails.yu` at `"type box 'e 'a with:\n    struct self:\n  "`
- 1 × `Unhandled(Mark { parent: 5, op: 0, weight: [] })` — `02_repeated_callback_hygiene.yu` at `'tick'`
- 1 × `Unsupported(TypeExpression)` — `03_parameterized_effect_capture.yu` at `'int'`
- 1 × `BeforeInitialization("b")` — `04_computed_scc_cycle.yu` at `'b'`
- 1 × `Unsupported(IdentifierPattern)` — `05_value_restriction_closure_ref.yu` at `'$f'`
- 1 × `ok` — `06_multishot_ref_after_fork.yu`
- 1 × `InconsistentTypes` — `07_polymorphic_recursion_termination.yu` at `'(flag, [x])'`

### playground

- 8 × `ok` — `polymorphic-escaping-closure.yu`; `repeated-choice.yu`; `yulang2-button.yu`
- 2 × `InconsistentTypes` — `yulang2-parameter-provenance.yu` at `'choose 42'`; `yulang2-type-mismatch.yu` at `'true'`
- 1 × `Arity` — `yulang2-tuple-arity.yu` at `'(1, 2, 3)'`

### spec

- 44 × `ok` — `02-declarations__L138.yu`; `02-declarations__L150.yu`; `02-declarations__L164.yu`
- 32 × `Syntax` — `01-lexical__L109.yu` at `'pub prefix(not) 8.0.0 ='`; `02-declarations__L205.yu` at `'...'`; `03-expressions__L180.yu` at `'...'`
- 9 × `Unsupported(OperatorChain)` — `03-expressions__L118.yu` at `'hello'`; `03-expressions__L160.yu` at `'\\x -> x + 1'`; `03-expressions__L170.yu` at `'\\(a, b) -> a + b'`
- 6 × `Unknown("f")` — `01-lexical__L67.yu` at `'f'`; `01-lexical__L88.yu` at `'f'`; `01-lexical__L97.yu` at `'f'`
- 6 × `Unsupported(TypeExpression)` — `05-effects__L142.yu` at `"[_] 'a"`; `05-effects__L297.yu` at `'path'`; `06-roles__L408.yu` at `'user_id -> int'`
- 4 × `Unknown("c")` — `03-expressions__L204.yu` at `'c'`; `03b-patterns__L42.yu` at `' c'`; `06-roles__L371.yu` at `'c'`
- 4 × `Unknown("x")` — `03-expressions__L85.yu` at `'x'`; `03b-patterns__L118.yu` at `' x'`; `03b-patterns__L87.yu` at `'x'`
- 3 × `Unknown("cond")` — `01-lexical__L55.yu` at `'cond'`; `03-expressions__L234.yu` at `'cond'`; `04-types__L28.yu` at `'cond'`
- 3 × `Unsupported(UseTree)` — `02-declarations__L177.yu` at `'std::data::list::map'`; `02-declarations__L197.yu` at `'std::data::list::map'`; `02-declarations__L252.yu` at `'realm/helper::answer'`
- 3 × `Unknown("n")` — `03-expressions__L218.yu` at `'n'`; `03-expressions__L247.yu` at `' n'`; `03-expressions__L259.yu` at `' n'`
- 3 × `Unknown("ask")` — `05-effects__L114.yu` at `'ask'`; `07-display__L183.yu` at `'ask'`; `07-display__L83.yu` at `'ask'`
- 2 × `Unsupported(DocCommentDeclaration)` — `01-lexical__L18.yu` at `'-- 行 doc（doc token）'`; `01-lexical__L33.yu` at `'-- ① 直前の行: 次の宣言の doc'`
- 2 × `InconsistentTypes` — `02-declarations__L66.yu` at `'[0]'`; `06-roles__L360.yu` at `'1'`
- 2 × `Unsupported(StructField)` — `04-types__L125.yu` at `'int'`; `04-types__L143.yu` at `'int'`
- 2 × `Unsupported(EnumVariant)` — `04-types__L184.yu` at `'\n    moved { x: int, y: int }'`; `06-roles__L505.yu` at `'\n    path from path_err'`
- 2 × `Unsupported(BindingHeader)` — `05-effects__L271.yu` at `'my helper ='`; `05-effects__L284.yu` at `'my helper () ='`
- 2 × `Unknown("io_err")` — `08-errors-std__L49.yu` at `'io_err'`; `08-errors-std__L8.yu` at `'io_err'`
- 1 × `Unsupported(OperatorHeader)` — `01-lexical__L132.yu` at `'nullfix (if) ='`
- 1 × `Unsupported(PatternFieldTail)` — `02-declarations__L100.yu` at `'.tap'`
- 1 × `Unknown("with")` — `02-declarations__L120.yu` at `'with'`
- 1 × `ModuleLoad` — `02-declarations__L145.yu` at `'mod helper;'`
- 1 × `ok_ellipsis` — `02-declarations__L232.yu`
- 1 × `BeforeInitialization("d")` — `02-declarations__L39.yu` at `'d'`
- 1 × `Unknown("map")` — `02-declarations__L54.yu` at `'map'`
- 1 × `Unknown("compute")` — `02-declarations__L78.yu` at `'compute'`
- 1 × `Unknown("pi")` — `03-expressions__L194.yu` at `'pi'`
- 1 × `Unsupported(CaseExpression)` — `03-expressions__L269.yu` at `'case:\n    ok res -> res\n    err e  -> fa'`
- 1 × `Unsupported(Pattern)` — `03-expressions__L290.yu` at `'effect_pat'`
- 1 × `Unknown("parse")` — `03-expressions__L303.yu` at `' parse'`
- 1 × `Unknown("xs")` — `03-expressions__L311.yu` at `'xs'`
- 1 × `Unsupported(StringLiteral)` — `03-expressions__L48.yu` at `'"""\n    line1\n      line2\n    """'`
- 1 × `Unknown("name")` — `03-expressions__L64.yu` at `'name'`
- 1 × `Unknown("some_point")` — `03b-patterns__L135.yu` at `'some_point'`
- 1 × `Unknown("some_opt")` — `03b-patterns__L143.yu` at `'some_opt'`
- 1 × `Unsupported(PatternTypeAnnotation)` — `03b-patterns__L175.yu` at `': str'`
- 1 × `Unknown("point")` — `03b-patterns__L22.yu` at `' point'`
- 1 × `Unknown("config")` — `03b-patterns__L65.yu` at `' config'`
- 1 × `Unknown("$a")` — `03c-control__L165.yu` at `'&a'`
- 1 × `Unknown("effectful")` — `03c-control__L189.yu` at `'effectful'`
- 1 × `Unsupported(TypeDeclaration)` — `04-types__L222.yu` at `"type list 'a"`
- 1 × `BeforeInitialization("b")` — `04-types__L285.yu` at `'b'`
- 1 × `Unsupported(TypeAnnotationTail)` — `04-types__L53.yu` at `'as list int'`
- 1 × `Unhandled(Mark { parent: 5, op: 0, weight: [] })` — `05-effects__L10.yu` at `'flip'`
- 1 × `Unknown("console")` — `05-effects__L129.yu` at `'console'`
- 1 × `Unknown("log")` — `05-effects__L201.yu` at `'log'`
- 1 × `Unsupported(ParenthesizedTypeGroup)` — `05-effects__L22.yu` at `"('b -> 'b)"`
- 1 × `Unsupported(ActDeclaration)` — `05-effects__L258.yu` at `'act local = original with:\n    our label'`
- 1 × `Unknown("flip")` — `05-effects__L94.yu` at `'flip'`
- 1 × `Unknown("get")` — `06-roles__L321.yu` at `'.get'`
- 1 × `Unknown("id_value")` — `06-roles__L416.yu` at `'id_value'`
- 1 × `Unknown("Add")` — `06-roles__L69.yu` at `'Add int'`
- 1 × `Unknown("Index")` — `06-roles__L86.yu` at `'Index int'`
- 1 × `Unknown("io")` — `07-display__L212.yu` at `'io'`
- 1 × `Unknown("read_text")` — `08-errors-std__L38.yu` at `'read_text'`
- 1 × `Unknown("req")` — `09-parser-dsl__L19.yu` at `' req'`
- 1 × `Unknown("source")` — `09-parser-dsl__L48.yu` at `' source'`
- 1 × `Unknown("read_prefix")` — `09-parser-dsl__L71.yu` at `' read_prefix'`

### stripped__examples

- 16 × `ok` — `01_struct_with.yu`; `02_refs.yu`; `03_for_last.yu`
- 4 × `Unsupported(TypeExpression)` — `effect-hygiene_02_local_sub_handler.yu` at `"[_] 'a"`; `state_handler_escape_repro.yu` at `'[log] unit'`; `yumark_typed_structure_poc.yu` at `"render_yumark 'format repr -> ['e] repr"`
- 4 × `Syntax` — `yumark_lowering_plain_text_poc.yu` at `"'"`; `yumark_static_vocab_poc.yu` at `'()'`; `yumark_typed_static_vocab_poc.yu` at `' { children: text_children "emphasis" }'`
- 3 × `Unknown("std")` — `clock_effect_direct_repro.yu` at `'std::time::clock'`; `clock_effect_field_repro.yu` at `'std::time::clock'`; `yumark_effectful_injection_capstone.yu` at `'std::time::clock'`
- 2 × `Unsupported(PathTail)` — `config-file-text_config_read.yu` at `'::file'`; `config-file-text_log_stats.yu` at `'::file'`
- 1 × `ok_ellipsis` — `10_effect_handler.yu`
- 1 × `Unknown("path")` — `config-file-text_file_edit.yu` at `'::path'`
- 1 × `Unsupported(TypeDeclaration)` — `effect-hygiene_03_data_position_private_tail.yu` at `"type box 'e 'a with:\n    struct self:\n  "`
- 1 × `Unknown("describe")` — `realm-band-cache_main.yu` at `'describe'`
- 1 × `ModuleLoad` — `realm-band-cache_math.yu` at `'mod consts;'`

### stripped__tests_yulang_regressions_effect

- 3 × `ok_ellipsis` — `assert_eq_generic_public_signature.yu`; `nested_handler_contract_public_signatures.yu`; `parser_pattern_public_signature.yu`
- 3 × `InconsistentTypes` — `for_callback_residual_with_println.yu` at `'sub:\n    for i in 0:\n        h i\n    ret'`; `sub_return_callback_public_signature.yu` at `'sub:\n    for i in 0:\n        h i\n    ret'`; `sub_return_through_for_callback.yu` at `'sub:\n    for i in 0:\n        h i\n    ret'`
- 2 × `Unsupported(TypeDeclaration)` — `data_position_effect_function_public_signature.yu` at `"type box 'e 'a with:\n  struct self:\n    "`; `effectful_parameter_forwarding.yu` at `'type handled'`
- 2 × `ok` — `public_type_display_order_signatures.yu`; `record_spread_whole_public_signature.yu`
- 1 × `Unknown("assert")` — `assert_effect_public_signature.yu` at `'assert'`
- 1 × `Unknown("assert_eq")` — `assert_eq_effect_public_signature.yu` at `'assert_eq'`
- 1 × `Unsupported(ActDeclaration)` — `nested_data_position_effect_function_public_signature.yu` at `"act pulse 'a:\n    pub fire: 'a -> 'a"`

### stripped__tests_yulang_regressions_runtime

- 24 × `ok` — `attached_impl_pick.yu`; `block_ref_loop_console_20000.yu`; `config_missing_lookup.yu`
- 17 × `Unsupported(PathTail)` — `clock_now_native.yu` at `'::clock'`; `clock_now_unsupported_host.yu` at `'::clock'`; `console_unsupported_host.yu` at `'::console'`
- 16 × `Unknown("file")` — `file_line_range_for_loop_native.yu` at `'file'`; `file_line_view_ref_update_native.yu` at `'file'`; `file_native_meta_file.yu` at `'file'`
- 13 × `Unsupported(Pattern)` — `clock_mock_now_handler.yu` at `'std::time::clock::now()'`; `console_mock_out_handler.yu` at `'std::io::console::out::write text'`; `file_meta_kind.yu` at `'std::io::file::file::meta path'`
- 10 × `InconsistentTypes` — `do_binding_state_protocol.yu` at `'&x'`; `nondet_each_method_list.yu` at `'([1, 2].each).list'`; `not_callable_error.yu` at `'2'`
- 6 × `Unknown("ref")` — `file_mock_public_ref_view_commit.yu` at `'ref'`; `file_mock_text_with_function_commit.yu` at `'ref'`; `file_mock_text_with_nondet_branch_buffers.yu` at `'ref'`
- 5 × `Unsupported(TypeExpression)` — `ambiguous_method_error.yu` at `"R 'a"`; `error_auto_up_row_var_unchanged.yu` at `"'e"`; `subtype_fallthrough_con_to_fun.yu` at `' unit'`
- 4 × `Unknown("missing_file")` — `file_native_helper_typed_failures.yu` at `'missing_file'`; `file_native_meta_missing.yu` at `'missing_file'`; `file_native_protocol_typed_failures.yu` at `'missing_file'`
- 4 × `Syntax` — `file_text_mock_ambient_typed_not_found.yu` at `'std::text::str::to_bytes "/mock"'`; `file_text_with_nested_cross_file.yu` at `'b'`; `file_text_with_nested_state_var.yu` at `'b'`
- 3 × `Unknown("path")` — `file_native_invalid_path_typed_failure.yu` at `'::path'`; `file_ref_lines_each_update_chain_unsupported_host.yu` at `'::path'`; `path_display.yu` at `'::path'`
- 2 × `Unsupported(DerivesClause)` — `derive_debug_structural.yu` at `' derives Debug'`; `derive_eq_structural.yu` at `' derives Eq'`
- 2 × `Unknown("file_a")` — `file_text_with_native_nested_cross_file.yu` at `'file_a'`; `file_text_with_native_nested_state_var.yu` at `'file_a'`
- 2 × `Unknown("a")` — `missing_record_field_error.yu` at `'a'`; `not_record_error.yu` at `'.a'`
- 1 × `Unknown("assert_eq")` — `assert_eq_not_forced_in_normal_run.yu` at `'assert_eq'`
- 1 × `Unknown("assert")` — `assert_not_forced_in_normal_run.yu` at `'assert'`
- 1 × `Unknown("load")` — `config_load_native.yu` at `'::load'`
- 1 × `Unknown("sections")` — `config_parse_basic.yu` at `'.sections'`
- 1 × `Unhandled(Mark { parent: 5, op: 1, weight: [] })` — `error_display.yu` at `'display_err'`
- 1 × `Unknown("directory")` — `file_native_meta_directory.yu` at `'directory'`
- 1 × `Unknown("first")` — `list_first_last.yu` at `'.first'`
- 1 × `Unknown("branch")` — `marked_force_nondet_materialized_tail_reentry.yu` at `'branch'`
- 1 × `Unknown("i")` — `marked_force_range_fold_ref_tail_65536.yu` at `' i'`
- 1 × `Unsupported(StructDeclaration)` — `my_private_method_selection_deferred.yu` at `'pub struct point { x: int } with:\n    my'`
- 1 × `Unknown("read_prefix")` — `parser_long_word_rest.yu` at `' read_prefix'`
- 1 × `Unknown("parse")` — `parser_pattern_case.yu` at `'parse char str_error (int, int) (str, in'`
- 1 × `NonExhaustiveCase` — `pattern_mismatch_error.yu` at `':\n  2 -> 3'`
- 1 × `Unknown("eq")` — `record_literal_method_receiver_error.yu` at `'.eq'`
- 1 × `Unknown("map")` — `result_api.yu` at `'.map'`
- 1 × `Unsupported(UseDeclaration)` — `result_propagation.yu` at `'pub use std::data::result::result::*'`
- 1 × `Unknown("find")` — `str_api_v1.yu` at `'::find'`
- 1 × `Unknown("word_prefix_at")` — `str_small_scanner_dispatch.yu` at `'::word_prefix_at'`
- 1 × `Unhandled(Mark { parent: 4, op: 0, weight: [] })` — `unhandled_nondet_effect_error.yu` at `'[1, 2]'`
- 1 × `Unsupported(FieldTail)` — `unresolved_method_error.yu` at `'.show'`

### stripped__tests_yulang_yulang-adversarial-corpus

- 2 × `Unsupported(TypeDeclaration)` — `01_recursive_data_position_replay.yu` at `"type box 'e 'a with:\n    struct self:\n  "`; `08_two_private_data_tails.yu` at `"type box 'e 'a with:\n    struct self:\n  "`
- 1 × `Unhandled(Mark { parent: 5, op: 0, weight: [] })` — `02_repeated_callback_hygiene.yu` at `'tick'`
- 1 × `Unsupported(TypeExpression)` — `03_parameterized_effect_capture.yu` at `'int'`
- 1 × `BeforeInitialization("b")` — `04_computed_scc_cycle.yu` at `'b'`
- 1 × `Unsupported(IdentifierPattern)` — `05_value_restriction_closure_ref.yu` at `'$f'`
- 1 × `ok` — `06_multishot_ref_after_fork.yu`
- 1 × `InconsistentTypes` — `07_polymorphic_recursion_termination.yu` at `'(flag, [x])'`

