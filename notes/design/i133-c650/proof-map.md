# C650 proof map

- `role_row_exact`, `impl_row_exact` and `read_loaded_methods_exact`
  connect lexical readings to the original static rows in order. Role
  signature/default and impl member/helper recognition are separate.
  `loaded_token_origin650` puts every token in one of those original
  packed static blocks, with a path identified before repacking.
- `faults_sound_complete` proves exact membership in the missing/extra
  packet. `no_faults_iff_methods` proves an alternative independent
  formulation of the no-fault side. `static_read_forward` uses the
  written lexical bindings and original name windows to construct a
  packet; reverse recovers those same conditions from any returned packet.
- `check650_diagnostic_iff` and `check650_resolved_iff` specify which
  branch can be accepted, including exactly the old resolved packet when
  the new static scan is empty. `check650_reverse` ties any accepted
  output to the same static source. `scoped_loaded_method_static_holds650`
  is the full proof of the independently fixed `ScopedLoadedMethodStaticI133650`.
- `replace_unloaded_static_equal650` shows payload noninterference
  with fixed path roster, based on entry and direct child paths. The
  visible blocks form a subset of the static blocks and all window
  predicates transport under the same payload change. The theorem
  `replace_unloaded_full_pilot_equal650` transports the whole result:
  upper, collision or role trace, diagnostic, and physical wire.
- Five declaration-level fault receipts and the original audit byte
  windows are checked directly by the kernel. The typed application
  at the archived full bundle has one replayed scan condition.
  The IO check confirms the external bundle's bytes are identical to
  the literal and satisfy the condition, and verifies the old acceptance
  and new rejection. It distinguishes the unchanged old theorem from
  the stronger, false implication that old acceptance ensures static
  correctness. There is no monolithic kernel reduction of the full
  original-file loader. Exact commands and results are in the handoff.
