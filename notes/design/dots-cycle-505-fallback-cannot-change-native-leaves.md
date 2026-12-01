# C505: separate native capture feasibility from the old mixed recheck

The executable binder table has exactly the distinct read binder names,
not arbitrary overrides. Every selected key gives the same capture under
any supplied ordinary fallback, and every unselected key holds its caller
value. For every feasible native bundle, one chosen table realizes all
original native reads under all ordinary fallbacks. The old mixed checker
still verifies the resulting full capture and the exact fixed wires.
After task extraction and the native table have succeeded, the producer's
success is exactly that old check, not another atomic selection criterion.

The genuine mixed example keeps the native projection feasible while a
wrong ordinary fallback fails the old complete replay; the original
fallback succeeds. Native feasibility alone proves neither entire mixed
feasibility under a supplied fallback nor mixed nonexistence on failed
attempts. This is a local verification distinction, not a finalization
or new error rule.
