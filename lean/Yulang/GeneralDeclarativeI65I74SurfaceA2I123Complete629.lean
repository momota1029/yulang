import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Bytes629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Lex629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Reverse629

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

theorem scoped_projection_recursive_release_reverse (bytes : ByteArray) (q : Nat)
    (c : Report) (w : Wire) (accept : checkOriginal bytes q c w = true) :
    ∃ f x, Canonical bytes q f ∧ Authored f c x ∧ ExactWire f x w := by
  unfold checkOriginal at accept
  have run := of_decide_eq_true accept
  obtain ⟨f,orig,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨atq,x,proof,physical⟩ := actual_replay_recovers_source run
  refine ⟨f,x,?_,proof,physical⟩
  rw [atq]
  exact decoded_source_is_canonical orig

theorem scoped_canonical_projection_recursive_release_holds629 :
    ScopedCanonicalProjectionRecursiveReleaseI123 := by
  intro bytes q
  exact ⟨scoped_projection_recursive_release_forward bytes q,
    scoped_projection_recursive_release_reverse bytes q⟩

theorem accepted_projection_recursive_wire_unique (bytes : ByteArray) (q : Nat)
    {a b : Report} {u v : Wire}
    (left : checkOriginal bytes q a u = true) (right : checkOriginal bytes q b v = true) :
    a = b ∧ u = v := by
  unfold checkOriginal at left right
  exact Prod.mk.inj (Option.some.inj ((of_decide_eq_true left).symm.trans (of_decide_eq_true right)))

theorem both_composed_fixtures_inhabit_the_fixed_theorem (k : Bool) :
    ∃ w, ExactWire (Fixtures.file k) (Fixtures.evidence k) w ∧
      checkOriginal (Fixtures.fixtureText k).toUTF8 15 (Fixtures.claim k) w = true :=
  Fixtures.fixed_proposition_applied_to_the_actual_bytes scoped_canonical_projection_recursive_release_holds629 k

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
