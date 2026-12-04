import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Forward629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Ingress629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Fixtures629

set_option maxRecDepth 15000
set_option maxHeartbeats 14000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

theorem scoped_projection_recursive_release_forward (bytes : ByteArray) (q : Nat)
    (f : Source) (lex : Canonical bytes q f) (c : Report) (x : SourceEvidence)
    (written : Authored f c x) :
    ∃ w, ExactWire f x w ∧ checkOriginal bytes q c w = true := by
  obtain ⟨w,h,run⟩ := composed_authored_replay written
  refine ⟨w,h,?_⟩
  unfold checkOriginal
  rw [canonical_bytes_decode lex,lex.2.1]
  simp [run]

namespace Fixtures

theorem actual_label_default_and_keep_explicit_accepted (k : Bool) :
    ∃ w, ExactWire (file k) (evidence k) w ∧
        checkOriginal (fixtureText k).toUTF8 15 (claim k) w = true :=
  scoped_projection_recursive_release_forward _ _ _ (two_real_files_have_canonical_bytes k)
    _ _ (both_original_fixtures_have_all_authored_premises k)

end Fixtures
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
