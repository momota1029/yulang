import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Goal622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

/-- The executable's original binder check is equivalent to uniqueness
over the file's written positions, including the later binder. -/
theorem no_conflicting_binder_matches_original623 (f : File) (i : Nat) (name : String) :
    noConflictingBinder f i name = true ↔ OnlyBinding f i name := by
  unfold noConflictingBinder OnlyBinding
  rw [List.all_eq_true]
  constructor
  · intro h j
    have htest := h j.val (List.mem_range.mpr j.isLt)
    cases e : f[j.val]? with
    | none => trivial
    | some r =>
      cases r <;> try trivial
      case call c =>
        intro he
        rw [e] at htest
        simpa [he] using htest
  · intro h j hj
    have orig := h ⟨j,List.mem_range.mp hj⟩
    simp only at orig
    cases e : f[j]? with
    | none => trivial
    | some r =>
      cases r <;> try trivial
      case call c =>
        by_cases eq : c.binding = name
        · rw [e] at orig
          simp [eq,orig eq]
        · simp [eq]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
