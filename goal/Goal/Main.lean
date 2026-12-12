import Goal.Spec
import Goal.Impl

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal

set_option warn.sorry false in
/-- The executable inference function is sound, complete, and principal. -/
theorem main : Sound Impl.infer ∧ Complete Impl.infer ∧ Principal Impl.infer := by
  exact ⟨Impl.implemented_returns_are_sound, Impl.complete_infer, Impl.principal_infer⟩

end Yulang.Goal
