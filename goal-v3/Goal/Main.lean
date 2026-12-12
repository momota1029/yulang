import Goal.Spec
import Goal.Impl

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal

set_option warn.sorry false in
/-- Executable inference is sound, complete, and principal, and executable monomorphization
returns a faithful, use-precise output with a ground type for every closed inference success. -/
theorem main : Sound Impl.infer ∧ Complete Impl.infer ∧ Principal Impl.infer ∧
    Mono Impl.infer Impl.monomorphize := by sorry

end Yulang.Goal
