import Yulang.GeneralDeclarativeI65I74G07ResidualMaskModel512

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open CommonNominalFullCarrier (Ty)
open GeneralDeclarativeExactDelete337 (recordShell subtract)
open GeneralDeclarativeExactDeleteFinite337 (remaining)

theorem exact_record_shell_is_idempotent_on_the_full_regular_carrier512 (t : Ty) :
    recordShell (recordShell t) = recordShell t := by
  induction t with
  | union a b ah bh => simp [recordShell,ah,bh]
  | inter a b ah bh => simp [recordShell,ah,bh]
  | mask hs a ih => simp [recordShell,ih]
  | _ => rfl

theorem subtract_commutes_with_the_original_record_shell_even_at_bottom512
    (keys : List Nat) (t : Ty) :
    subtract keys (recordShell t) = recordShell (subtract keys t) := by
  induction t with
  | bottom => by_cases h : 0 ∈ keys <;> simp [recordShell,subtract,h]
  | union a b ah bh => simp [recordShell,subtract,ah,bh]
  | inter a b ah bh => simp [recordShell,subtract,ah,bh]
  | mask hs a ih => simp [recordShell,subtract,ih]
  | record name payload tail ih =>
    by_cases h : name ∈ keys <;>
      simp [recordShell,subtract,h,exact_record_shell_is_idempotent_on_the_full_regular_carrier512]
  | recordDefault name tail payload ih =>
    by_cases h : name ∈ keys <;>
      simp [recordShell,subtract,h,exact_record_shell_is_idempotent_on_the_full_regular_carrier512]
  | _ => rfl

theorem the_hidden_label_filter_composes_before_or_after_semantic_subtraction512
    (hidden first last : List Nat) :
    remaining last (remaining first hidden) = remaining (first ++ last) hidden := by
  simp only [remaining,List.filter_filter]
  congr 1
  funext n
  by_cases f : n ∈ first <;> by_cases l : n ∈ last <;> simp [f,l]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
