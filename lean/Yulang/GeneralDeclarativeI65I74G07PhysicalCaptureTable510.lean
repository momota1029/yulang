import Yulang.GeneralDeclarativeI65I74G07SourceEventReader510

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)

structure BindingRow510 where
  request : I72.Request
  index : Nat
  ordinal : Nat
  values : List (Nat × Capture)

def captureFromBindingRow510 (r : BindingRow510) (n : Nat) : Capture :=
  (r.values.lookup n).getD ⟨0,0,0⟩

def bindingRowShape510 (d : Declaration) (r : BindingRow510) : Prop :=
  (r.values.map Prod.fst).Nodup ∧
  (∀ n ∈ d.inputNames, (r.values.lookup n).isSome = true) ∧
  (∀ n ∈ r.values.map Prod.fst, n ∈ d.inputNames)

instance (d : Declaration) (r : BindingRow510) : Decidable (bindingRowShape510 d r) := by
  unfold bindingRowShape510
  infer_instance

structure PinnedOriginalInputs510 (q : I72.Request) (i ord : Nat) (d : Declaration) where
  row : BindingRow510
  request : row.request = q
  visible : row.index = i
  ordinal : row.ordinal = ord
  exactDomain : bindingRowShape510 d row

def readOriginalBindingRow510 (q : I72.Request) (i ord : Nat) (d : Declaration) (row : BindingRow510) :
    Option (PinnedOriginalInputs510 q i ord d) :=
  letI := requestEq509
  if h : row.request = q ∧ row.index = i ∧ row.ordinal = ord ∧ bindingRowShape510 d row
    then some ⟨row,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

theorem checked_binding_row_exists_exactly_for_full_request_raw_and_visible_slots510
    (q : I72.Request) (i ord : Nat) (d : Declaration) (row : BindingRow510) :
    (readOriginalBindingRow510 q i ord d row).isSome = true ↔
      row.request = q ∧ row.index = i ∧ row.ordinal = ord ∧ bindingRowShape510 d row := by
  letI := requestEq509
  unfold readOriginalBindingRow510
  split <;> simp_all

theorem retained_binding_reads_all_three_names_from_its_original_pair510
    {q i ord d} (b : PinnedOriginalInputs510 q i ord d) (n : Nat) (inside : n ∈ d.inputNames) :
    ∃ c, b.row.values.lookup n = some c ∧ captureFromBindingRow510 b.row n = c := by
  obtain ⟨c,read⟩ := Option.isSome_iff_exists.mp (b.exactDomain.2.1 n inside)
  exact ⟨c,read,by simp [captureFromBindingRow510,read]⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
