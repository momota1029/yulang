import Fresh.ScriptOpenRecord

/-! §4.3. An open argument assigns one port per field name.
    Two finite layouts suffice to generate the constraints for all
    possible presence patterns, without enumerating their subsets. -/
namespace Fresh.Effect.ScriptRows.OpenRecord
open Products
variable {κ : Type} [DecidableEq κ]

def Pick.requiredKey : Pick → Bool
  | .required => true
  | _ => false

/-- The least layout contains just the required names. The other
    layout supplies every queried name, including all optional ones. -/
def sample (e : Form κ) (need : Products.Layout κ) (port : κ → Nat)
    (full : Bool) : Products.Layout κ :=
  (need.filter fun a => full || (e.pick a.1).requiredKey).map fun a => (a.1, port a.1)

variable (e : Form κ) (need : Products.Layout κ) (port : κ → Nat)

def Compatible (b : Products.Layout κ) : Prop :=
  Products.accepts (e.layout b) need = true ∧
    ∀ k i, field k b = some i → i = port k

theorem sample_lookup (full : Bool) (k : κ) (j : Nat) (mem : (k,j) ∈ need) :
    field k (sample e need port full) =
      if full || (e.pick k).requiredKey then some (port k) else none := by
  induction need with
  | nil => simp at mem
  | cons a xs ih =>
    obtain ⟨l,i⟩ := a
    by_cases eq : l = k
    · subst l
      cases h : (full || (e.pick k).requiredKey) with
      | true => simp [sample,h,field]
      | false =>
        suffices ∀ ys, field k (sample e ys port full) = none by simp [this]
        intro ys
        induction ys with
        | nil => rfl
        | cons a ys step =>
          obtain ⟨l,i⟩ := a
          unfold sample at *
          by_cases same : l = k <;>
            simp [List.filter_cons,same,h,step] <;>
            split <;> simp_all [field]
    · have m : (k,j) ∈ xs := (List.mem_cons.mp mem).resolve_left
        (fun eq' => eq (congrArg Prod.fst eq'.symm))
      have step := ih m
      unfold sample at *
      simp only [List.filter_cons]
      split <;> simp [field,eq,step]

theorem sample_ports (full : Bool) (k : κ) (i : Nat)
    (h : field k (sample e need port full) = some i) : i = port k := by
  unfold sample at h
  induction need with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨l,j⟩ := a
    simp only [List.filter_cons] at h
    split at h
    · by_cases eq : l = k
      · simpa [field,eq] using h.symm
      · apply ih
        simpa [field,eq] using h
    · exact ih h

theorem samples (ok : ∃ b, Compatible e need port b) (full : Bool) :
    Compatible e need port (sample e need port full) := by
  obtain ⟨b,valid,_⟩ := ok
  refine ⟨(Products.width _ _).mpr ?_,sample_ports e need port full⟩
  intro k j mem
  obtain ⟨i,h⟩ := (Products.width _ _).mp valid k j mem
  rw [← Form.lookup] at h
  rw [← Form.lookup,sample_lookup e need port full k j mem]
  cases a : e.pick k <;> cases full <;> simp_all [Pick.requiredKey,Pick.select]

theorem minimum (b : Products.Layout κ) (ok : Compatible e need port b)
    (k : κ) (j : Nat) (mem : (k,j) ∈ need)
    (yes : (e.pick k).requiredKey = true) : field k b = some (port k) := by
  obtain ⟨i,h⟩ := (Products.width _ _).mp ok.1 k j mem
  rw [← Form.lookup] at h
  have eq : e.pick k = .required := by cases he : e.pick k <;> simp_all [Pick.requiredKey]
  rw [eq] at h
  exact h.trans (congrArg some (ok.2 k i h))

/-- A closed instance and an open definition use the same projection.
    For the latter, both samples share the same payload ports. -/
inductive Input (κ : Type) where
  | known (base : Products.Layout κ)
  | unknown (port : κ → Nat)

def Allowed (e : Form κ) (need : Products.Layout κ) (src : Input κ) (b : Products.Layout κ) :=
  match src with
  | .known a => Products.accepts (e.layout b) need = true ∧ b = a
  | .unknown f => Compatible e need f b

def bounds (e : Form κ) (need : Products.Layout κ) : Input κ → List (Products.Layout κ)
  | .known a => [a]
  | .unknown f => [sample e need f false,sample e need f true]

namespace Samples
variable (src : Input κ)

def check := (bounds e need src).all (prepare e need).width
def edges := (bounds e need src).flatMap (prepare e need).links

theorem feasible : check e need src = true ↔ ∃ b, Allowed e need src b := by
  cases src with
  | known a => simp [check,bounds,width,Allowed]
  | unknown f =>
    simp only [check,bounds,List.all_cons,List.all_nil,width,Bool.and_eq_true,and_true,
      Allowed]
    exact ⟨fun h => ⟨_,h.1,sample_ports e need f false⟩,
      fun h => ⟨(samples e need f h false).1,(samples e need f h true).1⟩⟩

theorem routes (ok : check e need src = true) (i j : Nat) :
    (i,j) ∈ edges e need src ↔ ∃ b, Allowed e need src b ∧
      ∃ k, (k,j) ∈ need ∧ field k (e.layout b) = some i := by
  have existsBase := (feasible e need src).mp ok
  simp only [edges,List.mem_flatMap,links,Products.linked]
  cases src with
  | known a =>
    simp [Allowed] at existsBase
    simp [bounds,Allowed]
    exact ⟨fun h => ⟨a,⟨existsBase,rfl⟩,h⟩,by rintro ⟨b,⟨_,rfl⟩,h⟩; exact h⟩
  | unknown f =>
    constructor
    · rintro ⟨b,mem,used⟩
      refine ⟨b,?_,used⟩
      rcases List.mem_cons.mp mem with rfl | h
      · exact samples e need f existsBase false
      · rw [List.mem_singleton] at h
        subst b
        exact samples e need f existsBase true
    · rintro ⟨b,h,k,mem,hit⟩
      rw [← Form.lookup] at hit
      cases found : field k b with
      | some v =>
        refine ⟨sample e need f true,by simp [bounds],k,mem,?_⟩
        rw [← Form.lookup,sample_lookup e need f true k j mem,← h.2 k v found]
        rw [found] at hit
        exact hit
      | none =>
        have no : (e.pick k).requiredKey = false := by
          cases bad : (e.pick k).requiredKey with
          | false => rfl
          | true =>
            have yes := minimum e need f b h k j mem bad
            simp [found] at yes
        refine ⟨sample e need f false,by simp [bounds],k,mem,?_⟩
        rw [← Form.lookup,sample_lookup e need f false k j mem,no]
        rw [found] at hit
        exact hit

end Samples
end Fresh.Effect.ScriptRows.OpenRecord
