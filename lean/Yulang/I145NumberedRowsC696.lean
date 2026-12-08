import Yulang.I145StableSlotNamingC696

namespace Yulang.I145.C696.Readback
open Core.PresenceGeneration (CompTerm RowTerm TyTerm)
open CommonEffectRequestGeneration (Computation)

def rowFrom : List Nat → RowTerm Nat
  | [] => .empty
  | j::js => joinWithoutEmpty (.var j) (rowFrom js)

theorem eval_rowFrom (xs : List Nat) (a : Nat → Computation) (o : Common.Occurrence) :
    (rowFrom xs).eval Common.model a o ↔ ∃ j ∈ xs, (a j).2 o := by
  induction xs with
  | nil => simp [rowFrom,RowTerm.eval,Common.model,Common.rowEmpty]
  | cons j js ih =>
    simp only [rowFrom,joinWithoutEmpty_eval,Common.rowJoin,RowTerm.eval,ih]
    constructor
    · rintro (one | ⟨k,mem,yes⟩)
      · exact ⟨j,List.mem_cons_self,one⟩
      · exact ⟨k,List.mem_cons_of_mem _ mem,yes⟩
    · rintro ⟨k,mem,yes⟩
      rcases List.mem_cons.mp mem with rfl | rest
      · exact Or.inl yes
      · exact Or.inr ⟨k,rest,yes⟩

theorem eval_rowSlots (r : RowTerm Nat) (a : Nat → Computation) (o : Common.Occurrence) :
    r.eval Common.model a o ↔ ∃ j ∈ rowSlots r, (a j).2 o := by
  induction r with
  | empty => simp [rowSlots,RowTerm.eval,Common.model,Common.rowEmpty]
  | var j => simp [rowSlots,RowTerm.eval]
  | join x y hx hy =>
    change (x.eval Common.model a o ∨ y.eval Common.model a o) ↔ _
    rw [hx,hy]
    constructor
    · rintro (⟨j,m,h⟩ | ⟨j,m,h⟩)
      · exact ⟨j,List.mem_append_left _ m,h⟩
      · exact ⟨j,List.mem_append_right _ m,h⟩
    · rintro ⟨j,m,h⟩
      rcases List.mem_append.mp m with l | r
      · exact Or.inl ⟨j,l,h⟩
      · exact Or.inr ⟨j,r,h⟩

def sortedAtoms (r : RowTerm Nat) : List Nat := (rowSlots r).eraseDups.mergeSort (fun x y => x ≤ y)

def normalizeNumberedRow (r : RowTerm Nat) : RowTerm Nat := rowFrom (sortedAtoms r)

theorem normal_row_eval (r : RowTerm Nat) (a : Nat → Computation) :
    (normalizeNumberedRow r).eval Common.model a = r.eval Common.model a := by
  funext o
  apply propext
  rw [normalizeNumberedRow,eval_rowFrom,eval_rowSlots]
  apply exists_congr
  intro j
  exact and_congr (List.mem_mergeSort.trans List.mem_eraseDups) Iff.rfl

def normalizeNumberedType : TyTerm Nat → TyTerm Nat
  | .union a b => .union (normalizeNumberedType a) (normalizeNumberedType b)
  | .inter a b => .inter (normalizeNumberedType a) (normalizeNumberedType b)
  | .pair a b => .pair (normalizeNumberedType a) (normalizeNumberedType b)
  | .required j a => .required j (normalizeNumberedType a)
  | .recordDefault j a b => .recordDefault j (normalizeNumberedType a) (normalizeNumberedType b)
  | .record j a b => .record j (normalizeNumberedType a) (normalizeNumberedType b)
  | .variant j a => .variant j (normalizeNumberedType a)
  | .arrow a ar b br => .arrow (normalizeNumberedType a) (normalizeNumberedRow ar)
      (normalizeNumberedType b) (normalizeNumberedRow br)
  | t => t

theorem normal_type_eval (t : TyTerm Nat) (a : Nat → Computation) :
    (normalizeNumberedType t).eval Common.model a = t.eval Common.model a := by
  induction t <;> simp_all only [normalizeNumberedType,TyTerm.eval,normal_row_eval]

def normalizeNumbered (c : CompTerm Nat) : CompTerm Nat :=
  ⟨normalizeNumberedType c.ty,normalizeNumberedRow c.row⟩

theorem normalizeNumbered_eval (c : CompTerm Nat) (a : Nat → Computation) :
    (normalizeNumbered c).eval Common.model a = c.eval Common.model a :=
  Prod.ext (normal_type_eval c.ty a) (normal_row_eval c.row a)

def orderedCode [BEq α] (c : CompTerm α) : CompTerm Nat :=
  normalizeNumbered (numbered (cleanCode c))

theorem orderedCode_eval [BEq α] [LawfulBEq α] (c : CompTerm α) (a : α → Computation) :
    (orderedCode c).eval Common.model (recover (cleanCode c) a) = c.eval Common.model a := by
  rw [orderedCode,normalizeNumbered_eval,numbered_eval,cleanCode_eval]

end Yulang.I145.C696.Readback
