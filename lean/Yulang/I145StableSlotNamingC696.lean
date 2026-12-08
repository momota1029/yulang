import Yulang.I145ExistingCodeNormalC696

namespace Yulang.I145.C696.Readback
open Core.PresenceGeneration (CompTerm RowTerm TyTerm)
open CommonEffectRequestGeneration (Computation)

def rowSlots : RowTerm α → List α
  | .empty => []
  | .var x => [x]
  | .join l r => rowSlots l ++ rowSlots r

def typeSlots : TyTerm α → List α
  | .var x => [x]
  | .union a b | .inter a b | .pair a b | .record _ a b | .recordDefault _ a b =>
    typeSlots a ++ typeSlots b
  | .variant _ a | .required _ a => typeSlots a
  | .arrow a ar b br => typeSlots a ++ rowSlots ar ++ typeSlots b ++ rowSlots br
  | _ => []

def codeSlots (a : CompTerm α) : List α := typeSlots a.ty ++ rowSlots a.row

theorem row_eval_agrees (r : RowTerm α) (a b : α → Computation)
    (agrees : ∀ j ∈ rowSlots r, a j = b j) :
    r.eval Common.model a = r.eval Common.model b := by
  induction r with
  | empty => rfl
  | var j => exact congrArg Prod.snd (agrees j (List.mem_singleton_self _))
  | join l r lh rh =>
    simp only [RowTerm.eval]
    rw [lh (fun j h => agrees j (List.mem_append_left _ h)),
      rh (fun j h => agrees j (List.mem_append_right _ h))]

theorem type_eval_agrees (t : TyTerm α) (a b : α → Computation)
    (agrees : ∀ j ∈ typeSlots t, a j = b j) :
    t.eval Common.model a = t.eval Common.model b := by
  induction t with
  | var j => exact congrArg Prod.fst (agrees j (List.mem_singleton_self _))
  | union l r lh rh | inter l r lh rh | pair l r lh rh | record _ l r lh rh | recordDefault _ l r lh rh =>
    simp only [TyTerm.eval]
    rw [lh (fun j h => agrees j (List.mem_append_left _ h)),
        rh (fun j h => agrees j (List.mem_append_right _ h))]
  | variant j t h | required j t h =>
    simp only [TyTerm.eval]
    rw [h agrees]
  | arrow d dr z zr hd hz =>
    simp only [TyTerm.eval]
    have a1 := hd (fun j h => agrees j (by simp [typeSlots,h]))
    have a2 := row_eval_agrees dr a b (fun j h => agrees j (by simp [typeSlots,h]))
    have a3 := hz (fun j h => agrees j (by simp [typeSlots,h]))
    have a4 := row_eval_agrees zr a b (fun j h => agrees j (by simp [typeSlots,h]))
    rw [a1,a2,a3,a4]
  | _ => rfl

theorem code_eval_agrees (c : CompTerm α) (a b : α → Computation)
    (agrees : ∀ j ∈ codeSlots c, a j = b j) :
    c.eval Common.model a = c.eval Common.model b :=
  Prod.ext (type_eval_agrees c.ty a b (fun j h => agrees j (List.mem_append_left _ h)))
    (row_eval_agrees c.row a b (fun j h => agrees j (List.mem_append_right _ h)))

def traversalNames [BEq α] (c : CompTerm α) : List α := (codeSlots c).eraseDups

def number [BEq α] (c : CompTerm α) (x : α) : Nat :=
  (traversalNames c).idxOf x

def numbered [BEq α] (c : CompTerm α) : CompTerm Nat :=
  c.rename (number c)

def recover [BEq α] (c : CompTerm α) (a : α → Computation) (j : Nat) : Computation :=
  match (traversalNames c)[j]? with
  | some x => a x
  | none => (.bottom,Common.rowEmpty)

theorem recover_number [BEq α] [LawfulBEq α] (c : CompTerm α) (a : α → Computation)
    (x : α) (inCode : x ∈ codeSlots c) : recover c a (number c x) = a x := by
  have inOrder : x ∈ traversalNames c := List.mem_eraseDups.mpr inCode
  have le : number c x < (traversalNames c).length := List.idxOf_lt_length_iff.mpr inOrder
  unfold recover
  have eq : (traversalNames c)[number c x] = x := List.getElem_idxOf le
  rw [List.getElem?_eq_getElem le,eq]

theorem numbered_eval [BEq α] [LawfulBEq α] (c : CompTerm α) (a : α → Computation) :
    (numbered c).eval Common.model (recover c a) = c.eval Common.model a := by
  rw [numbered,CompTerm.eval_rename]
  exact code_eval_agrees c _ _ (fun x h => recover_number c a x h)

theorem same_slot_number [BEq α] [LawfulBEq α] (c : CompTerm α) (x y : α)
    (hx : x ∈ codeSlots c) (hy : y ∈ codeSlots c) (same : number c x = number c y) :
    x = y := by
  have lx : number c x < (traversalNames c).length :=
    List.idxOf_lt_length_iff.mpr (List.mem_eraseDups.mpr hx)
  have ly : number c y < (traversalNames c).length :=
    List.idxOf_lt_length_iff.mpr (List.mem_eraseDups.mpr hy)
  have rx : (traversalNames c)[number c x]? = some x :=
    (List.getElem?_eq_getElem lx).trans (congrArg some (List.getElem_idxOf lx))
  have ry : (traversalNames c)[number c y]? = some y :=
    (List.getElem?_eq_getElem ly).trans (congrArg some (List.getElem_idxOf ly))
  rw [same,ry] at rx
  exact (Option.some.inj rx).symm

end Yulang.I145.C696.Readback
