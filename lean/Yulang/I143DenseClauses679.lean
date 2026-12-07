import Yulang.CommonEffectPackedClauses

/-! Dense renumbering of actual live computation slots in a normalized
clause. Only unused existential names are removed. Both projections of
every used computation (including a use only in a row) move together. -/
namespace Yulang.I143.C679.DenseClauses

open CommonEffectClauses (Atom Clause)
open CommonEffectRequestGeneration (Computation RowExpr)
open Core.PresenceGeneration (CompTerm TyTerm RowTerm)

variable {α : Type} {scopes : Nat}

def rowNames : RowTerm α → List α
  | .var x => [x]
  | .empty => []
  | .join a b => rowNames a ++ rowNames b

def tyNames : TyTerm α → List α
  | .var x => [x]
  | .base _ | .bottom | .top | .emptyRecord | .exactEmpty => []
  | .union a b | .inter a b | .pair a b | .record _ a b | .recordDefault _ a b =>
    tyNames a ++ tyNames b
  | .variant _ x | .required _ x => tyNames x
  | .arrow a ri b ro => tyNames a ++ rowNames ri ++ tyNames b ++ rowNames ro

def exprNames : RowExpr scopes α → List α
  | .var x => [x]
  | .empty | .head _ => []
  | .union a b => exprNames a ++ exprNames b
  | .protect _ _ r | .release _ _ r | .residual _ r => exprNames r

def names : Atom scopes α → List α
  | .tyLe a b => tyNames a ++ tyNames b
  | .rowLe a b => exprNames a ++ rowNames b

private theorem agLeft {a b : List α} {e f : α → Computation}
    (h : ∀ x ∈ a ++ b, e x = f x) : ∀ x ∈ a, e x = f x :=
  fun x found => h x (List.mem_append_left _ found)
private theorem agRight {a b : List α} {e f : α → Computation}
    (h : ∀ x ∈ a ++ b, e x = f x) : ∀ x ∈ b, e x = f x :=
  fun x found => h x (List.mem_append_right _ found)

theorem row_congr (r : RowTerm α) (e f : α → Computation)
    (h : ∀ x ∈ rowNames r, e x = f x) :
    r.eval Common.model e = r.eval Common.model f := by
  induction r with
  | var x => exact congrArg Prod.snd (h x (by simp [rowNames]))
  | empty => rfl
  | join a b ha hb =>
    simp only [rowNames] at h
    simp only [RowTerm.eval,ha (agLeft h),hb (agRight h)]

theorem ty_congr (t : TyTerm α) (e f : α → Computation)
    (h : ∀ x ∈ tyNames t, e x = f x) :
    t.eval Common.model e = t.eval Common.model f := by
  induction t with
  | var x => exact congrArg Prod.fst (h x (by simp [tyNames]))
  | base | top | bottom | emptyRecord | exactEmpty => rfl
  | union a b ha hb | inter a b ha hb | pair a b ha hb | record _ a b ha hb | recordDefault _ a b ha hb =>
    simp only [tyNames] at h
    simp only [TyTerm.eval,ha (agLeft h),hb (agRight h)]
  | variant _ x hx | required _ x hx =>
    simp only [TyTerm.eval,hx h]
  | arrow a ri b ro ha hb =>
    simp only [tyNames] at h
    simp only [TyTerm.eval, ha (agLeft (agLeft (agLeft h))),
      row_congr ri e f (agRight (agLeft (agLeft h))),
      hb (agRight (agLeft h)),row_congr ro e f (agRight h)]

theorem expr_congr (r : RowExpr scopes α) (e f : α → Computation)
    (h : ∀ x ∈ exprNames r, e x = f x) : r.eval e = r.eval f := by
  induction r with
  | var x => exact congrArg Prod.snd (h x (by simp [exprNames]))
  | empty | head => rfl
  | union a b ha hb =>
    simp only [exprNames] at h
    simp only [RowExpr.eval,ha (agLeft h),hb (agRight h)]
  | protect _ _ a ha | release _ _ a ha | residual _ a ha =>
    simp only [RowExpr.eval,ha h]

theorem holds_congr (a : Atom scopes α) (e f : α → Computation)
    (h : ∀ x ∈ names a, e x = f x) : a.Holds e ↔ a.Holds f := by
  cases a with
  | tyLe a b =>
    simp only [names] at h
    simp only [Atom.Holds,ty_congr a e f (agLeft h),ty_congr b e f (agRight h)]
  | rowLe a b =>
    simp only [names] at h
    simp only [Atom.Holds,expr_congr a e f (agLeft h),row_congr b e f (agRight h)]

def localName : Fin n ⊕ α → Option (Fin n)
  | .inl i => some i
  | .inr _ => none

def live (c : Clause scopes α) : List (Fin c.locals) :=
  ((c.atoms.flatMap names).filterMap localName).eraseDups

theorem live_of_occurs (c : Clause scopes α) (a : Atom scopes (Fin c.locals ⊕ α))
    (found : a ∈ c.atoms) (i : Fin c.locals) (h : .inl i ∈ names a) : i ∈ live c :=
  List.mem_eraseDups.mpr (List.mem_filterMap.mpr
    ⟨.inl i,List.mem_flatMap.mpr ⟨a,found,h⟩,rfl⟩)

def denseIndex (live : List (Fin n)) (i : Fin n) : Option (Fin live.length) :=
  if h : live.idxOf i < live.length then some ⟨live.idxOf i,h⟩ else none

def renumber (live : List (Fin n)) : Fin n ⊕ α → CompTerm (Fin live.length ⊕ α)
  | .inr a => .var (.inr a)
  | .inl i =>
    match denseIndex live i with
    | some j => CompTerm.var (.inl j)
    | none => CompTerm.pure .bottom

theorem denseIndex_found (live : List (Fin n)) (i : Fin n) (h : i ∈ live) :
    ∃ j : Fin live.length, denseIndex live i = some j ∧ live[j] = i := by
  have hi := List.idxOf_lt_length_of_mem h
  refine ⟨⟨live.idxOf i,hi⟩,by simp [denseIndex,hi],?_⟩
  exact List.getElem_idxOf hi

def compact (c : Clause scopes α) : Clause scopes α :=
  ⟨(live c).length,c.atoms.map (Atom.subst (renumber (live c)))⟩

def expand (live : List (Fin n)) (w : Fin live.length → Computation) (i : Fin n) : Computation :=
  match denseIndex live i with
  | some j => w j
  | none => (.bottom,Common.rowEmpty)

theorem compact_exact (c : Clause scopes α) (e : α → Computation) :
    (compact c).Satisfiable e ↔ c.Satisfiable e := by
  simp only [compact,Clause.Satisfiable,Clause.Holds,CommonEffectClauses.all_subst]
  constructor
  · rintro ⟨w, held⟩
    refine ⟨expand (live c) w, ?_⟩
    intro atom ha
    refine (holds_congr atom _ _ ?_).mp (held atom ha)
    intro name _
    cases name with
    | inr a => rfl
    | inl i =>
      simp only [renumber,expand,Sum.elim_inl]
      split <;> rfl
  · rintro ⟨values, held⟩
    let w : Fin (live c).length → Computation := fun j => values ((live c)[j])
    refine ⟨w, ?_⟩
    intro atom ha
    refine (holds_congr atom _ _ ?_).mpr (held atom ha)
    intro name hn
    cases name with
    | inr a => rfl
    | inl i =>
      obtain ⟨j,hj,original⟩ := denseIndex_found (live c) i (live_of_occurs c atom ha i hn)
      simp only [renumber,hj,CompTerm.eval_var,Sum.elim_inl,w,original]

end Yulang.I143.C679.DenseClauses
