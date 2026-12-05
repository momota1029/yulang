import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Read652
import Yulang.RowFlowSchemes
import Yulang.GeneralDeclarativeWitnessSparseVariance357

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.RowFlowSchemes

/-- Set rows; choice of capitalization or textual listing order is irrelevant.
Everything in the single-family source seed is known, but upper rows remain open. -/
abbrev RowSet := String → Prop

def subRow (x y : RowSet) : Prop := ∀ f, x f → y f

def rowSetAlgebra : Algebra RowSet where
  empty := fun _ => False
  join := fun a b f => a f ∨ b f
  le := subRow
  refl _ _ h := h
  trans ab bc f h := bc f (ab f h)
  empty_le _ _ h := h.elim
  join_le_iff := by
    intro a b u
    exact ⟨fun h => ⟨fun f ha => h f (.inl ha),fun f hb => h f (.inr hb)⟩,
      fun ⟨ha,hb⟩ f h => h.elim (ha f) (hb f)⟩

theorem subRow_antisymm {a b : RowSet} (ab : subRow a b) (ba : subRow b a) : a = b :=
  funext fun f => propext ⟨ab f,ba f⟩

def BodyRow.seed (b : BodyRow) : RowSet := fun f => f ∈ b.lower

inductive Slot where
  | seed
  | source
  | argument
  | head
  | binder
  deriving DecidableEq, Repr

def Slot.index : Slot → Fin 5
  | .seed => 0
  | .source => 1
  | .argument => 2
  | .head => 3
  | .binder => 4

theorem slot_index_injective : Function.Injective Slot.index := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

inductive Kind where
  | value | row
  deriving DecidableEq, Repr

inductive Polarity where
  | positive | negative | invariant
  deriving DecidableEq, Repr

inductive Basis where
  | effectLower | sourceIdentity | binderIdentity | covariance
  deriving DecidableEq, Repr

structure Edge where
  low : Slot
  high : Slot
  basis : Basis
  fromSite : FileSite
  intoSite : FileSite
  deriving DecidableEq, Repr

def Edge.constraint (e : Edge) : Constraint 5 :=
  (.var e.low.index,.var e.high.index)

structure Receipt where
  argument : ArgumentRead
  head : HeadRead
  kind : Kind
  polarity : Polarity
  edges : List Edge
  deriving DecidableEq, Repr

def edges (a : ArgumentRead) (h : HeadRead) : List Edge :=
  [⟨.seed,.source,.effectLower,a.callbackSite,a.constructorSite⟩,
   ⟨.source,.argument,.sourceIdentity,a.constructorSite,a.argumentSite⟩,
   ⟨.argument,.source,.sourceIdentity,a.argumentSite,a.constructorSite⟩,
   ⟨.head,.binder,.binderIdentity,h.headerSite,h.binderSite⟩,
   ⟨.binder,.head,.binderIdentity,h.binderSite,h.headerSite⟩,
   ⟨.argument,.head,.covariance,a.argumentSite,h.binderSite⟩]

def makeReceipt (a : ArgumentRead) (h : HeadRead) : Receipt :=
  ⟨a,h,.row,.positive,edges a h⟩

def writeReceipts (files : List OriginalFile) (q : OriginalOccurrence) : Option (List Receipt) :=
  (readInput files q).map fun p => p.loaded.map (makeReceipt p.argument)

/-- Receipt checking is deliberately local to the row slice, not the old
dispatcher or an implementation election. Whole exact comparison rejects
a changed edge, role/head twin, kind, direction, or original span. -/
def checkReceipt (files : List OriginalFile) (q : OriginalOccurrence) (c : Receipt) : Bool :=
  (writeReceipts files q).any (fun cs => cs.contains c)

theorem check_receipt_exact (files : List OriginalFile) (q : OriginalOccurrence) (c : Receipt) :
    checkReceipt files q c = true ↔
    ∃ p h, readInput files q = some p ∧ h ∈ p.loaded ∧ c = makeReceipt p.argument h := by
  unfold checkReceipt writeReceipts
  cases readInput files q with
  | none => simp
  | some p => simp [eq_comm]

abbrev Rows := Valuation 5 RowSet

def Rows.atSlot (r : Rows) (s : Slot) : RowSet := r s.index

/-- Independent model conditions: actual required effect included in the
source row; each physical slot reads its own source anchor, and only the
covariant comparison relates the two physical positions. These conditions
do not mention generated edges, solving, or existence of a fitting model. -/
def SourceRows (b : BodyRow) (r : Rows) : Prop :=
  r.atSlot .seed = b.seed ∧
  subRow b.seed (r.atSlot .source) ∧
  r.atSlot .argument = r.atSlot .source ∧
  r.atSlot .head = r.atSlot .binder ∧
  subRow (r.atSlot .argument) (r.atSlot .head)

def rowProblem (a : ArgumentRead) (h : HeadRead) : Problem 5 :=
  (edges a h).map Edge.constraint

theorem edges_models (a : ArgumentRead) (h : HeadRead) (r : Rows) :
    Models rowSetAlgebra (rowProblem a h) r ↔
    subRow (r.atSlot .seed) (r.atSlot .source) ∧
    subRow (r.atSlot .source) (r.atSlot .argument) ∧
    subRow (r.atSlot .argument) (r.atSlot .source) ∧
    subRow (r.atSlot .head) (r.atSlot .binder) ∧
    subRow (r.atSlot .binder) (r.atSlot .head) ∧
    subRow (r.atSlot .argument) (r.atSlot .head) := by
  simp [Models, rowProblem, edges, Edge.constraint, Constraint.Holds,
    rowSetAlgebra, Rows.atSlot, eval]

theorem source_generated_all_models (a : ArgumentRead) (h : HeadRead) (r : Rows) :
    SourceRows a.body r ↔
      r.atSlot .seed = a.body.seed ∧ Models rowSetAlgebra (rowProblem a h) r := by
  rw [edges_models]
  constructor
  · rintro ⟨seed,eff,actual,bind,flow⟩
    exact ⟨seed,seed.symm ▸ eff,
      fun f hf => actual.symm ▸ hf,fun f hf => actual ▸ hf,
      fun f hf => bind ▸ hf,fun f hf => bind.symm ▸ hf,flow⟩
  · rintro ⟨seed,eff,sa,as,hb,bh,flow⟩
    exact ⟨seed,seed ▸ eff,subRow_antisymm as sa,subRow_antisymm hb bh,flow⟩

theorem rows_pointwise_eq {r s : Rows} (h : PointwiseEquivalent rowSetAlgebra r s) : r = s :=
  funext fun i => subRow_antisymm (h i).1 (h i).2

theorem source_scheme_all_models (a : ArgumentRead) (h : HeadRead) (scheme : Scheme 5)
    (solved : solve (rowProblem a h) = .solved scheme) (r : Rows) :
    SourceRows a.body r ↔
      r.atSlot .seed = a.body.seed ∧ ∃ parameter, instantiate rowSetAlgebra scheme parameter = r := by
  rw [source_generated_all_models]
  constructor
  · rintro ⟨seed,model⟩
    obtain ⟨param,hp⟩ := (solve_models_exact rowSetAlgebra _ _ solved r).mp model
    exact ⟨seed,param,rows_pointwise_eq hp⟩
  · rintro ⟨seed,param,rfl⟩
    exact ⟨seed,solve_instantiates_model rowSetAlgebra _ _ solved param⟩

/-- The actual executable row machine does not need a soluble-model
certificate. All RHS terms here are single physical slots. -/
def rowScheme (a : ArgumentRead) (h : HeadRead) : Scheme 5 :=
  coalesce (flatten (rowProblem a h))

theorem row_scheme_runs (a : ArgumentRead) (h : HeadRead) :
    solve (rowProblem a h) = .solved (rowScheme a h) := by
  apply (solve_solved_iff ..).mpr
  exact ⟨rfl,rfl⟩

theorem source_computed_scheme_exact (a : ArgumentRead) (h : HeadRead) (r : Rows) :
    SourceRows a.body r ↔ r.atSlot .seed = a.body.seed ∧
      ∃ parameter, instantiate rowSetAlgebra (rowScheme a h) parameter = r :=
  source_scheme_all_models a h _ (row_scheme_runs a h) r

open Yulang.GeneralDeclarativeWitnessSparseVariance357 in
/-- This exact field is a nullary arrow to Bool using only its
declared return-row parameter. Key 0 is local to this one-constructor
mode problem; source identity remains the file-qualified declaration. -/
def declaredShape (_ : ArgumentRead) :
    Yulang.GeneralDeclarativeWitnessSparseVariance357.Source 3 0 1 :=
  ⟨[⟨0,[(.row,0)]⟩],
    fun i => if i.val = 0 then .arrow (.inl 1) .empty (.inl 2) (.var 0)
      else if i.val = 1 then .base .unit else .base .bool,fun _ => 0⟩

open Yulang.GeneralDeclarativeWitnessSparseVariance357 in
theorem declared_shape_mode (a : ArgumentRead) :
    ((Yulang.GeneralDeclarativeWitnessSparseVariance357.compile (declaredShape a)).bind
      (fun table => Yulang.GeneralDeclarativeWitnessSparseVariance357.lookup table 0)) =
      some [⟨.row,.covariant⟩] := by
  unfold declaredShape
  decide +kernel

/-- The strict witness adds exactly one extra family to the open head.
No infinite row is required to separate inclusion from equality/reversal. -/
def strictRows (b : BodyRow) (fresh : String) : Rows :=
  fun i =>
    if i = Slot.head.index ∨ i = Slot.binder.index
    then fun f => b.seed f ∨ f = fresh
    else b.seed

theorem strict_rows_satisfy (b : BodyRow) (fresh : String) : SourceRows b (strictRows b fresh) := by
  simp [SourceRows, Rows.atSlot, strictRows, Slot.index, subRow]
  exact fun _ h => Or.inl h

theorem strict_rows_not_reverse (b : BodyRow) (fresh : String) (hf : fresh ∉ b.lower) :
    ¬ subRow ((strictRows b fresh).atSlot .head) ((strictRows b fresh).atSlot .argument) := by
  intro h
  apply hf
  exact h fresh (by simp [Rows.atSlot, strictRows, Slot.index])


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
