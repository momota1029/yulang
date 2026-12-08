import Yulang.I146GuardLedgerActualC702

/-! §10.5 ordinary typing of arbitrarily many computed conditions
whose arms return the retained argument. The result lists here are
existential typing witnesses, not input to the executable traversal. -/
namespace Yulang.I146.C702.Guard.Chain

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I146.C698.Shared (exact_call_shape)
open Yulang.I146.C701.Joint.Computed (booleanClamp clamp_is_boolean
  good_guard_can_be_clipped_without_weakening)
open Yulang.I146.C701.Covariant (ArgModel Demands satisfies clipped all_covariant_demand_models)
open Yulang.I145.C697.Arrow (fnValue arrow_le evalRows rows_mono)
open Yulang.I145.C697.ExactCall (constrain_to_argument)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.CommonEffectUniversalArms (union_le_iff)
open Common (rowEmpty rowJoin rowLe_refl subtype_refl subtype_trans)
open Inference (Base)

def expression : List Base → Resolved s
  | [] => .var 0
  | tag::rest => .branch (.app (.var 0) (.lit tag)) (.var 0) (expression rest)

def source (s : Nat) (tags : List Base) : Input s :=
  ⟨[],[],.lam (.app (.var 0) (expression tags))⟩

def valueInput (b : Base) : Computation := pure (.base b)

def guardModel (b : Base) : ArgModel := ⟨fun _ => valueInput b,fun _ => comp_refl _⟩

def constraints (x : Computation) : List Base → List Computation → Prop
  | [],[] => True
  | b::bs,g::gs =>
    Common.Subtype x.1 (Comp.arrow Common.model (valueInput b) (booleanClamp g)) ∧
    constraints x bs gs
  | _,_ => False

def deliveredRow (x : Common.Row) : List Computation → Common.Row
  | [] => x
  | g :: gs => rowJoin (rowJoin x g.2) (rowJoin x (deliveredRow x gs))

def argument (g : List Computation) (x : Computation) : Computation :=
  (x.1,deliveredRow x.2 g)

theorem chain_outputs_its_exact_rows_and_constraints (tags : List Base) (x out : Computation) :
    Typing [] ([.mono x] : List (Binding s)) (expression (s := s) tags).embed out ↔
      ∃ gs, constraints x tags gs ∧ Comp.le Common.model (argument gs x) out := by
  induction tags generalizing out with
  | nil =>
    constructor
    · intro found
      exact ⟨[],trivial,(mono_var (Γ := ([.mono x] : List (Binding s))) (v := x) (i := 0) rfl).mp found⟩
    · rintro ⟨gs,yes,under⟩
      cases gs with
      | nil => exact (mono_var (Γ := ([.mono x] : List (Binding s))) (v := x) (i := 0) rfl).mpr under
      | cons g gs => cases yes
  | cons tag tags ih =>
    change Typing [] ([.mono x] : List (Binding s))
      (.branch (.app (.var 0) (.lit tag)) (.var 0) (expression (s := s) tags).embed) out ↔ _
    rw [Typing.branch_iff]
    constructor
    · rintro ⟨e,l,r,guard,left,right,upper⟩
      obtain ⟨g,call,has⟩ := (exact_call_shape (Γ := [.mono x])
        (fun _ => mono_var (v := x) (i := 0) rfl) (fun _ => Typing.lit_iff _ _ _ _) _).mp guard
      obtain ⟨gs,rest,result⟩ := (ih r).mp right
      have L := (mono_var (Γ := ([.mono x] : List (Binding s))) (v := x) (i := 0) rfl).mp left
      have call' := subtype_trans call ((arrow_le (valueInput tag) g (valueInput tag) (booleanClamp g)
        rowEmpty rowEmpty).mpr
        ⟨comp_refl _,good_guard_can_be_clipped_without_weakening g has.1,rowLe_refl _⟩).1
      refine ⟨g::gs,⟨call',rest⟩,
        ⟨subtype_trans L.1 ((union_le_iff _ _ _).mp upper.1).1,?_⟩⟩
      intro k m
      change rowJoin (rowJoin x.2 g.2) (rowJoin x.2 (deliveredRow x.2 gs)) k at m
      exact upper.2 k (m.elim (fun h => .inl (has.2 k h)) (fun h =>
        .inr (h.elim (fun q => .inl (L.2 k q)) (fun q => .inr (result.2 k q)))))
    · rintro ⟨gs,good,upper⟩
      cases gs with
      | nil => cases good
      | cons g gs =>
        obtain ⟨hit,rest⟩ := good
        refine ⟨rowJoin x.2 g.2,x,argument gs x,?_,?_,?_,?_⟩
        · exact (exact_call_shape (Γ := [.mono x])
            (fun _ => mono_var (v := x) (i := 0) rfl) (fun _ => Typing.lit_iff _ _ _ _) _).mpr
            ⟨booleanClamp g,hit,clamp_is_boolean _,rowLe_refl _⟩
        · exact .var rfl (.mono (comp_refl _))
        · exact (ih _).mpr ⟨gs,rest,comp_refl _⟩
        · exact ⟨(union_le_iff _ _ _).mpr ⟨upper.1,upper.1⟩,upper.2⟩

theorem argument_is_covariant (gs : List Computation) {a b : Computation}
    (under : Comp.le Common.model a b) :
    Comp.le Common.model (argument gs a) (argument gs b) := by
  refine ⟨under.1,?_⟩
  induction gs with
  | nil => exact under.2
  | cons g gs ih =>
    intro k h
    change rowJoin (rowJoin a.2 g.2) (rowJoin a.2 (deliveredRow a.2 gs)) k at h
    exact h.elim (fun z => .inl (z.elim (fun q => .inl (under.2 k q)) Or.inr))
      (fun z => .inr (z.elim (fun q => .inl (under.2 k q)) (fun q => .inr (ih k q))))

def callArgs (gs : List Computation) : ArgModel :=
  ⟨argument gs, argument_is_covariant gs⟩

def literalDemands (bs : List Base) (gs : List Computation) : Demands :=
  bs.zipWith (fun b g => (guardModel b,booleanClamp g)) gs

theorem constraint_length (b : List Base) (g : List Computation) (x : Computation)
    (good : constraints x b g) : g.length = b.length := by
  induction b generalizing g with
  | nil => cases g with | nil => rfl | cons _ _ => cases good
  | cons b bs ih =>
    cases g with
    | nil => cases good
    | cons g gs =>
      change _ ∧ constraints x bs gs at good
      simp only [List.length_cons,ih _ good.2]

theorem constraints_are_demands (b : List Base) (g : List Computation) (x : Computation)
    (len : g.length = b.length) :
    constraints x b g ↔ satisfies (literalDemands b g) x := by
  induction b generalizing g with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp len
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ => trivial⟩
  | cons b bs ih =>
    cases g with
    | nil => simp at len
    | cons g gs =>
      have k : gs.length = bs.length := Nat.succ.inj len
      constructor
      · rintro ⟨head,tail⟩ q mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact head
        · exact (ih _ k).mp tail _ rest
      · intro fits
        exact ⟨fits _ List.mem_cons_self,(ih _ k).mpr (fun q h => fits q (List.mem_cons_of_mem _ h))⟩

def allDemands (b : List Base) (gs : List Computation) (ret : Computation) : Demands :=
  literalDemands b gs ++ [(callArgs gs,ret)]

theorem call_has_all_chain_demands (b : List Base) (x out : Computation) :
    Typing [] ([.mono x] : List (Binding s)) (.app (.var 0) (expression (s := s) b).embed) out ↔
      ∃ gs ret, gs.length = b.length ∧ satisfies (allDemands b gs ret) x ∧
        Comp.le Common.model (evalRows x.2 ret) out := by
  rw [Typing.app_iff]
  constructor
  · rintro ⟨dom,ret,e,f,arg,upper⟩
    obtain ⟨gs,fit,L⟩ := (chain_outputs_its_exact_rows_and_constraints b x _).mp arg
    have len := constraint_length _ _ _ fit
    have H := (mono_var (Γ := ([.mono x] : List (Binding s))) (v := x) (i := 0) rfl).mp f
    obtain ⟨v,_,prepared,all⟩ := (constrain_to_argument x (argument gs x) out).mp
      ⟨dom,ret,e,H,L,upper⟩
    refine ⟨gs,v,len,?_,le_trans _ _ _ (rows_mono prepared.2 (comp_refl _)) all⟩
    intro q h
    rcases List.mem_append.mp h with lit | final
    · exact (constraints_are_demands _ _ _ len).mp fit q lit
    · obtain rfl := List.mem_singleton.mp final
      exact prepared.1
  · rintro ⟨gs,v,len,fit,upper⟩
    refine ⟨argument gs x,v,x.2,.var rfl (.mono ⟨?_,rowLe_refl _⟩),?_,upper⟩
    · exact fit _ (List.mem_append_right _ List.mem_cons_self)
    · apply (chain_outputs_its_exact_rows_and_constraints b x _).mpr
      exact ⟨gs,(constraints_are_demands _ _ _ len).mpr
        (fun q h => fit q (List.mem_append_left _ h)),comp_refl _⟩

theorem chain_lambda_model (s : Nat) (b : List Base) (out : Computation) :
    Declarative (source s b) out ↔
      ∃ gs v raw, gs.length = b.length ∧
        let d := clipped (allDemands b gs v) raw
        Comp.le Common.model (fnValue d (evalRows d.2 v) rowEmpty) out := by
  change Typing [] [] (.lam (.app (.var 0) (expression (s := s) b).embed)) out ↔ _
  rw [Typing.lam_iff]
  have exact (gs : List Computation) (v : Computation) :=
    all_covariant_demand_models (allDemands b gs v) (fun x => evalRows x.2 v)
      (fun h _ => rows_mono h.2 (comp_refl _)) out
  constructor
  · rintro ⟨x,r,typing,upper⟩
    obtain ⟨gs,v,len,fit,getting⟩ := (call_has_all_chain_demands b x r).mp typing
    obtain ⟨raw,m⟩ := (exact gs v).mp ⟨x,fit,le_trans _ _ _
      ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,getting,rowLe_refl _⟩) upper⟩
    exact ⟨gs,v,raw,len,m⟩
  · rintro ⟨gs,v,raw,len,model⟩
    obtain ⟨x,fit,upper⟩ := (exact gs v).mpr ⟨raw,model⟩
    exact ⟨x,evalRows x.2 v,(call_has_all_chain_demands b x _).mpr
      ⟨gs,v,len,fit,comp_refl _⟩,upper⟩

end Yulang.I146.C702.Guard.Chain
