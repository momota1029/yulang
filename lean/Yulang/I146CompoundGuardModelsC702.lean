import Yulang.I146GuardChainModelC702

/-! §10.5 for a conditional that is itself a condition. Each branch's
call may return any type below Bool, with each independent row left
untouched. This model refers only to ordinary resolved typing. -/
namespace Yulang.I146.C702.Guard.Compound

open Inference (Base)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I146.C698.Shared (exact_call_shape)
open Yulang.I146.C701.Joint.Computed (booleanClamp clamp_is_boolean good_guard_can_be_clipped_without_weakening)
open Yulang.I146.C701.Covariant (ArgModel Demands satisfies clipped all_covariant_demand_models)
open Yulang.I146.C702.Guard.Chain (guardModel valueInput)
open Yulang.I145.C697.Arrow (fnValue arrow_le rows_mono)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.CommonEffectUniversalArms (union_le_iff)
open Common (rowEmpty rowJoin rowLe rowLe_refl subtype_refl subtype_trans)

def invocation (b : Base) : Resolved s := .app (.var 0) (.lit b)
def nested (b c d : Base) : Resolved s := .branch (invocation b) (invocation c) (invocation d)
def compoundInput (s : Nat) (b c d : Base) : Input s :=
  ⟨[],[],.lam (.branch (nested b c d) (.var 0) (.var 0))⟩

def fitGuard (b : Base) (x g : Computation) : Prop :=
  Common.Subtype x.1 (Comp.arrow Common.model (valueInput b) (booleanClamp g))

def evaluationRow (x a b c : Computation) : Common.Row :=
  rowJoin (rowJoin x.2 a.2) (rowJoin (rowJoin x.2 b.2) (rowJoin x.2 c.2))

def returned (x a b c : Computation) : Computation :=
  (x.1,rowJoin (evaluationRow x a b c) x.2)

theorem invocation_guard_model (b : Base) (x : Computation) (r : Common.Row) :
    Typing [] ([.mono x] : List (Binding s)) (invocation (s := s) b).embed (.base .bool,r) ↔
      ∃ g, fitGuard b x g ∧ rowLe (rowJoin x.2 g.2) r := by
  change Typing [] ([.mono x] : List (Binding s)) (.app (.var 0) (.lit b)) (.base .bool,r) ↔ _
  have called :=
    exact_call_shape (S := []) (x := .lit b) (Γ := ([.mono x] : List (Binding s)))
      (fun _ => mono_var (v := x) (i := 0) rfl) (fun _ => Typing.lit_iff _ _ _ _) ((.base .bool),r)
  constructor
  · intro source
    obtain ⟨g,fit,near⟩ := called.mp source
    have narrowed := good_guard_can_be_clipped_without_weakening g near.1
    exact ⟨g,subtype_trans fit ((arrow_le (valueInput b) g (valueInput b) (booleanClamp g)
      rowEmpty rowEmpty).mpr ⟨comp_refl _,narrowed,rowLe_refl _⟩).1,near.2⟩
  · rintro ⟨g,fit,near⟩
    exact called.mpr ⟨booleanClamp g,fit,clamp_is_boolean _,near⟩

theorem nested_guard_has_exactly_three_boolean_bounds (b c d : Base) (x : Computation) (r : Common.Row) :
    Typing [] ([.mono x] : List (Binding s)) (nested (s := s) b c d).embed (.base .bool,r) ↔
      ∃ a l h, fitGuard b x a ∧ fitGuard c x l ∧ fitGuard d x h ∧
        rowLe (evaluationRow x a l h) r := by
  change Typing [] ([.mono x] : List (Binding s)) (.branch (invocation b).embed
    (invocation c).embed (invocation d).embed) (.base .bool,r) ↔ _
  rw [Typing.branch_iff]
  constructor
  · rintro ⟨e,u,v,test,leftT,rightT,upper⟩
    obtain ⟨a,A,aR⟩ := (invocation_guard_model b x e).mp test
    obtain ⟨fitL,fitR⟩ := (union_le_iff _ _ _).mp upper.1
    have clip (b : Base) (y : Computation) (good : Common.Subtype y.1 (.base .bool))
        (run : Typing [] ([.mono x] : List (Binding s)) (invocation b).embed y) :
        ∃ g, fitGuard b x g ∧ rowLe (rowJoin x.2 g.2) y.2 := by
      change Typing [] ([.mono x] : List (Binding s)) (.app (.var 0) (.lit b)) y at run
      obtain ⟨g,h,p⟩ := (exact_call_shape (S := []) (x := .lit b) (Γ := ([.mono x] : List (Binding s)))
        (fun _ => mono_var (v := x) (i := 0) rfl) (fun _ => Typing.lit_iff _ _ _ _) _).mp run
      have B : Common.Subtype g.1 (.base .bool) := subtype_trans p.1 good
      exact ⟨g,subtype_trans h ((arrow_le (valueInput b) g (valueInput b)
        (booleanClamp g) rowEmpty rowEmpty).mpr
        ⟨comp_refl _,good_guard_can_be_clipped_without_weakening g B,rowLe_refl _⟩).1,p.2⟩
    obtain ⟨l,L,lR⟩ := clip c u fitL leftT
    obtain ⟨h,H,hR⟩ := clip d v fitR rightT
    refine ⟨a,l,h,A,L,H,?_⟩
    intro k seen
    exact upper.2 k (seen.elim (fun p => .inl (aR k p))
      (fun q => .inr (q.elim (fun p => .inl (lR k p)) (fun p => .inr (hR k p)))))
  · rintro ⟨a,l,h,A,L,H,upper⟩
    refine ⟨rowJoin x.2 a.2,(.base .bool,rowJoin x.2 l.2),(.base .bool,rowJoin x.2 h.2),?_,?_,?_,?_⟩
    · exact (invocation_guard_model b x _).mpr ⟨a,A,rowLe_refl _⟩
    · exact (invocation_guard_model c x _).mpr ⟨l,L,rowLe_refl _⟩
    · exact (invocation_guard_model d x _).mpr ⟨h,H,rowLe_refl _⟩
    · exact ⟨(union_le_iff _ _ _).mpr ⟨subtype_refl _,subtype_refl _⟩,upper⟩

theorem compound_body_model (b c d : Base) (x out : Computation) :
    Typing [] ([.mono x] : List (Binding s)) (.branch (nested b c d).embed (.var 0) (.var 0)) out ↔
      ∃ a l r, fitGuard b x a ∧ fitGuard c x l ∧ fitGuard d x r ∧
        Comp.le Common.model (returned x a l r) out := by
  rw [Typing.branch_iff]
  constructor
  · rintro ⟨rg,u,v,branch,arm,other,upper⟩
    obtain ⟨a,l,r,A,L,R,fit⟩ := (nested_guard_has_exactly_three_boolean_bounds b c d x rg).mp branch
    have X := (mono_var (Γ := ([.mono x] : List (Binding s))) (v := x) (i := 0) rfl).mp arm
    refine ⟨a,l,r,A,L,R,⟨subtype_trans X.1 ((union_le_iff _ _ _).mp upper.1).1,?_⟩⟩
    intro k seen
    exact upper.2 k (seen.elim (fun h => .inl (fit k h)) (fun h => .inr (.inl (X.2 k h))))
  · rintro ⟨a,l,r,A,L,R,upper⟩
    refine ⟨evaluationRow x a l r,x,x,?_,.var rfl (.mono (comp_refl _)),.var rfl (.mono (comp_refl _)),?_⟩
    · exact (nested_guard_has_exactly_three_boolean_bounds b c d x _).mpr ⟨a,l,r,A,L,R,rowLe_refl _⟩
    · refine ⟨(union_le_iff _ _ _).mpr ⟨upper.1,upper.1⟩,?_⟩
      intro k seen
      exact upper.2 k (seen.elim Or.inl (fun t => .inr (t.elim id id)))

def checksAsDemands (b c d : Base) (a l r : Computation) : Demands :=
  [(guardModel b,booleanClamp a),(guardModel c,booleanClamp l),(guardModel d,booleanClamp r)]

theorem three_fits_are_the_generated_demands (b c d : Base) (x a l r : Computation) :
    fitGuard b x a ∧ fitGuard c x l ∧ fitGuard d x r ↔ satisfies (checksAsDemands b c d a l r) x := by
  constructor
  · rintro ⟨A,B,C⟩ q m
    rcases List.mem_cons.mp m with rfl|m
    · exact A
    rcases List.mem_cons.mp m with rfl|m
    · exact B
    obtain rfl := List.mem_singleton.mp m
    exact C
  · intro all
    exact ⟨all _ List.mem_cons_self,all _ (List.mem_cons_of_mem _ List.mem_cons_self),
      all _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

theorem returned_is_covariant (a l r : Computation) {x y : Computation} (p : Comp.le Common.model x y) :
    Comp.le Common.model (returned x a l r) (returned y a l r) := by
  refine ⟨p.1,?_⟩
  intro k h
  have f (q : Computation) : rowJoin x.2 q.2 k → rowJoin y.2 q.2 k :=
    fun t => t.elim (fun v => .inl (p.2 k v)) Or.inr
  exact h.elim (fun z => .inl (z.elim (fun a' => .inl (f a a'))
    (fun r' => .inr (r'.elim (fun l' => .inl (f l l')) (fun q => .inr (f r q))))))
    (fun v => .inr (p.2 k v))

theorem compound_lambda_models (s : Nat) (b c d : Base) (out : Computation) :
    Declarative (compoundInput s b c d) out ↔ ∃ a l r raw,
      let close := clipped (checksAsDemands b c d a l r) raw
      Comp.le Common.model (fnValue close (returned close a l r) rowEmpty) out := by
  change Typing [] [] (.lam (.branch (nested b c d).embed (.var 0) (.var 0))) out ↔ _
  rw [Typing.lam_iff]
  have all (a l r : Computation) :=
    all_covariant_demand_models (checksAsDemands b c d a l r) (fun x => returned x a l r)
      (fun h _ => returned_is_covariant a l r h) out
  constructor
  · rintro ⟨x,v,inside,upper⟩
    obtain ⟨a,l,r,A,L,R,produced⟩ := (compound_body_model b c d x v).mp inside
    obtain ⟨raw,got⟩ := (all a l r).mp
      ⟨x,(three_fits_are_the_generated_demands b c d x a l r).mp ⟨A,L,R⟩,
        le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,produced,rowLe_refl _⟩) upper⟩
    exact ⟨a,l,r,raw,got⟩
  · rintro ⟨a,l,r,raw,model⟩
    obtain ⟨x,fit,upper⟩ := (all a l r).mpr ⟨raw,model⟩
    obtain ⟨A,L,R⟩ := (three_fits_are_the_generated_demands b c d x a l r).mpr fit
    exact ⟨x,returned x a l r,(compound_body_model b c d x _).mpr ⟨a,l,r,A,L,R,comp_refl _⟩,upper⟩

end Yulang.I146.C702.Guard.Compound
