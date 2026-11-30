import Yulang.GeneralDeclarativeI65I74MergedOutputEntry439
import Yulang.GeneralNominalDemandMerging
import Yulang.GeneralNominalIdentities
import Yulang.GeneralDeclarativeI65I74OriginalRoster485

/-! The scoped input projection. The view's optional origin is
independently supplied at the exact original physical argument.
Nothing gets an origin merely because its interval endpoints agree. -/
namespace Yulang.MergedChild533
open GeneralNominalDemandMerging (Site SameInputs)
open GeneralNominalRecursiveInspection (Origin)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalIdentities (pair pair_injective)
open GeneralDeclarativeWhere319 (Capture)

def occurrenceCode533 : List Nat → Nat
  | [] => 0
  | x :: xs => pair x (occurrenceCode533 xs) + 1

theorem occurrence_code_keeps_the_entire_physical_path : Function.Injective occurrenceCode533 := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons x xs => simp [occurrenceCode533] at h
  | cons x xs ih =>
    intro b h
    cases b with
    | nil => simp [occurrenceCode533] at h
    | cons y ys =>
      have zipped : (x,occurrenceCode533 xs) = (y,occurrenceCode533 ys) :=
        pair_injective (Nat.add_right_cancel h)
      have hd := congrArg Prod.fst zipped
      have tl := ih (congrArg Prod.snd zipped)
      change x = y at hd
      rw [hd,tl]

structure OriginalInputView533 (roles : Roles.RoleDecls) (q : GeneralDeclarativeI65.Request) where
  exactArity : q.demand.arguments.length = (roles q.demand.role).arity
  inputOrigin : Fin q.demand.arguments.length → Option Origin
  declared : ∀ output ∈ q.demand.outputs,
    ∃ body, (roles q.demand.role).assoc output.name = some body

def OriginalInputView533.atOriginal {roles q} (v : OriginalInputView533 roles q)
    (i : Fin (roles q.demand.role).arity) : Capture :=
  q.demand.arguments[i.val]'(v.exactArity.symm ▸ i.isLt)

def OriginalInputView533.asOldSite {roles q} (v : OriginalInputView533 roles q) :
    Site roles :=
  ⟨⟨occurrenceCode533 q.occurrence,⟨q.demand.role,
    fun i => ((v.atOriginal i).lower,(v.atOriginal i).upper),q.demand.outputs,v.declared⟩⟩,
    List.ofFn v.inputOrigin,by rw [List.length_ofFn]; exact v.exactArity⟩

theorem source_site_lifts_all_input_origins_and_keeps_the_named_outputs
    {roles q} (v : OriginalInputView533 roles q) :
    v.asOldSite.occurrence.demand.outputs = q.demand.outputs ∧
    ∀ i : Fin q.demand.arguments.length,
      v.asOldSite.inputs[i.val]? = some (v.inputOrigin i) := by
  refine ⟨rfl,?_⟩
  intro i
  simp [OriginalInputView533.asOldSite]

theorem any_missing_original_input_origin_rules_out_the_same_input_relation
    {roles q r} (v : OriginalInputView533 roles q) (w : OriginalInputView533 roles r)
    (models : Assignment → Prop)
    (i : Fin q.demand.arguments.length) (missing : v.inputOrigin i = none) :
    ¬ SameInputs models v.asOldSite w.asOldSite := by
  apply GeneralNominalDemandMerging.unknown_input_prevents_merge
  have seen := (source_site_lifts_all_input_origins_and_keeps_the_named_outputs v).2 i
  rw [missing] at seen
  exact List.mem_of_getElem? seen

theorem projected_numeric_occurrence_cannot_merge_the_receipt_addresses
    {roles q r} (v : OriginalInputView533 roles q) (w : OriginalInputView533 roles r)
    (h : v.asOldSite.occurrence.identity = w.asOldSite.occurrence.identity) :
    q.occurrence = r.occurrence :=
  occurrence_code_keeps_the_entire_physical_path h

private theorem all2_original_positions {a b : Type}
    (rel : a → b → Prop) (xs : List a) (ys : List b) :
    GeneralNominalDemandMerging.All₂ rel xs ys ↔
      xs.length = ys.length ∧ ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → rel x y := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      exact ⟨fun _ => ⟨rfl,fun i x _ absent _ => by simp at absent⟩,fun _ => .nil⟩
    | cons y ys =>
      constructor
      · intro h; cases h
      · rintro ⟨h,_⟩; simp at h
  | cons x xs ih =>
    cases ys with
    | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨h,_⟩; simp at h
    | cons y ys =>
      constructor
      · intro both
        cases both with
        | cons current rest =>
          obtain ⟨same,all⟩ := (ih ys).mp rest
          refine ⟨by simp [same],?_⟩
          intro i a b xa yb
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero,Option.some.injEq] at xa yb
            subst a; subst b
            exact current
          | succ i => exact all i a b xa yb
      · rintro ⟨same,tests⟩
        apply GeneralNominalDemandMerging.All₂.cons (tests 0 x y rfl rfl)
        apply (ih ys).mpr
        refine ⟨by simpa using same,?_⟩
        intro i a b aAt bAt
        exact tests (i+1) a b aAt bAt

theorem same_inputs_requires_every_position_with_its_own_independent_origins
    {roles q r} (v : OriginalInputView533 roles q) (w : OriginalInputView533 roles r)
    (models : Assignment → Prop) :
    SameInputs models v.asOldSite w.asOldSite ↔
      q.demand.role = r.demand.role ∧ q.demand.arguments.length = r.demand.arguments.length ∧
      ∀ (i : Nat) a b, v.asOldSite.inputs[i]? = some a → w.asOldSite.inputs[i]? = some b →
        GeneralNominalDemandMerging.Related models a b := by
  unfold SameInputs
  rw [all2_original_positions]
  simp [OriginalInputView533.asOldSite]

theorem original_visible_roster_ignores_added_named_output_clauses
    (pre : GeneralDeclarativeI65.I72.FullState)
    (q r : GeneralDeclarativeI65.Request) (role : q.demand.role = r.demand.role) (i : Nat) :
    GeneralDeclarativeI65.I72.CandidateTape485.rosterCell485 ⟨pre,q⟩ i =
      GeneralDeclarativeI65.I72.CandidateTape485.rosterCell485 ⟨pre,r⟩ i := by
  let read : Nat → Option (Nat × GeneralDeclarations.Declaration) := fun role => do
    let book := (GeneralDeclarativeWitnessDeclaredState357.authoredRegistry pre.base.core.current).declarations
    let row ← (book.filter (fun d : GeneralDeclarations.Declaration => d.role == role))[i]?
    let ordinal ← GeneralDeclarativeI65.unfilterOrdinal395
      (fun d : GeneralDeclarations.Declaration => d.role == role) book i
    pure (ordinal,row)
  change read q.demand.role = read r.demand.role
  exact congrArg read role

theorem genuine_source_centers_have_the_same_input_only_if_all_given_models_agree
    (models : Assignment → Prop) (a b : Nat) :
    GeneralNominalDemandMerging.Related models (some (.source a)) (some (.source b)) →
    ∀ m, models m → CommonNominalFullCarrier.Equivalent (m a).1 (m b).1 := by
  rintro ⟨before,after,ob,oa,stable⟩ m fits
  cases Option.some.inj ob
  cases Option.some.inj oa
  exact (stable m fits).2.2 _ _ (.source a) (.source b)

namespace TernaryControl
open GeneralNominalDemandMerging (Related source_same All₂)
open CommonNominalFullCarrier (nominal nominal_regular_invariant_exact)

def roles : Roles.RoleDecls :=
  fun _ => ⟨3,fun _ => some none,by intro _ _ h; cases h⟩

def request (path : Nat) (middle : Nat) (outputs : List GeneralSourceState.Output) :
    GeneralDeclarativeI65.Request :=
  ⟨[path],⟨7,[⟨10,11,12⟩,⟨20,21,22⟩,⟨30,middle,35⟩],outputs⟩⟩

def original (path : Nat) (center : Nat) (outputs : List GeneralSourceState.Output) :
    OriginalInputView533 roles (request path center outputs) :=
  ⟨rfl,fun i => some (.source (request path center outputs).demand.arguments[i].center),
    fun _ _ => ⟨none,rfl⟩⟩

def base := original 93 32 [⟨9,50⟩]
def sameSource := original 94 32 []
def otherCenter := original 95 33 [⟨9,50⟩]
def world : Assignment :=
  fun n => ((if n ∈ [10,20,30] then .bottom else
    if n ∈ [12,22,35] then .top else nominal (if n = 33 then 91 else 90) []),Common.rowEmpty)

private theorem bounds_every_actual_type (t : CommonNominalFullCarrier.Ty) :
    CommonNominalFullCarrier.Subtype .bottom t ∧ CommonNominalFullCarrier.Subtype t .top := by
  open CommonNominalFullCarrier CommonNominalFullDemand in
  exact ⟨fun depth rank env _ _ obs _ => probeAt_bottom rank obs,by
    intro depth rank env demand h obs target
    have p : ProbeAt Common.rowLe rank env .top obs := h obs target
    cases obs <;> cases rank <;>
      simp_all [ProbeAt,ProbeStep,MaskedProbeStep]⟩

theorem one_assignment_satisfies_both_whole_ternary_endpoint_windows :
    ∀ i : Fin 3,
      GeneralNominalCaptureMerges.Fits world
        ((base.atOriginal i).lower,(base.atOriginal i).upper) (world (base.atOriginal i).center).1 ∧
      GeneralNominalCaptureMerges.Fits world
        ((otherCenter.atOriginal i).lower,(otherCenter.atOriginal i).upper)
        (world (otherCenter.atOriginal i).center).1 := by
  intro i
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by
    have many : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
    exact many.elim (fun eq => .inl (Fin.eq_of_val_eq eq))
      (fun casesI => casesI.elim (fun eq => .inr (.inl (Fin.eq_of_val_eq eq)))
        (fun eq => .inr (.inr (Fin.eq_of_val_eq eq))))
  rcases casesI with rfl|rfl|rfl <;>
    exact ⟨bounds_every_actual_type _,bounds_every_actual_type _⟩

theorem same_three_real_centers_ignore_the_named_output_extent :
    SameInputs (fun _ => True) base.asOldSite sameSource.asOldSite := by
  have implies (a : Nat) :
      Related (fun _ => True) (some (.source a)) (some (.source a)) :=
    ⟨.source a,.source a,rfl,rfl,source_same _ a⟩
  exact ⟨rfl,.cons (implies 11) (.cons (implies 21) (.cons (implies 32) .nil))⟩

theorem identical_three_endpoint_pairs_do_not_supply_the_third_real_center :
    (List.ofFn base.atOriginal).map (fun a => (a.lower,a.upper)) =
      (List.ofFn otherCenter.atOriginal).map (fun a => (a.lower,a.upper)) ∧
    ¬ SameInputs (fun _ => True) base.asOldSite otherCenter.asOldSite := by
  refine ⟨rfl,?_⟩
  intro h
  have exact := (same_inputs_requires_every_position_with_its_own_independent_origins
    base otherCenter (fun _ => True)).mp h
  have last := exact.2.2 2 (some (.source 32)) (some (.source 33)) rfl rfl
  have clash := genuine_source_centers_have_the_same_input_only_if_all_given_models_agree
    (fun _ => True) 32 33 last world True.intro
  have same := (nominal_regular_invariant_exact 90 91 [] []).mp clash.1
  exact (by decide : ¬ 90 = 91) same.1

end TernaryControl

end Yulang.MergedChild533
