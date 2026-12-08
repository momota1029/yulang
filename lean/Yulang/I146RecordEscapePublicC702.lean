import Yulang.I146RecordEscapeSemanticC702

/-! The real width-repaired visitor reaches the shared public checker
with only issued formal slots. The escaping value's formal remains a
symbolic parameter; neither application unifies it with its own use. -/
namespace Yulang.I146.C702.Records.Policy

open Inference (Base)
open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C696.Readback (codeSlots code_eval_agrees)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter (classify visibleName)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I145.C698.Alloc (WC Below varBounds pureBounds arrow_bounds code_bound_subst selectBounds
  joinBounds code_renames_into_public)
open Yulang.I146.C701.FamilyData (Expr existing_rename rename_code_slots lifted_name_not_visible)
open Yulang.I146.C702.Records.Open (recordStep record_body_has_only_one_formal_place open_record_type_is_printable)
open Yulang.I146.C698.Shared.Assembly (Port Centers Draft liftName)
open Yulang.I146.C700.Certified (putCenters centers_restored)
open Yulang.I146.C700.ReadbackTotal (checked_total_given_surface existing_subst)

variable {n : Nat} {table : Table n}

def afterWidthDraft (table : Table n) (t : Resolved 1) : Option (Draft n) := do
  let (packet,cut) ← visitWith afterWidth table [] t 0
  if packet.needs.isEmpty ∧ (codeSlots (packet.code.rename (classify cut))).all visibleName then
    some ⟨[],packet.code.rename (liftName ∘ classify cut)⟩
  else none

def afterWidthReadback (table : Table n) (t : Resolved 1) :
    Option (Yulang.I146.C698.Shared.Readback (Port n)) := do
  let d ← afterWidthDraft table t
  Yulang.I146.C698.Shared.checked d.allowed d.code

def renamedEscape (first second : Nat) (f : Expr table) (b c : Base) :
    CompTerm (Yulang.I146.C698.Shared.Name (Port n)) :=
  (resultingPair first second f b c).code.rename (liftName ∘ classify 4)

theorem within_a_code_iff_all_its_names (k : Nat) (c : Code n) :
    WC k c ↔ ∀ a ∈ codeSlots c, Below k a :=
  List.forall_mem_append.symm

theorem renamed_fresh_fields_stay_below (first second : Nat) (f : Expr table) (j cap : Nat)
    (inside : j < cap) :
    WC cap (frameUsed first second f j).body := by
  apply (within_a_code_iff_all_its_names _ _).mpr
  intro k held
  change k ∈ codeSlots ((recordStep (bindingFields first second f)).code.rename (move 0 1 j)) at held
  rw [rename_code_slots] at held
  obtain ⟨prior,mem,rfl⟩ := List.mem_map.mp held
  have allowed := record_body_has_only_one_formal_place (bindingFields first second f) prior mem
  cases prior with
  | operation key => trivial
  | parameter p =>
    cases p with
    | center x => trivial
    | localSlot i =>
      change i = 0 at allowed
      subst i
      exact inside

theorem escaped_value_names_are_owned (first second : Nat) (f : Expr table) (j cap : Nat)
    (inCap : j < cap) : WC cap (useSaved first second f j).code := by
  have domain : WC cap (.var (localName j) : Code n) := varBounds inCap
  have result := renamed_fresh_fields_stay_below first second f j cap inCap
  exact pureBounds (arrow_bounds domain result)

theorem application_names_are_owned (first second : Nat) (f : Expr table) (j cap : Nat)
    (inCap : j < cap) (b : Base) : WC cap (usedResult first second f j b).code := by
  have inFrame := renamed_fresh_fields_stay_below first second f j cap inCap
  have lit : WC cap (.pure (.base b) : Code n) := by
    exact pureBounds (by intro _ no; cases no)
  have after := code_bound_subst _ (select (localName j) (.pure (.base b))) inFrame
    (selectBounds (localName j) _ lit)
  exact ⟨after.1,joinBounds (escaped_value_names_are_owned first second f j cap inCap).2 after.2⟩

theorem actual_escape_pair_uses_only_issued_names (first second : Nat) (f : Expr table) (b c : Base) :
    WC 4 (resultingPair first second f b c).code := by
  have L := escaped_value_names_are_owned first second f 1 4 (by decide)
  have I := application_names_are_owned first second f 2 4 (by decide) b
  have J := application_names_are_owned first second f 3 4 (by decide) c
  have pair (p q : Step n) (P : WC 4 p.code) (Q : WC 4 q.code) :
      WC 4 (p.combine .pair q).code :=
    ⟨(Yulang.I145.C698.Alloc.names_append _ _ _).mpr ⟨P.1,Q.1⟩,joinBounds P.2 Q.2⟩
  exact pair _ _ L (pair _ _ I J)

theorem visit_pair_has_no_unsolved_need_before_the_shared_public_check (first second : Nat)
    (f : Expr table) (b c : Base) :
    afterWidthDraft table (useTwiceAndEscape first second f b c) = some ⟨[],renamedEscape first second f b c⟩ := by
  have computed := one_actual_run_reads_the_value_and_two_distinct_applications first second f b c
  have names := code_renames_into_public 4 _ (actual_escape_pair_uses_only_issued_names first second f b c)
  simp only [afterWidthDraft,computed.1,bind,Option.bind_some,computed.2,List.isEmpty_nil,true_and,renamedEscape]
  rw [ite_eq_left (List.all_eq_true.mpr names)]

theorem escape_pair_is_existing_syntax (first second : Nat) (f : Expr table) (b c : Base) :
    Existing (resultingPair first second f b c).code.ty := by
  have body := open_record_type_is_printable (bindingFields first second f)
  have moved (j : Nat) : Existing (frameUsed first second f j).body.ty :=
    existing_rename _ (move 0 1 j) body
  have apply (j : Nat) (b : Base) : Existing (usedResult first second f j b).code.ty := by
    apply existing_subst (moved j)
    intro k
    unfold select
    split
    · exact .base _
    · exact .var _
  exact .pair (.arrow _ _ (.var _) (moved 1)) (.pair (apply 2 b) (apply 3 c))

theorem printed_escape_has_one_checked_readback (first second : Nat) (f : Expr table) (b c : Base) :
    ∃ r : Yulang.I146.C698.Shared.Readback (Port n),
      Yulang.I146.C698.Shared.checked [] (renamedEscape first second f b c) = some r := by
  have P := existing_rename _ (liftName ∘ classify 4) (escape_pair_is_existing_syntax first second f b c)
  apply checked_total_given_surface [] _ P
  intro j seen
  unfold renamedEscape at seen
  rw [rename_code_slots] at seen
  obtain ⟨prior,_,eq⟩ := List.mem_map.mp seen
  exact False.elim (lifted_name_not_visible (classify 4 prior) j eq)

theorem escape_public_uses_the_actual_port_assignments (first second : Nat) (f : Expr table)
    (v : Fin n → Common.Ty) (p : Port n → Computation) (fixed : Centers v p) (b c : Base) :
    (renamedEscape first second f b c).eval Common.model (Yulang.I146.C698.Shared.decode 1 p)
      = predicted first second f v (p (.site 1)) b c := by
  unfold renamedEscape
  rw [CompTerm.eval_rename]
  rw [← actual_escape_result_represents_the_full_named_model first second f v (fun j => p (.site j)) b c]
  apply code_eval_agrees
  intro k mem
  have bounds := (within_a_code_iff_all_its_names _ _).mp
    (actual_escape_pair_uses_only_issued_names first second f b c) k mem
  cases k with
  | operation key => rfl
  | parameter q =>
    cases q with
    | center j => exact fixed j
    | localSlot j =>
      change j < 4 at bounds
      simp [Function.comp_def,classify,bounds,Yulang.I146.C698.Shared.Assembly.liftName,
        decode,Yulang.I145.C697.Named.decode,Yulang.I146.C698.Shared.decode]

theorem ordinary_escape_and_two_independent_calls_have_one_exact_checked_scheme (first second : Nat)
    (f : Expr table) (b c : Base) :
    ∃ r : Yulang.I146.C698.Shared.Readback (Port n),
      afterWidthReadback table (useTwiceAndEscape first second f b c) = some r ∧
      ∀ v out, Typed (Program.family (s := 1) ⟨table,useTwiceAndEscape first second f b c⟩) v out ↔
        ∃ p, Centers v p ∧ r.Up 1 p out := by
  obtain ⟨r,checked⟩ := printed_escape_has_one_checked_readback first second f b c
  have up := (Yulang.I146.C698.Shared.checked_contract _ _ _ checked).2.2
  refine ⟨r,by simpa only [afterWidthReadback,visit_pair_has_no_unsolved_need_before_the_shared_public_check,
    bind,Option.bind_some] using checked,?_⟩
  intro v out
  refine (ordinary_polymorphic_escape_and_two_calls_have_exact_models first second f v b c out).trans ?_
  constructor
  · rintro ⟨a,ok⟩
    let p := putCenters v (fun _ : Port n => a)
    have fixed := centers_restored v (fun _ : Port n => a)
    refine ⟨p,fixed,(up 1 p out).mpr ?_⟩
    rw [escape_public_uses_the_actual_port_assignments first second f v p fixed b c]
    exact ok
  · rintro ⟨p,fixed,result⟩
    have h := (up 1 p out).mp result
    rw [escape_public_uses_the_actual_port_assignments first second f v p fixed b c] at h
    exact ⟨p (.site 1),h⟩

end Yulang.I146.C702.Records.Policy
