import Yulang.I146FixedDataCallbackExactC703

/-! A fixed operation is distinct from any formal callback row, even
if a sibling handles the very same declaration. The same checker
now reads this structural fallback after previous checked drafts. -/
namespace Yulang.I146.C703.FixedReader

open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter (run)
open Yulang.I146.C698.Shared (Name Readback)
open Yulang.I146.C698.Shared.Assembly (Port Draft Build base compile ordinaryDraft selectedDraft portDraft rootInput)
open Yulang.I146.C698.Shared.IR (RowIR flatten group gather group_pieces)
open Yulang.I146.C702.Records.Policy (visitWith choosing_the_ordinary_close_recovers_every_original_visit)
open Yulang.I146.C701.FamilyData (Expr)
open Yulang.I146.C703.ProgramReader (Published checkedCandidates readDraft)
open Yulang.I146.C703.Masks.Callback (Trace)
open Yulang.I146.C703.Masks.Fixed (dataNode combined input)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

theorem an_actual_fixed_piece_is_not_another_parameter
    (r : RowIR α) (key : Nat) (m : List Nat)
    (seen : ⟨.operation key,m⟩ ∈ flatten r) :
    group r = none ∧ Masks.collect (flatten r) = none := by
  constructor
  · cases h : group r with
    | none => rfl
    | some x =>
      simp only [group,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨first,_,ps,got,_⟩ := h
      rw [group_pieces _ _ _ got] at seen
      obtain ⟨p,_,impossible⟩ := List.mem_map.mp seen
      cases impossible
  · cases h : Masks.collect (flatten r) with
    | none => rfl
    | some ps =>
      rw [Masks.collection_keeps_exactly_the_actual_flat_pieces _ _ h] at seen
      obtain ⟨⟨p,mask⟩,_,impossible⟩ := List.mem_map.mp seen
      cases impossible

theorem fixed_raw_data_keeps_the_prior_drafts_from_claiming_the_pair
    (p : Trace table) (e : Expr table) (nonempty : flatten (dataNode e).effects ≠ []) :
    FamilyReader.draft (s := 1) table (input p e).ast = none ∧ Masks.draft table (input p e).ast = none := by
  have failsOrdinary (cl : Yulang.I146.C702.Records.Policy.Close n) :
      visitWith cl table [] (input p e).ast 0 = none := by
    change visitWith cl table [] (.lam (.pair p.ast e.ast)) 0 = _
    simp only [visitWith,bind,Masks.Callback.ordinary_close_policy_cannot_supply_the_missing_caller_frame,Option.bind_none]
  have direct : visit table [] (input p e).ast 0 = none := by
    rw [← choosing_the_ordinary_close_recovers_every_original_visit]
    exact failsOrdinary makeLambda
  have raw : ∃ key, ⟨.operation key,[]⟩ ∈ flatten (combined p e).effects := by
    cases c : flatten (dataNode e).effects with
    | nil => exact False.elim (nonempty c)
    | cons q qs =>
      have seen : q ∈ flatten (dataNode e).effects := c ▸ List.mem_cons_self
      obtain ⟨key,rfl⟩ := Masks.Fixed.raw_data_uses_no_visible_or_formal_effect_atom e q seen
      exact ⟨key,List.mem_append_right _ seen⟩
  obtain ⟨key,seen⟩ := raw
  have gaps := an_actual_fixed_piece_is_not_another_parameter (combined p e).effects key [] seen
  have noPort : portDraft table (input p e).ast = none := by
    change (do
      let (nd,st) ← compile table [some rootInput] (.pair p.ast e.ast) (base : Build n)
      let code ← Yulang.I146.C698.Shared.Assembly.close nd st
      return (⟨st.permits,code⟩ : Draft n)) = _
    rw [Masks.Fixed.callback_and_fixed_data_compile_together_in_lexical_order]
    simp only [bind,Option.bind_some,Yulang.I146.C698.Shared.Assembly.close,gaps.1,Option.bind_none]
  have noFormalOnly : Masks.draft table (input p e).ast = none := by
    change (do
      let (nd,st) ← compile table [some rootInput] (.pair p.ast e.ast) (base : Build n)
      let code ← Masks.close nd st
      return (⟨st.permits,code⟩ : Draft n)) = _
    rw [Masks.Fixed.callback_and_fixed_data_compile_together_in_lexical_order]
    simp only [bind,Option.bind_some,Masks.close,gaps.2,Option.bind_none]
  exact ⟨by simp [FamilyReader.draft,FamilyReader.widthDraft,selectedDraft,ordinaryDraft,run,failsOrdinary,direct,noPort],
    noFormalOnly⟩

def extra : Program s n → List (Unit → Option (Draft n))
  | .ground _ => []
  | .family x => [fun _ => Masks.Fixed.draft x.table x.ast]

def read (p : Program s n) : Option (Readback (Port n)) :=
  checkedCandidates ((ProgramReader.candidates p ++ MaskedReader.extra p) ++ extra p)

theorem fixed_fallback_does_not_displace_any_previous_checked_result
    (p : Program s n) (r : Readback (Port n)) (old : MaskedReader.read p = some r) :
    read p = some r := by
  change checkedCandidates (ProgramReader.candidates p ++ MaskedReader.extra p) = some r at old
  simp only [read,MaskedReader.candidates_append _ (extra p),old,Option.orElse]

def Exact (p : Program s n) : Prop :=
  ∃ r : Readback (Port n), read p = some r ∧ ∀ v out, Typed p v out ↔ Published p v r out

theorem previous_certified_models_keep_the_identical_published_readback
    (p : Program s n) (h : MaskedReader.Exact p) : Exact p := by
  obtain ⟨r,ran,models⟩ := h
  exact ⟨r,fixed_fallback_does_not_displace_any_previous_checked_result p r ran,models⟩

theorem a_callback_with_concurrent_raw_data_uses_the_same_checker
    (p : Trace table) (e : Expr table) (nonempty : flatten (dataNode e).effects ≠ []) :
    Exact (Program.family (s := 1) (input p e)) := by
  let prog := Program.family (s := 1) (input p e)
  obtain ⟨old,masked⟩ := fixed_raw_data_keeps_the_prior_drafts_from_claiming_the_pair p e nonempty
  have empty : checkedCandidates (ProgramReader.candidates prog ++ MaskedReader.extra prog) = none := by
    simp only [prog,ProgramReader.candidates,MaskedReader.extra,List.cons_append,List.nil_append,checkedCandidates]
    change (readDraft (FamilyReader.draft table (input p e).ast)).orElse
      (fun _ => (readDraft (Masks.draft table (input p e).ast)).orElse (fun _ => none)) = _
    rw [old,masked]
    rfl
  obtain ⟨r,ran,models⟩ := Masks.Fixed.all_callback_fixed_data_pairs_have_one_exact_actual_readback p e
  refine ⟨r,?_ ,models⟩
  change read prog = some r
  unfold read
  rw [MaskedReader.candidates_append,empty]
  change (Masks.Fixed.readback table (input p e).ast).orElse (fun _ => none) = some r
  rw [ran]
  rfl

end Yulang.I146.C703.FixedReader
