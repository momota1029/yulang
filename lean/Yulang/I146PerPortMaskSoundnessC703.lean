import Yulang.I146PerPortMaskReadbackC703
import Yulang.I146StructuralPortInvariantsC698

/-! Soundness of the structural masked fallback for all programs it
actually reads, not just a callback test grammar. The body receives
only the ordinary compiler's own declared calls, now instantiated
with their separately computed permitted heads. -/
namespace Yulang.I146.C703.Masks

open Core.PresenceGeneration (Comp CompTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter (Table)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I145.C696.Readback (codeSlots typeSlots code_eval_agrees)
open Yulang.I145.C697.Clamp (upper_left upper_right)
open Yulang.I145.C697.Tail (allHandled)
open Yulang.I144.C693.GenericFamily (semantics fromFamily)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I146.C698.Shared (Name decode Readback checked checked_contract extend_eval)
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C698.Shared.IR (flatten)
open Common (Row rowJoin rowLe rowEmpty subtype_trans subtype_refl rowLe_refl)

def allowedRow (xs : List (Entry (Port n))) (env : Port n → Computation) (p : Port n) : Row :=
  rowJoin (allHandled (heads xs p)) (env .tail).2

theorem evaluation_of_separate_heads (xs : List (Entry (Port n))) (s : Nat)
    (env : Port n → Computation) (p : Port n) :
    (headRow xs p).eval Common.model (decode s env) = allowedRow xs env p :=
  extend_eval _ _ _ _

def assign (xs : List (Entry (Port n))) (env : Port n → Computation) (domain : Common.Ty) :
    Port n → Computation
  | .argument => (domain,allowedRow xs env .argument)
  | .site j => ((env (.site j)).1,allowedRow xs env (.site j))
  | p => env p

theorem stored_payload_does_not_gain_access_to_the_argument_or_sites
    (xs : List (Entry (Port n))) (c : CompTerm (Name (Port n))) (s : Nat)
    (env : Port n → Computation) (d : Common.Ty)
    (allowed : (codeSlots c).all allowedInDomain = true) :
    c.eval Common.model (decode s (assign xs env d)) = c.eval Common.model (decode s env) := by
  apply code_eval_agrees
  intro a mem
  have flag := List.all_eq_true.mp allowed a mem
  cases a with
  | operation _ => rfl
  | visible _ => cases flag
  | param p => cases p <;> first | rfl | cases flag

theorem first_order_result_keeps_its_chosen_values
    (xs : List (Entry (Port n))) (t : Value n) (s : Nat)
    (env : Port n → Computation) (d : Common.Ty) (first : FirstOrder t)
    (allowed : (typeSlots t).all allowedInResult = true) :
    t.eval Common.model (decode s (assign xs env d)) = t.eval Common.model (decode s env) := by
  apply first_order_eval first
  intro a mem
  have flag := List.all_eq_true.mp allowed a mem
  cases a with
  | operation _ | visible _ => rfl
  | param p => cases p <;> first | rfl | cases flag

def requirement (xs : List (Entry (Port n))) (c : Call n) : Value n :=
  callRequirement (headRow xs (.site c.site)) c

theorem folded_masked_arrows_are_below_each_actual_call
    (xs : List (Entry (Port n))) (s : Nat) (env : Port n → Computation) (cs : List (Call n)) (a : Value n) :
    let t := (cs.foldl (fun old c => .inter old (requirement xs c)) a).eval Common.model (decode s env)
    Common.Subtype t (a.eval Common.model (decode s env)) ∧
      ∀ c ∈ cs, Common.Subtype t ((requirement xs c).eval Common.model (decode s env)) := by
  induction cs generalizing a with
  | nil => exact ⟨subtype_refl _,fun _ no => False.elim (List.not_mem_nil no)⟩
  | cons c cs ih =>
    have got := ih (.inter a (requirement xs c))
    exact ⟨subtype_trans got.1 (upper_left _ _),fun call found =>
      (List.mem_cons.mp found).elim
        (fun h => h.symm ▸ subtype_trans got.1 (upper_right _ _)) (got.2 call)⟩

theorem real_masked_close_is_sound_for_every_input_valuation
    (table : Table n) (t : Resolved s) (v : Fin n → Common.Ty)
    (env : Port n → Computation) (centers : Centers v env) (node : Node n) (st : Build n)
    (built : compile table [some rootInput] t base = some (node,st))
    (order : FirstOrder node.value) (doms : Domains st) (code : CompTerm (Name (Port n)))
    (closed : close node st = some code) :
    Typing (semantics (fromFamily table) v) [] (.lam t.embed) (code.eval Common.model (decode s env)) := by
  unfold close at closed
  cases found : collect (flatten node.effects) with
  | none => simp [found] at closed
  | some xs =>
    simp only [found,bind,Option.bind_some] at closed
    split at closed
    · rename_i accepted
      have flags := Bool.and_eq_true_iff.mp accepted
      cases cs : st.calls with
      | nil => simp [cs] at closed
      | cons first more =>
        simp only [cs] at closed
        obtain rfl := Option.some.inj closed.symm
        let domain := (more.foldl (fun old c => .inter old (requirement xs c))
          (requirement xs first)).eval Common.model (decode s env)
        let d : Computation := (domain,allowedRow xs env .argument)
        let actual := assign xs env domain
        have ctx : Ctx (s := s) actual [some rootInput] [.mono d] :=
          ctx_cons (fun _ _ no => by simp at no)
        have checks : Checks s actual st := by
          intro c mem
          have fit := folded_masked_arrows_are_below_each_actual_call xs s env more (requirement xs first)
          have eligible := List.mem_cons.mp (cs ▸ mem)
          have obligation : Common.Subtype domain ((requirement xs c).eval Common.model (decode s env)) :=
            eligible.elim (fun eq => eq.symm ▸ fit.1) (fit.2 c)
          have payload := stored_payload_does_not_gain_access_to_the_argument_or_sites xs c.input s env domain (doms c mem)
          change Common.Subtype domain (Comp.arrow Common.model (c.input.eval Common.model (decode s actual))
            ((env (.site c.site)).1,allowedRow xs env (.site c.site)))
          rw [payload,← evaluation_of_separate_heads xs s env (.site c.site)]
          exact obligation
        have body := (actual_compiler_checks_type table t v actual centers _ _ ctx _ _ _ built).2 checks
        have value := first_order_result_keeps_its_chosen_values xs node.value s env domain order flags.2
        have effect : rowLe (node.effects.eval s actual) (env .tail).2 := by
          apply (actual_named_row_ir_has_no_extra_head_or_tail_condition _ xs found s actual (env .tail).2).mpr
          intro port present
          have supported := same_ports_members flags.1 port present
          simp only [ports,List.mem_cons,List.mem_map] at supported
          rcases supported with rfl | ⟨c,_,rfl⟩ <;> exact rowLe_refl _
        have expected : (permittedCode xs first more node.value).eval Common.model (decode s env) =
            fnValue d (node.value.eval Common.model (decode s env),(env .tail).2) rowEmpty := by
          change fnValue (domain,(headRow xs .argument).eval Common.model (decode s env))
            (node.value.eval Common.model (decode s env),(env .tail).2) rowEmpty = _
          rw [evaluation_of_separate_heads]
        rw [expected]
        refine Typing.lam body ((arrow_le _ _ _ _ _ _).mpr ?_)
        exact ⟨comp_refl _,⟨value ▸ subtype_refl _,effect⟩,rowLe_refl _⟩
    · cases closed

theorem actual_masked_draft_is_sound
    (table : Table n) (t : Resolved s) (d : Draft n) (raised : draft table t = some d)
    (v : Fin n → Common.Ty) (env : Port n → Computation) (centers : Centers v env) :
    Typing (semantics (fromFamily table) v) [] t.embed (d.code.eval Common.model (decode s env)) := by
  cases t with
  | lam body =>
    simp only [draft,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq] at raised
    obtain ⟨q,bs,built,c,cs,rfl⟩ := raised
    have data := compiler_supplies_structural_invariants table body [some rootInput]
      (first_cons (.var _) (fun _ no => by cases no)) base bs q (fun _ no => by cases no) built
    exact real_masked_close_is_sound_for_every_input_valuation table body v env centers q bs built data.1 data.2 c cs
  | _ => cases raised

theorem structural_masked_readback_has_no_spurious_models
    (table : Table n) (t : Resolved s) (d : Draft n) (raised : draft table t = some d)
    (r : Readback (Port n)) (found : checked d.allowed d.code = some r)
    (v : Fin n → Common.Ty) (env : Port n → Computation) (centers : Centers v env)
    (out : Computation) (shown : r.Up s env out) :
    Typing (semantics (fromFamily table) v) [] t.embed out :=
  Yulang.I143.C687.Subsumption.typing (actual_masked_draft_is_sound table t d raised v env centers)
    (((checked_contract _ _ r found).2.2 s env out).mp shown)

end Yulang.I146.C703.Masks
