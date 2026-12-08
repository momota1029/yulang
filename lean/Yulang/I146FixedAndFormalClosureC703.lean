import Yulang.I146SeparatedFixedResidualC703

/-! The real structural close retains fixed rendered effects beside
the shared symbolic tail. The scope and typing contracts are for any
input the masked structural compiler actually constructs. -/
namespace Yulang.I146.C703.Masks.Fixed

open Core.PresenceGeneration (Comp CompTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter (Table)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I145.C696.Readback (typeSlots)
open Yulang.I144.C693.GenericFamily (semantics fromFamily)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I146.C698.Shared (Name decode Readback checked checked_contract)
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C698.Shared.IR (flatten renderPieces render_pieces_exact)
open Common (Row rowJoin rowLe rowEmpty subtype_refl rowLe_refl)

def completeCode (xs : List (Entry (Port n))) (fixed : RowTerm (Name (Port n)))
    (first : Call n) (rest : List (Call n)) (output : Value n) : CompTerm (Name (Port n)) :=
  let domain := rest.foldl (fun old c => .inter old (requirement xs c)) (requirement xs first)
  .pure (.arrow domain (headRow xs .argument) output (.join fixed (.var (.param .tail))))

def close (nd : Node n) (st : Build n) : Option (CompTerm (Name (Port n))) := do
  let parts := partition (flatten nd.effects)
  let fixed ← renderPieces parts.2
  if samePorts (parts.1.map Prod.fst) (ports st) && (typeSlots nd.value).all allowedInResult then
    let first :: rest := st.calls | none
    return completeCode parts.1 fixed first rest nd.value
  else none

def draft (table : Table n) : Resolved s → Option (Draft n)
  | .lam b => do
    let (nd,st) ← compile table [some rootInput] b base
    let code ← close nd st
    return ⟨st.permits,code⟩
  | _ => none

theorem real_fixed_and_formal_close_is_sound
    (table : Table n) (t : Resolved s) (v : Fin n → Common.Ty)
    (env : Port n → Computation) (centers : Centers v env) (node : Node n) (st : Build n)
    (built : compile table [some rootInput] t base = some (node,st))
    (order : FirstOrder node.value) (doms : Domains st) (code : CompTerm (Name (Port n)))
    (closed : close node st = some code) :
    Typing (semantics (fromFamily table) v) [] (.lam t.embed) (code.eval Common.model (decode s env)) := by
  unfold close at closed
  let xs := (partition (flatten node.effects)).1
  cases found : renderPieces (partition (flatten node.effects)).2 with
  | none => simp [found] at closed
  | some fixed =>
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
        have formalEffect : rowLe (rows actual xs) (env .tail).2 := by
          apply (union_of_masked_port_rows_has_the_exact_shared_tail_constraint actual xs (env .tail).2).mpr
          intro port present
          have supported := same_ports_members flags.1 port present
          simp only [ports,List.mem_cons,List.mem_map] at supported
          rcases supported with rfl | ⟨c,_,rfl⟩ <;> exact rowLe_refl _
        have unchanged :
            fixed.eval Common.model (decode s actual) = fixed.eval Common.model (decode s env) := by
          rw [render_pieces_exact s actual _ fixed found,render_pieces_exact s env _ fixed found]
          exact evaluating_fixed_pieces_is_independent_of_parameter_values _
            (the_fixed_side_reads_no_assignment_port _) s actual env
        let output := rowJoin (fixed.eval Common.model (decode s env)) (env .tail).2
        have effect : rowLe (node.effects.eval s actual) output := by
          rw [real_ir_is_exactly_fixed_readback_plus_formal_residual _ fixed found s actual,unchanged]
          intro occ old
          exact old.elim (fun seen => .inr (formalEffect occ seen)) Or.inl
        have expected : (completeCode xs fixed first more node.value).eval Common.model (decode s env) =
            fnValue d (node.value.eval Common.model (decode s env),output) rowEmpty := by
          change fnValue (domain,(headRow xs .argument).eval Common.model (decode s env))
            (node.value.eval Common.model (decode s env),output) rowEmpty = _
          rw [evaluation_of_separate_heads]
        rw [expected]
        refine Typing.lam body ((arrow_le _ _ _ _ _ _).mpr ?_)
        exact ⟨comp_refl _,⟨value ▸ subtype_refl _,effect⟩,rowLe_refl _⟩
    · cases closed

theorem actual_fixed_and_formal_draft_is_sound
    (table : Table n) (t : Resolved s) (d : Draft n) (raised : draft table t = some d)
    (v : Fin n → Common.Ty) (env : Port n → Computation) (centers : Centers v env) :
    Typing (semantics (fromFamily table) v) [] t.embed (d.code.eval Common.model (decode s env)) := by
  cases t with
  | lam body =>
    simp only [draft,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq] at raised
    obtain ⟨q,bs,built,c,cs,rfl⟩ := raised
    have data := compiler_supplies_structural_invariants table body [some rootInput]
      (first_cons (.var _) (fun _ no => by cases no)) base bs q (fun _ no => by cases no) built
    exact real_fixed_and_formal_close_is_sound table body v env centers q bs built data.1 data.2 c cs
  | _ => cases raised

theorem checked_fixed_and_formal_draft_has_no_spurious_models
    (table : Table n) (t : Resolved s) (d : Draft n) (raised : draft table t = some d)
    (r : Readback (Port n)) (found : checked d.allowed d.code = some r)
    (v : Fin n → Common.Ty) (env : Port n → Computation) (centers : Centers v env)
    (out : Computation) (shown : r.Up s env out) :
    Typing (semantics (fromFamily table) v) [] t.embed out :=
  Yulang.I143.C687.Subsumption.typing (actual_fixed_and_formal_draft_is_sound table t d raised v env centers)
    (((checked_contract _ _ r found).2.2 s env out).mp shown)

end Yulang.I146.C703.Masks.Fixed
