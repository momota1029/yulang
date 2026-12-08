import Yulang.I146FixedDataCallbackBuildC703

/-! Ordinary typing and actual shared checking agree for a finite
callback trace paired with arbitrary closed symbolic data.
An unrelated raw head is retained on the result side, not retyped
as permission to capture every weight of that declaration. -/
namespace Yulang.I146.C703.Masks.Fixed

open Core.PresenceGeneration (Comp CompTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I144.C690.FamilySemantics (productComp le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I145.C696.Readback (codeSlots rowSlots)
open Yulang.I146.C698.Shared (Name Readback checked checked_contract decode)
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C698.Shared.IR (flatten renderPieces render_pieces_exact flatten_exact)
open Yulang.I146.C700.ReadbackTotal (checked_total_given_surface)
open Yulang.I146.C701.FamilyData (Expr)
open Yulang.I146.C701.Callback (callAt)
open Yulang.I146.C703.Masks.Callback (Trace result Obligations Results sourceEnv)
open Common (Row rowEmpty rowJoin rowLe_refl)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

theorem rendered_data_row_is_the_original_raw_row
    (e : Expr table) (v : Fin n → Common.Ty) (env : Port n → Computation) (fits : Centers v env)
    (fixed : RowTerm (Name (Port n))) (ran : renderPieces (flatten (dataNode e).effects) = some fixed) :
    fixed.eval Common.model (decode 1 env) = (e.model v).2 := by
  rw [render_pieces_exact 1 env _ fixed ran,flatten_exact]
  exact congrArg Prod.snd (closed_data_compilation_has_exact_centered_values_and_raw_rows e v env fits)

theorem original_typing_of_pair_yields_a_public_assignment
    (p : Trace table) (e : Expr table) (fixed : RowTerm (Name (Port n)))
    (rendered : renderPieces (flatten (dataNode e).effects) = some fixed)
    (v : Fin n → Common.Ty) (out : Computation)
    (typed : Typed (Program.family (s := 1) (input p e)) v out) :
    ∃ env : Port n → Computation, Centers v env ∧
      Comp.le Common.model ((pairDraft p e fixed).code.eval Common.model (decode 1 env)) out := by
  let sigs := SymbolicTyping.semantics table v
  change Typing sigs [] (.lam (.pair p.ast.embed e.ast.embed)) out at typed
  obtain ⟨f,bOut,run,overall⟩ := (Typing.lam_iff _ _ _ _).mp typed
  obtain ⟨lhs,rhs,left,right,pair⟩ := (Typing.pair_iff _ _ _ _ _).mp run
  obtain ⟨rho,needs,lBound⟩ := (Callback.source_body_models p v f 0 lhs).mp left
  have rBound := (closed_data_typing_is_independent_of_the_captured_caller e v [.mono f] rhs).mp right
  have pairBound : Comp.le Common.model (productComp (result p f.2 rho 0) (e.model v)) bOut :=
    le_trans _ (productComp lhs rhs) _
      ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨lBound.1,rBound.1⟩,
        Yulang.I145.C697.ActionScope.join_down lBound.2 rBound.2⟩ pair
  let env := sourceEnv v f rho (p.residual f.2 rho 0)
  have fits := Callback.sourceEnv_restores_the_actual_centers v f rho (p.residual f.2 rho 0)
  have weaken := Callback.every_original_call_can_weaken_its_own_latent_row p v f rho 0 needs
  let xs := p.entries 0
  let ys : List (Call n) := (List.range' 1 (p.count-1)).map callAt
  let domain := (ys.foldl (fun old a => .inter old (requirement xs a))
    (requirement xs (callAt 0))).eval Common.model (decode 1 env)
  have valueBound : Common.Subtype f.1 domain := by
    apply Callback.intersections_accept_every_original_call xs env f.1 _ 1 ys
    · exact weaken.2 0 (Nat.le_refl _) (Nat.zero_add _ ▸ Callback.count_positive p)
    · intro a mem
      obtain ⟨site,atSite,rfl⟩ := List.mem_map.mp mem
      obtain ⟨lo,hi⟩ := List.mem_range'_1.mp atSite
      have pos := Callback.count_positive p
      exact weaken.2 site (by omega) (by omega)
  have fixedExact := rendered_data_row_is_the_original_raw_row e v env fits fixed rendered
  have oldValue := Callback.interpreted_value_is_not_affected_by_the_separate_masks p 0 1 env
  have dataValue := congrArg Prod.fst (closed_data_compilation_has_exact_centered_values_and_raw_rows e v env fits)
  have semantics : (pairDraft p e fixed).code.eval Common.model (decode 1 env) =
      fnValue (domain,allowedRow xs env .argument) (productComp (result p f.2 rho 0) (e.model v)) rowEmpty := by
    change fnValue (domain,(headRow xs .argument).eval Common.model (decode 1 env))
      (Common.pair ((p.node 0).value.eval Common.model (decode 1 env)) ((dataNode e).eval 1 env).1,
        rowJoin (fixed.eval Common.model (decode 1 env)) (p.residual f.2 rho 0)) rowEmpty = _
    rw [evaluation_of_separate_heads,oldValue,dataValue,fixedExact]
    have comm := funext (fun k => propext (or_comm :
      (e.model v).2 k ∨ p.residual f.2 rho 0 k ↔ _))
    change rowJoin (e.model v).2 (p.residual f.2 rho 0) =
      rowJoin (p.residual f.2 rho 0) (e.model v).2 at comm
    rw [comm]
    rfl
  refine ⟨env,fits,le_trans _ _ _ ?_ overall⟩
  rw [semantics]
  exact (arrow_le _ _ _ _ _ _).mpr ⟨⟨valueBound,weaken.1⟩,pairBound,rowLe_refl _⟩

theorem paired_callback_draft_passes_the_same_public_checker
    (p : Trace table) (e : Expr table) (fixed : RowTerm (Name (Port n)))
    (rendered : renderPieces (flatten (dataNode e).effects) = some fixed) :
    ∃ r : Readback (Port n), checked (pairDraft p e fixed).allowed (pairDraft p e fixed).code = some r := by
  have domain := Callback.folded_called_requirements_are_existing_and_permitted p 0 (List.range' 1 (p.count-1)) _
    (Callback.each_called_requirement_is_existing_and_permitted p 0 0)
  have cb := Callback.masked_result_uses_existing_types_and_no_visible_value_names p 0
  have data := closed_data_value_can_be_printed_without_any_visible_head e p.keysReverse
  apply checked_total_given_surface _ _ (.arrow _ _ domain.1 (.pair cb.1 data.1))
  have fixedPerm : Callback.HasPermission p.keysReverse (rowSlots fixed) :=
    fun key seen => False.elim
      (raw_render_does_not_authorize_any_visible_head _ (raw_data_uses_no_visible_or_formal_effect_atom e)
        fixed rendered key seen)
  exact Callback.permits_append
    (Callback.permits_append
      (Callback.permits_append
        (Callback.permits_append domain.2 (Callback.separate_explicit_heads_are_all_allowed p 0 .argument))
        (Callback.permits_append cb.2 data.2))
      (Callback.permits_append fixedPerm (Callback.no_visible_name_in_tail p.keysReverse)))
    (fun _ impossible => by cases impossible)

def readback (table : List (SymbolicCenter.Ref n)) (term : Yulang.I141.C675.Resolved s) :
    Option (Readback (Port n)) := do
  let d ← draft table term
  checked d.allowed d.code

theorem all_callback_fixed_data_pairs_have_one_exact_actual_readback (p : Trace table) (e : Expr table) :
    ∃ r : Readback (Port n), readback table (input p e).ast = some r ∧
      ∀ v out, Typed (Program.family (s := 1) (input p e)) v out ↔
        ∃ env, Centers v env ∧ r.Up 1 env out := by
  let ps := flatten (dataNode e).effects
  have noPorts : ∀ q ∈ ps, RealFixed q.atom := by
    intro q mem
    obtain ⟨k,rfl⟩ := raw_data_uses_no_visible_or_formal_effect_atom e q mem
    trivial
  obtain ⟨fixed,found⟩ := rendering_fixed_side_is_total ps noPorts
  have ran := direct_pair_emits_the_fixed_and_formal_draft p e fixed found
  obtain ⟨r,accepted⟩ := paired_callback_draft_passes_the_same_public_checker p e fixed found
  have contract := (checked_contract _ _ _ accepted).2.2
  refine ⟨r,by simpa only [readback,ran,bind,Option.bind_some] using accepted,fun v out => ?_⟩
  constructor
  · intro h
    obtain ⟨env,fit,res⟩ := original_typing_of_pair_yields_a_public_assignment p e fixed found v out h
    exact ⟨env,fit,(contract 1 env out).mpr res⟩
  · rintro ⟨env,fit,res⟩
    change Fin n → Common.Ty at v
    change Typing (SymbolicTyping.semantics table v) [] (input p e).ast.embed out
    rw [← Yulang.I146.C702.Records.same_resolved_declared_signatures]
    exact checked_fixed_and_formal_draft_has_no_spurious_models table (input p e).ast _ ran r accepted v env fit out res

end Yulang.I146.C703.Masks.Fixed
