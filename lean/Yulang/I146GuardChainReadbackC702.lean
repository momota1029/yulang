import Yulang.I146GuardChainWalkC702
import Yulang.I146RetainedTreeSurfaceC701

/-! Exact readback for all valuations and for each ordinary result in
the finite computed-guard chain. Even concurrent Boolean constraints
are interpreted by one checked scheme, not a finite list of guessed
assignments. -/
namespace Yulang.I146.C702.Guard.Chain

open Core.PresenceGeneration (Comp CompTerm)
open Inference (Base)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C699.Local.GroundScope (valCode ground_row_join)
open Yulang.I146.C700.BoolLedger (root)
open Yulang.I146.C700.SelfDemand (sealedRoot)
open Yulang.I146.C701.TreeModel (site callCode site_surface arg_surface seal_surface_of)
open Yulang.I146.C701.Joint.Computed (booleanClamp)
open Yulang.I146.C701.Covariant (Demands clipped)
open Yulang.I146.C701.Covariant.Data (same_model_if_equal_evaluation)
open Yulang.I146.C701.Signed.Higher (moving moving_evaluates capturedCalls signed_seal_exactly_matches_clamp)
open Yulang.I145.C697.Arrow (fnValue evalRows)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I146.C700.ReadbackTotal
open Common (rowEmpty rowJoin)

def inputsAt (ρ : Port n → Computation) (j : Nat) : List Base → List Computation
  | [] => []
  | _::bs => ρ (.site j) :: inputsAt ρ (j+1) bs

theorem read_values_at_exactly_the_guard_sites (ρ : Port n → Computation) (j : Nat) (bs : List Base) :
    (inputsAt ρ j bs).length = bs.length := by
  induction bs generalizing j <;> simp_all only [inputsAt,List.length_cons] <;> rfl

theorem argument_eval (s : Nat) (ρ : Port n → Computation) (x : Computation)
    (j : Nat) (bs : List Base) :
    valCode s (root ρ x) (returnedArg j bs) = argument (inputsAt ρ j bs) x := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    change (x.1,(joined (callCode (n := n) j).row
        (joined (.var binder) (returnedArg (n := n) (j+1) bs).row)).eval
        Common.model (decode s (root ρ x))) = _
    rw [ground_row_join,ground_row_join]
    have e : ((returnedArg (n := n) (j+1) bs).row).eval _ (decode s (root ρ x)) =
        deliveredRow x.2 (inputsAt ρ (j+1) bs) := congrArg Prod.snd (ih (j+1))
    rw [e]
    change (x.1,rowJoin ((joined (.var binder) (site (n := n) j).row).eval Common.model
        (decode s (root ρ x))) (rowJoin x.2 (deliveredRow x.2 (inputsAt ρ (j+1) bs)))) = _
    rw [ground_row_join]
    rfl

theorem reading_guards_only_for_rows_is_unchanged (ss : List Nat) (ρ : Port n → Computation)
    (j : Nat) (bs : List Base) (x : Computation) :
    argument (inputsAt (narrow ss ρ) j bs) x = argument (inputsAt ρ j bs) x := by
  have G (r : Common.Row) :
      deliveredRow r (inputsAt (narrow ss ρ) j bs) = deliveredRow r (inputsAt ρ j bs) := by
    induction bs generalizing j with
    | nil => rfl
    | cons b bs ih =>
      simp only [inputsAt,deliveredRow,narrow_preserves_the_row,ih]
  exact Prod.ext rfl (G _)

theorem emitted_arguments_match_literal_demands (s : Nat) (ρ : Port n → Computation)
    (ss : List Nat) (j : Nat) (bs : List Base) (licensed : ∀ i ∈ checks j bs, i ∈ ss) :
    capturedCalls s (narrow ss ρ) (issued j bs) = literalDemands bs (inputsAt ρ j bs) := by
  induction bs generalizing j with
  | nil => rfl
  | cons b bs ih =>
    have arg : moving s (narrow ss ρ) (.pure (.base b)) = guardModel b := by
      apply same_model_if_equal_evaluation
      intro x
      rw [moving_evaluates s (narrow ss ρ) _ rfl]
      rfl
    have bound : ss.contains j = true := List.contains_iff_mem.mpr (licensed j List.mem_cons_self)
    change (moving s (narrow ss ρ) (.pure (.base b)),narrow ss ρ (.site j)) ::
      capturedCalls s (narrow ss ρ) (issued (j+1) bs) =
      (guardModel b,booleanClamp (ρ (.site j))) :: literalDemands bs (inputsAt ρ (j+1) bs)
    rw [arg,ih (j+1) (fun i h => licensed i (List.mem_cons_of_mem _ h))]
    simp only [narrow,bound,ite_true]

theorem final_result_is_not_a_guard (ρ : Port n → Computation) (bs : List Base) :
    narrow (checks 0 bs) ρ (.site bs.length) = ρ (.site bs.length) := by
  apply narrow_fixes_nonowners
  intro k hk eq
  obtain rfl := Port.site.inj eq
  have bound := (checks_are_issued (n := n) bs 0 bs.length hk).2
  simp only [Nat.zero_add] at bound; omega

theorem final_demand_has_exact_chain_argument (s : Nat) (ρ : Port n → Computation) (bs : List Base) :
    moving s (narrow (checks 0 bs) ρ) (returnedArg 0 bs) = callArgs (inputsAt ρ 0 bs) := by
  have allowed : Yulang.I146.C701.Signed.permittedValue true (returnedArg (n := n) 0 bs).ty = true := by
    rw [argument_has_root_value]
    rfl
  apply same_model_if_equal_evaluation
  intro x
  rw [moving_evaluates s _ _ allowed,argument_eval,reading_guards_only_for_rows_is_unchanged]
  rfl

theorem compiled_readback_matches_chain_model (s : Nat) (ρ : Port n → Computation) (bs : List Base) :
    valCode s ρ (compiledCode bs) =
      let v := ρ (.site bs.length)
      let d := clipped (allDemands bs (inputsAt ρ 0 bs) v) (ρ .argument)
      fnValue d (evalRows d.2 v) rowEmpty := by
  unfold compiledCode valCode
  rw [simultaneous_narrowing_interprets_any_code]
  change valCode s (narrow (checks 0 bs) ρ) (sealedRoot (allCalls bs) (callCode bs.length)) = _
  rw [signed_seal_exactly_matches_clamp _ _ _ _ (all_chain_arguments_pass_the_polarity_check bs)]
  have demands : capturedCalls s (narrow (checks 0 bs) ρ) (allCalls bs) =
      allDemands bs (inputsAt ρ 0 bs) (ρ (.site bs.length)) := by
    unfold capturedCalls allCalls
    rw [List.map_append]
    change capturedCalls s (narrow (checks 0 bs) ρ) (issued 0 bs) ++
      [(moving s (narrow (checks 0 bs) ρ) (returnedArg 0 bs),
        narrow (checks 0 bs) ρ (.site bs.length))] = _
    rw [emitted_arguments_match_literal_demands _ _ _ _ _ (fun _ h => h),
      final_demand_has_exact_chain_argument,final_result_is_not_a_guard]
    rfl
  rw [demands]
  let x := clipped (allDemands bs (inputsAt ρ 0 bs) (ρ (.site bs.length))) (ρ .argument)
  change fnValue x (valCode s (root (narrow (checks 0 bs) ρ) x) (callCode bs.length)) rowEmpty = _
  apply congrArg (fun v => fnValue x v rowEmpty)
  change ((narrow (checks 0 bs) ρ (.site bs.length)).1,
    (joined (.var binder) (site (n := n) bs.length).row).eval Common.model
        (decode s (root (narrow (checks 0 bs) ρ) x))) = _
  rw [ground_row_join]
  change evalRows x.2 (narrow (checks 0 bs) ρ (.site bs.length)) = _
  rw [final_result_is_not_a_guard]

def chooseValue (gs : List Computation) (out : Computation) (i : Nat) : Computation :=
  match gs,i with
  | [], _ => out
  | x::_,0 => x
  | _::rest,k+1 => chooseValue rest out k

def sky (gs : List Computation) (out seed : Computation) : Port n → Computation
  | .argument => seed
  | .site i => chooseValue gs out i
  | _ => (.bottom,rowEmpty)

theorem last_read_returns_final_out (q : List Computation) (out : Computation) :
    chooseValue q out q.length = out := by
  induction q with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem any_guard_outputs_can_be_assigned (bs : List Base) (gs : List Computation) (ret : Computation)
    (ρ : Port n → Computation) (j : Nat) (len : gs.length = bs.length)
    (agreement : ∀ i : Nat, ρ (.site (j+i)) = chooseValue gs ret i) :
    inputsAt ρ j bs = gs := by
  induction bs generalizing gs j with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp len
    rfl
  | cons b bs ih =>
    cases gs with
    | nil => simp at len
    | cons g gs =>
      rw [inputsAt]
      have e : ρ (.site j) = g := by simpa only [Nat.add_zero,chooseValue] using agreement 0
      rw [e,ih gs (j+1) (Nat.succ.inj len)]
      intro k
      simpa only [chooseValue,show j+(k+1)=j+1+k by omega] using agreement (k+1)

theorem checked_chain_surfaces (bs : List Base) :
    ∃ r : Readback (Port n), checked [] (compiledCode bs) = some r := by
  have P := arg_surface (n := n) .root
  have arg (j : Nat) (bs : List Base) : Existing (returnedArg (n := n) j bs).ty ∧ CodeClear (returnedArg (n := n) j bs) := by
    induction bs generalizing j with
    | nil => exact P
    | cons b bs ih =>
      have A := ih (j+1)
      have B := site_surface (n := n) j
      exact ⟨P.1,⟨P.2.1,clear_joined (clear_joined P.2.2 B.2.2)
        (clear_joined P.2.2 A.2.2)⟩⟩
  have calls (bs : List Base) (j : Nat) (q : Call n) (m : q ∈ issued j bs) :
      Existing q.input.ty ∧ CodeClear q.input := by
    induction bs generalizing j with
    | nil => cases m
    | cons b bs ih =>
      rcases List.mem_cons.mp m with rfl | tail
      · exact arg_surface (.lit b)
      · exact ih _ tail
  have fits (q : Call n) (m : q ∈ allCalls bs) : Existing q.input.ty ∧ CodeClear q.input := by
    rcases List.mem_append.mp m with l|r
    · exact calls _ _ _ l
    · obtain rfl := List.mem_singleton.mp r
      exact arg _ _
  have S := site_surface (n := n) bs.length
  have body : Existing (callCode (n := n) bs.length).ty ∧ CodeClear (callCode bs.length) :=
    ⟨S.1,⟨S.2.1,clear_joined P.2.2 S.2.2⟩⟩
  have H := seal_surface_of (allCalls bs) (callCode bs.length) body fits
  have sat (k : Name (Port n)) : Existing (substitution (checks 0 bs) k).ty ∧
      (∀ d : Nat, .visible d ≠ k) → CodeClear (substitution (checks 0 bs) k) := by
    intro q
    cases k with
    | visible d => exact False.elim (q.2 d rfl)
    | operation _ => exact clear_code_variable q.2
    | param p =>
      cases p with
      | argument | center _ | tail => exact clear_code_variable q.2
      | site j =>
        simp only [substitution]
        split
        · exact ⟨clear_append (clear_code_variable q.2).1 clear_nil,(clear_code_variable q.2).2⟩
        · exact clear_code_variable q.2
  have good (k : Name (Port n)) : Existing (substitution (checks 0 bs) k).ty := by
    cases k with
    | operation _ | visible _ => exact .var _
    | param p =>
      cases p with
      | argument | center _ | tail => exact .var _
      | site j =>
        simp only [substitution]
        split
        · exact .inter (.var _) (.base _)
        · exact .var _
  have E := existing_subst H.1 _ good
  have N := code_clear_subst (rawCode bs) _ H.2 (fun k h => sat k ⟨good k,h⟩)
  exact checked_total_given_surface [] (compiledCode bs) E
    (fun d m => False.elim (clear_code_names (compiledCode bs) N d m))

theorem any_computed_guard_chain_returns_one_exact_checked_scheme (s : Nat) (bs : List Base) :
    ∃ r : Readback (Port n), display (source s bs) = some r ∧
      ∀ out, Declarative (source s bs) out ↔ ∃ ρ, r.Up s ρ out := by
  obtain ⟨r,got⟩ := checked_chain_surfaces (n := n) bs
  have compared := (checked_contract _ _ _ got).2.2
  refine ⟨r,by simpa only [display,actual_draft_of_any_chain,bind,Option.bind_some] using got,?_⟩
  intro out
  rw [chain_lambda_model]
  constructor
  · rintro ⟨gs,v,raw,len,good⟩
    let ρ : Port n → Computation := sky gs v raw
    refine ⟨ρ,(compared s ρ out).mpr ?_⟩
    change Comp.le Common.model (valCode s ρ (compiledCode bs)) out
    rw [compiled_readback_matches_chain_model]
    have vals := any_guard_outputs_can_be_assigned bs gs v ρ 0 len (fun i => by simp [ρ,sky])
    have ret : ρ (.site bs.length) = v := by
      change chooseValue gs v bs.length = v
      rw [← len,last_read_returns_final_out]
    rw [vals,ret]
    exact good
  · rintro ⟨ρ,h⟩
    have ok : Comp.le Common.model (valCode s ρ (compiledCode bs)) out := (compared s ρ out).mp h
    rw [compiled_readback_matches_chain_model] at ok
    exact ⟨inputsAt ρ 0 bs,ρ (.site bs.length),ρ .argument,read_values_at_exactly_the_guard_sites _ _ _,ok⟩

end Yulang.I146.C702.Guard.Chain
