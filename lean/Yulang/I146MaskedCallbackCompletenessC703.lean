import Yulang.I146MaskedCallbackActualBuildC703

/-! Any original typing of a finite trace yields an instantiation of
the actual masked draft. Separate latent heads and the intersection
of the argument heads are necessary for this same derivation. -/
namespace Yulang.I146.C703.Masks.Callback

open Core.PresenceGeneration (Comp CompTerm TyTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I145.C697.Emitter (join_empty_right)
open Yulang.I146.C698.Shared (decode)
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C698.Shared.IR (RowIR flatten)
open Yulang.I146.C701.Callback (callAt)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff)
open Common (Row rowEmpty rowLe rowLe_refl subtype_refl subtype_trans)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

def sourceEnv (v : Fin n → Common.Ty) (f : Computation) (ρ : Results) (tail : Row) :
    Port n → Computation
  | .argument => f
  | .site j => ρ j
  | .center j => (v j,rowEmpty)
  | .tail => (.bottom,tail)

theorem sourceEnv_restores_the_actual_centers
    (v : Fin n → Common.Ty) (f : Computation) (ρ : Results) (tail : Row) :
    Centers v (sourceEnv v f ρ tail) := fun _ => rfl

theorem interpreted_value_is_not_affected_by_the_separate_masks
    (p : Trace table) (j s : Nat) (env : Port n → Computation) :
    (p.node j).value.eval Common.model (decode s env) =
      p.value (fun k => (env (.site k)).1) j := by
  induction p generalizing j with
  | leaf _ _ _ _ _ _ => rfl
  | pair l r L R =>
    change Common.pair ((l.node j).value.eval Common.model (decode s env))
      ((r.node (j+l.count)).value.eval Common.model (decode s env)) = _
    rw [L,R]
    rfl

theorem interpreted_residual_uses_each_leaves_own_declared_key
    (p : Trace table) (j s : Nat) (env : Port n → Computation) :
    (p.node j).effects.eval s env = p.residual (env .argument).2 (fun k => env (.site k)) j := by
  induction p generalizing j with
  | leaf op ref found perm allowed b =>
    change Common.rowJoin (CommonSignedRows.commonResidual [ref.declaration]
      (Common.rowJoin (env .argument).2 (env (.site j)).2)) (Common.rowJoin rowEmpty rowEmpty) = _
    rw [join_empty_right rowEmpty,join_empty_right]
    rfl
  | pair l r L R =>
    change Common.rowJoin ((l.node j).effects.eval s env) ((r.node (j+l.count)).effects.eval s env) = _
    rw [L,R]
    rfl

theorem every_original_call_can_weaken_its_own_latent_row
    (p : Trace table) (v : Fin n → Common.Ty) (f : Computation) (ρ : Results) (j : Nat)
    (calls : Obligations p f ρ j) :
    let tail := p.residual f.2 ρ j
    let env := sourceEnv v f ρ tail
    rowLe f.2 (allowedRow (p.entries j) env .argument) ∧
      ∀ k, j ≤ k → k < j+p.count →
        Common.Subtype f.1 ((requirement (p.entries j) (callAt k)).eval Common.model (decode 1 env)) := by
  let tail := p.residual f.2 ρ j
  let env := sourceEnv v f ρ tail
  have actualEntries : collect (flatten (p.node j).effects) = some (p.entries j) := by
    rw [the_actual_ir_flattens_with_its_per_leaf_masks,collecting_any_finite_formal_piece_list_recovers_its_masks]
  have res : rowLe ((p.node j).effects.eval 1 env) tail := by
    rw [interpreted_residual_uses_each_leaves_own_declared_key]
    exact rowLe_refl _
  have only := (actual_named_row_ir_has_no_extra_head_or_tail_condition _ _ actualEntries 1 env tail).mp res
  have arg := (used_ports_are_exactly_the_root_and_allocated_sites p j (.argument : Port n)).mpr (.inl rfl)
  refine ⟨only .argument arg,fun k lo hi => ?_⟩
  have used := (used_ports_are_exactly_the_root_and_allocated_sites p j (Port.site (n := n) k)).mpr
    (.inr ⟨k,lo,hi,rfl⟩)
  have allow : rowLe (ρ k).2 (allowedRow (p.entries j) env (.site k)) := only _ used
  change Common.Subtype f.1
    (Comp.arrow Common.model unitInput ((ρ k).1,(headRow (p.entries j) (.site k)).eval Common.model (decode 1 env)))
  rw [evaluation_of_separate_heads]
  exact subtype_trans (calls k lo hi)
    (((arrow_le unitInput (ρ k) unitInput ((ρ k).1,allowedRow (p.entries j) env (.site k)) rowEmpty rowEmpty).mpr
       ⟨comp_refl _,⟨subtype_refl _,allow⟩,rowLe_refl _⟩).1)

theorem intersections_accept_every_original_call
    (xs : List (Entry (Port n))) (env : Port n → Computation)
    (f : Common.Ty) (c : Yulang.I146.C698.Shared.Assembly.Value n) (s : Nat) (cs : List (Call n))
    (seed : Common.Subtype f (c.eval Common.model (decode s env)))
    (all : ∀ a ∈ cs, Common.Subtype f ((requirement xs a).eval Common.model (decode s env))) :
    Common.Subtype f ((cs.foldl (fun old a => .inter old (requirement xs a)) c).eval Common.model (decode s env)) := by
  induction cs generalizing c with
  | nil => exact seed
  | cons a lists ih =>
    apply ih (.inter c (requirement xs a))
    · exact (inter_upper_iff _ _ _).mpr ⟨seed,all a List.mem_cons_self⟩
    · exact fun x mem => all x (List.mem_cons_of_mem _ mem)

theorem original_callback_body_yields_a_public_code_below_every_original_result
    (p : Trace table) (v : Fin n → Common.Ty) (out : Computation)
    (typed : Typed (Program.family (s := 1) p.input) v out) :
    ∃ env : Port n → Computation, Centers v env ∧
      Comp.le Common.model ((outputCode p).eval Common.model (decode 1 env)) out := by
  change Typing (SymbolicTyping.semantics table v) [] (.lam p.ast.embed) out at typed
  obtain ⟨f,body,inside,outer⟩ := (Typing.lam_iff _ _ _ _).mp typed
  obtain ⟨ρ,calls,lower⟩ := (source_body_models p v f 0 body).mp inside
  let tail := p.residual f.2 ρ 0
  let env := sourceEnv v f ρ tail
  have weakened := every_original_call_can_weaken_its_own_latent_row p v f ρ 0 calls
  let xs := p.entries 0
  let rest : List (Call n) := (List.range' 1 (p.count-1)).map callAt
  let required := (rest.foldl (fun old a => .inter old (requirement xs a))
    (requirement xs (callAt 0))).eval Common.model (decode 1 env)
  have pos := count_positive p
  have all : Common.Subtype f.1 required := by
    apply intersections_accept_every_original_call xs env f.1 _ 1 rest
    · exact weakened.2 0 (Nat.le_refl _) (Nat.zero_add _ ▸ pos)
    · intro a mem
      obtain ⟨site,atSite,rfl⟩ := List.mem_map.mp mem
      obtain ⟨lo,hi⟩ := List.mem_range'_1.mp atSite
      exact weakened.2 site (by omega) (by simp only [Nat.zero_add]; omega)
  have output := interpreted_value_is_not_affected_by_the_separate_masks p 0 1 env
  have shown : (outputCode p).eval Common.model (decode 1 env) =
      fnValue (required,allowedRow xs env .argument) (result p f.2 ρ 0) rowEmpty := by
    change fnValue (required,(headRow xs .argument).eval Common.model (decode 1 env))
      ((p.node 0).value.eval Common.model (decode 1 env),tail) rowEmpty = _
    rw [evaluation_of_separate_heads,output]
    rfl
  refine ⟨env,sourceEnv_restores_the_actual_centers _ _ _ _,le_trans _ _ _ ?_ outer⟩
  rw [shown]
  exact (arrow_le _ _ _ _ _ _).mpr ⟨⟨all,weakened.1⟩,lower,rowLe_refl _⟩

end Yulang.I146.C703.Masks.Callback
