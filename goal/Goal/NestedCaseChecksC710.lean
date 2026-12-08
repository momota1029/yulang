import Goal.SearchChecksC709

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Yulang.Goal.NestedCaseChecksC710

def env : Env := ⟨[],[]⟩
def program : Expr := .lam (.letE (.app (.lam (.var 0)) (.var 0))
  (.record [
    (0,.field (.field (.var 0) 0) 2),
    (1,.field (.field (.var 0) 0) 3),
    (2,.field (.field (.var 0) 1) 4)]))

abbrev scheme : Scheme :=
  ⟨13,[.subtype (.arrow (.param 2) (.param 2)) (.arrow (.param 0) (.param 1)),
       .subtype (.param 5) (.record (.cons 2 (.param 4) .nil)),
       .subtype (.param 1) (.record (.cons 0 (.param 5) .nil)),
       .subtype (.param 8) (.record (.cons 3 (.param 7) .nil)),
       .subtype (.param 1) (.record (.cons 0 (.param 8) .nil)),
       .subtype (.param 11) (.record (.cons 4 (.param 10) .nil)),
       .subtype (.param 1) (.record (.cons 1 (.param 11) .nil))],
    .arrow (.param 0) (.record (.cons 0 (.param 4) (.cons 1 (.param 7) (.cons 2 (.param 10) .nil))))⟩

def raw : Lexical.Packet 13 := ⟨scheme.body,scheme.bounds,[]⟩

theorem actual_packet :
    MixedMono.emit (n := 13) env (MixedMono.bank env program) [] 0 program = some raw := rfl

abbrev subFirst : MonoTy := .record (.cons 2 .unit (.cons 3 .unit .nil))
abbrev subSecond : MonoTy := .record (.cons 4 .unit .nil)
abbrev whole : MonoTy := .record (.cons 0 subFirst (.cons 1 subSecond .nil))
abbrev outputs : MonoTy := .record (.cons 0 .unit (.cons 1 .unit (.cons 2 .unit .nil)))
abbrev resultType : MonoTy := Ty.arrow (PolarView.demandView whole) outputs

def pieces (i : Fin 13) : MonoTy :=
  if i.val < 3 then whole
  else if i.val == 5 || i.val == 8 then subFirst
  else if i.val == 11 then subSecond
  else .unit

def witness : Lexical.Assignment 13 := fun
  | .producer,i => pieces i
  | .demand,i => PolarView.demandView (pieces i)

theorem finite_model : scheme.Instance resultType :=
  LexicalWitness.checked_instance scheme witness
    (fun i => PolarView.demandView_guarantees (pieces i)) rfl

theorem original_type : Typing env program resultType := by
  obtain ⟨a,coherent,bounds,same⟩ := finite_model
  have here := MixedMono.emit_sound env (MixedMono.bank env program) a coherent program [] [] _ 0 raw
    .base actual_packet (fun c h => by cases c <;> exact bounds _ h) (by simp [raw])
  change raw.body.subst a = resultType at same
  rw [same] at here
  exact here

def oldChecks : Bool :=
  (LexicalWitness.proposals scheme).any (LexicalWitness.verifies scheme) ||
    LexicalWitness.verifies scheme (LexicalWitness.combinedProjectionProposal scheme) ||
    LexicalWitness.checksMixed scheme

#guard !oldChecks
#guard LexicalWitness.checksNested scheme
local instance {α : Type} [DecidableEq α] : DecidableEq (Bound α) :=
  fun a b => match a,b with
  | .subtype p q,.subtype r s => decidable_of_iff (p = r ∧ q = s) (by simp)
  | .accepts p q,.accepts r s => decidable_of_iff (p = r ∧ q = s) (by simp)
  | .subtype _ _,.accepts _ _ => isFalse (by intro no; cases no)
  | .accepts _ _,.subtype _ _ => isFalse (by intro no; cases no)

def samePacket (returned : Scheme) : Bool :=
  if h : returned.parameters = scheme.parameters then
    decide ((h ▸ returned.body) = scheme.body) && decide ((h ▸ returned.bounds) = scheme.bounds)
  else false

#guard match Impl.infer env program with
  | .ok returned => samePacket returned
  | _ => false

/-- The witness rule does not modify the public instance relation. In
particular, any actual return of the whole packet covers the known type. -/
theorem actual_nested_result_covers (returned : Impl.infer env program = .ok scheme)
    (target : MonoTy) (typed : Typing env program target) :
    ∃ u, scheme.Instance u ∧ Subtype u target :=
  ApplyPrincipal.returned_is_principal env program scheme returned target typed

def withCycle : List (Bound (Fin 3)) :=
  [.subtype (.param 0) (.record (.cons 4 (.param 1) .nil)),
   .subtype (.param 0) (.record (.cons 4 (.param 2) .nil)),
   .subtype (.param 1) (.record (.cons 4 (.param 0) .nil))]

-- Skipping this choice does not prove the bounds contradictory.
#guard (ProjectionGraph.propose withCycle (fun _ => .any)).isNone

#print axioms actual_packet
#print axioms finite_model
#print axioms original_type
#print axioms actual_nested_result_covers
end Yulang.Goal.NestedCaseChecksC710
