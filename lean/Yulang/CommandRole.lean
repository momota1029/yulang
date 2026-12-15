import Yulang.UnifiedInference
import Yulang.RolesAssoc

/-!
§6.1–3. Y2 YumarkRender passes a command whose nominal parameter, not
the command itself, supplies the second role input. Resolve after the
outer constructor is known. The erased method receives the evaluated
receiver and command. Its dictionary and associated answer are selected
at the call site using both input types.
-/
namespace Yulang.UnifiedInference.CommandRole

open Roles RoleDictionaries
open Directed OperationalTyping InfiniteOperationalCorrespondence
open OperationalCorrespondence (erase)
open RecursiveEffects (Scheme)

def demand (role shell : Nat) (receiver : Term) : Term → Option Goal
  | .app head [key] => if head = shell then some ⟨role, [receiver, key]⟩ else none
  | _ => none

theorem demand_exact (role shell : Nat) (receiver command : Term) (g : Goal) :
    demand role shell receiver command = some g ↔
      ∃ key, command = .app shell [key] ∧ g = ⟨role, [receiver, key]⟩ := by
  cases command with
  | var => simp [demand]
  | app head args =>
    cases args with
    | nil => simp [demand]
    | cons key rest =>
      cases rest with
      | nil =>
        by_cases eq : head = shell
        · subst head
          simp [demand, eq_comm]
        · simp [demand, eq]
      | cons => simp [demand]

/-- The whole command can initially be unknown. Once its shell has
been exposed, specializing the open key commutes with extraction. -/
theorem specialize {role shell : Nat} {receiver command : Term} {g : Goal}
    (opened : demand role shell receiver command = some g) (σ : Subst) :
    demand role shell (receiver.subst σ) (command.subst σ) = some (g.subst σ) := by
  obtain ⟨key, rfl, rfl⟩ := (demand_exact ..).mp opened
  simp [Term.subst, substArgs, demand, Goal.subst]

variable (env : AssocEnv) (roles : RoleDecls) (wf : WellFormed env.cores)
  (role shell label : Nat) (receiver command : Term)

def choose : Option (Plan × Term) :=
  (demand role shell receiver command).bind fun g =>
    match elaborate env.cores wf g with
    | .resolved plan => (assocOf env roles wf g label).map (plan, ·)
    | _ => none

theorem choose_exact (p : Plan) (answer : Term) :
    choose env roles wf role shell label receiver command = some (p, answer) ↔
    ∃ key, command = .app shell [key] ∧
      (∃ d : Dictionary env.cores ⟨role, [receiver, key]⟩, d.erase = p) ∧
      assocOf env roles wf ⟨role, [receiver, key]⟩ label = some answer := by
  unfold choose
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨g, found, rest⟩
    obtain ⟨key, rfl, rfl⟩ := (demand_exact ..).mp found
    refine ⟨key, rfl, ?_⟩
    cases h : elaborate env.cores wf ⟨role, [receiver, key]⟩ with
    | noImpl | ambiguous => simp [h] at rest
    | resolved plan =>
      simp [h] at rest
      obtain ⟨eq, rfl⟩ := rest
      exact ⟨(elaborate_success_iff ..).mp h, eq⟩
  · rintro ⟨key, rfl, tree, out⟩
    refine ⟨⟨role, [receiver, key]⟩, by simp [demand], ?_⟩
    rw [(elaborate_success_iff ..).mpr tree]
    simp [out]

theorem answer_closed (awf : AssocWellFormed env roles)
    (declared : ∃ d, (roles role).assoc label = some d) (key : Term) (p : Plan)
    (tree : Dictionary env.cores ⟨role, [receiver, key]⟩) (plan : tree.erase = p) :
    ∃ answer, choose env roles wf role shell label receiver (.app shell [key]) = some (p, answer) ∧
      ∀ v, 0 < answer.occurrences v → 0 < argsOccurrences v [receiver, key] := by
  obtain ⟨answer, out, varsOk⟩ := assoc_total_closed env roles wf awf _ label
    (tree.resolved wf) declared
  exact ⟨answer, (choose_exact ..).mpr ⟨key, rfl, ⟨tree, plan⟩, out⟩, varsOk⟩

variable {n : Nat} {Key Atom : Type} [DecidableEq Key] {a b c : Shape}
    (target : Expr n Key Atom [] a) (arg : Expr n Key Atom [] b)
    (body : Plan → Expr n Key Atom [.pair a b] c)

def call (p : Plan) : Expr n Key Atom [] c :=
  .letE (.pair target arg) (body p)

def inferCall : Option (Plan × Term × Scheme Key (Fin n) Empty) :=
  match choose env roles wf role shell label receiver command with
  | none => none
  | some (p, answer) => some (p, answer, infer [] (.last (call target arg body p)))

theorem call_exact (p : Plan) (answer : Term) (c : CoreComp n Key) :
    (∃ scheme, inferCall env roles wf role shell label receiver command target arg body =
        some (p, answer, scheme) ∧ Instance scheme Empty.elim c) ↔
      (∃ key, command = .app shell [key] ∧
        (∃ d : Dictionary env.cores ⟨role, [receiver, key]⟩, d.erase = p) ∧
        assocOf env roles wf ⟨role, [receiver, key]⟩ label = some answer) ∧
      CoreTyping [] (erase (call target arg body p)) c := by
  rw [← choose_exact]
  have exactCall : Instance (infer (α := Empty) [] (.last (call target arg body p)))
      Empty.elim c ↔ CoreTyping [] (erase (call target arg body p)) c :=
    infer_exact [] (.last _) Empty.elim c [] (RecursiveEffects.EnvRel.nil _ _ _ _)
  rw [← exactCall]
  unfold inferCall
  cases choose env roles wf role shell label receiver command with
  | none => simp
  | some pair =>
    obtain ⟨plan, out⟩ := pair
    simp
    constructor
    · rintro ⟨_, ⟨rfl, rfl, rfl⟩, inst⟩
      exact ⟨⟨rfl, rfl⟩, inst⟩
    · rintro ⟨⟨rfl, rfl⟩, inst⟩
      exact ⟨_, ⟨rfl, rfl, rfl⟩, inst⟩

theorem call_sound (p : Plan) (answer : Term) (scheme : Scheme Key (Fin n) Empty)
    (result : CoreComp n Key)
    (selected : inferCall env roles wf role shell label receiver command target arg body =
      some (p, answer, scheme))
    (typed : Instance scheme Empty.elim result) :
    (∀ i ∈ p.declarations, i ∈ env.cores) ∧
    ∀ depth, SafePrefix result depth (eval Env.nil (call target arg body p)) := by
  have ok := (call_exact env roles wf role shell label receiver command target arg body p answer result).mp
    ⟨scheme, selected, typed⟩
  obtain ⟨⟨key, _, ⟨tree, hp⟩, _⟩, core⟩ := ok
  refine ⟨hp ▸ tree.all_visible, fun depth => ?_⟩
  have inst : Instance (infer (α := Empty) [] (.last (call target arg body p))) Empty.elim result :=
    (infer_exact [] (.last (call target arg body p)) Empty.elim result []
      (RecursiveEffects.EnvRel.nil _ _ _ _)).mpr core
  exact sound (α := Empty) [] (.last (call target arg body p)) Empty.elim result Env.nil depth inst
    ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, Environment.nil⟩

open Roles.AssocExamples Roles.Examples in
#guard decide ((choose (singletonEnv strImpl) requiredRoles str_paterson 2 9 0 str
  (.app 9 [int])).map Prod.snd = some char)

open Roles.AssocExamples Roles.Examples in
#guard (choose (singletonEnv strImpl) requiredRoles str_paterson 2 9 0 str
  (.app 10 [int])).isNone

open Roles.AssocExamples Roles.Examples in
#guard (choose (singletonEnv strImpl) requiredRoles str_paterson 2 9 0 str
  (.app 9 [str])).isNone

end Yulang.UnifiedInference.CommandRole
