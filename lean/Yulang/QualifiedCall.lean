import Yulang.QualifiedExecution
import Yulang.RecursiveStream

/-! One open client is instantiated at two sites with different
visibility. The same head can be implemented by a pure method or by one
whose latent effect is observable. Both together must be ambiguous. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Call

open DictionaryParameters
open RecursiveExecution.Stream (decls protocol api atom)
open InfiniteOperationalCorrespondence (CoreComp Model)
open OperationalTyping (Env Expr)
open OperationPackets (compile_exact Related erase)
open InfiniteRowHygiene (emptyRow)
open Roles.Examples (int display)
open Inference (Comp)

def rule (b : Bool) : Roles.Impl := ⟨0, [int], [], b.toNat⟩
def entry (b : Bool) : Roles.AssocImpl := ⟨rule b, [(0, int)], by decide⟩
def library : Roles.AssocEnv :=
  ⟨[entry false, entry true], by
    intro i m j n _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m n
    rcases m with rfl | rfl <;> rcases n with rfl | rfl <;> rfl⟩

def result (b : Bool) : CoreComp 1 Nat :=
  (.base .int, if b then (RecursiveRows.algebra 1 Nat).head 7 else emptyRow)

def signature (b : Bool) : CoreComp 1 Nat :=
  (.arrow atom.1 emptyRow atom.1 (result b).2, emptyRow)

def db : Decls 1 Nat Nat where
  core := { decls with roles := { decls.roles with
    roles := fun _ => {
      arity := 1
      assoc := fun k => if k = 0 then some none else none
      defaultsScoped := by intro k rhs h; split at h <;> simp_all } } }
  library := library
  decreasing := by
    intro i m
    simp [library, Roles.AssocEnv.cores] at m
    rcases m with rfl | rfl <;> simp [Roles.Impl.WellFormed, entry, rule]
  layout _ := .arrow .atom .atom
  meaning _ := .base .int
  effects i _ _ := (result (i.key == 1)).2
  body i := some (.finish (.last (.lam .atom
    (if i.key = 1 then .request 7 (.var 0) else .var 0))))

theorem valid : ValidDecls db := by
  refine ⟨⟨fun _ h => (by cases h), fun _ => ⟨none, rfl⟩⟩, ?_⟩
  intro i m
  change i ∈ [entry false, entry true] at m
  simp at m
  rcases m with rfl | rfl <;>
    simp [Roles.AssocHeadVars, Roles.AssocDeclared, Roles.AssocComplete, entry, rule, db, int,
      Roles.Term.occurrences, Roles.argsOccurrences]

def caller (b : Bool) : Assignment 1 Nat Empty where
  outer := Empty.elim
  nominal _ := int
  visible i := i.key == b.toNat
  output _ := int
  row _ := (result b).2

def src : Source 1 Nat Nat :=
  ⟨[display (.var 0)], .finish (.last (.app (.var 0) (.lit 9)))⟩

def compiled : Artifact db [] Empty := (infer db protocol [] [] src).get (by decide +kernel)

theorem inferred : infer db protocol [] [] src = some compiled := by rfl

private theorem refl (x : CoreComp 1 Nat) : Comp.le (Model 1 Nat) x x :=
  ⟨.refl _, fun _ => id⟩

private def method (b : Bool) : Expr 1 Nat Nat [] (.arrow .atom .atom) :=
  .lam (.pure .atom) (if b then .request 7 (.var .here) else .var .here)

private theorem body_solution (b : Bool) (ρ : Slots Empty → CoreComp 1 Nat) :
    UnifiedInference.Instance (OperationPackets.compile (liftProtocol protocol) []
      (.last (method b))) ρ (signature b) := by
  apply (compile_exact _ _ _ _ _ [] (RecursiveEffects.EnvRel.nil _ _ _ _)).mpr
  change OperationPackets.Typing api [] (erase api.describe (method b)) (signature b)
  apply RecursiveEffects.Typing.lam (a := atom) (b := result b) _ (refl _)
  cases b with
  | false => exact .var (b := .mono atom) rfl (.mono (refl _))
  | true =>
    apply RecursiveEffects.Typing.request (er := emptyRow)
    · exact .var (b := .mono atom) rfl (.mono (refl _))
    · exact .refl _
    · exact fun _ h => h.elim (fun z => z.elim) (fun z => z.elim id (fun w => w.elim))

private theorem clause (b : Bool) :
    Clause db (caller b) (scheme db [] compiled).methods (display int) := by
  have vis : (scope db (caller b)).impls = [entry b] := by cases b <;> rfl
  have only : (scope db (caller b)).cores = [rule b] := by rw [Roles.AssocEnv.cores, vis]; rfl
  refine ⟨entry b, by rw [vis]; exact .head _, ⟨rfl, fun _ => int, rfl⟩, ?_, rfl, ?_,
    OperationPackets.compile (liftProtocol protocol) [] (.last (method b)), ?_,
    body_solution b _⟩
  · intro j h _
    rw [only] at h
    exact List.mem_singleton.mp h
  · cases b <;> rfl
  · cases b <;> rfl

private def call : Expr 1 Nat Nat [.arrow .atom .atom] .atom :=
  StrictApplication.forceApplication (.var .here) (.lit 9)

theorem solution (b : Bool) :
    Instance db (scheme db [] compiled) (caller b) (result b) := by
  constructor
  · intro g reachable
    have h := (closure_exact _ _ _ _).mpr reachable
    have keys : closure db (caller b) src.requires = [display int] := by cases b <;> rfl
    change g ∈ closure db (caller b) src.requires at h
    rw [keys] at h
    cases List.mem_singleton.mp h
    exact clause b
  · let ρ := assign db (caller b) (caller b).nominal
    have rel : Related ((liftProtocol protocol).eval ρ) ρ (context src.requires [])
        [.mono (signature b)] :=
      (RecursiveEffects.EnvRel.nil (Model 1 Nat) (InfiniteOperationalCorrespondence.rowView 1 Nat) api.ops ρ).mono (.pure (.var (Sum.inl (display (.var 0)) : Slots Empty)))
    apply (compile_exact (liftProtocol protocol) _ (.last call) ρ _ _ rel).mpr
    change OperationPackets.Typing api [.mono (signature b)] (erase api.describe call) (result b)
    apply RecursiveEffects.Typing.letComputed (a := signature b) (b := result b)
    · exact .var (b := .mono (signature b)) rfl (.mono (refl _))
    · apply RecursiveEffects.Typing.letComputed (a := atom) (b := result b)
      · exact .lit (refl _)
      · apply RecursiveEffects.Typing.app (a := atom) (b := result b) (ef := emptyRow)
        · exact .var (b := .mono (signature b)) rfl (.mono (refl _))
        · exact .var (b := .mono atom) rfl (.mono (refl _))
        · exact ⟨.refl _, fun _ h => h.elim (fun z => z.elim) id⟩
      · exact ⟨.refl _, fun _ h => h.elim (fun z => z.elim) id⟩
    · exact ⟨.refl _, fun _ h => h.elim (fun z => z.elim) id⟩

theorem safe (b : Bool) (depth : Nat) :
    SafePrefix db protocol [] compiled (caller b) (result b) Env.nil depth :=
  (sound db protocol [] [] src compiled (caller b) (result b) Env.nil depth valid inferred
    (solution b) ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, fun i => nomatch i⟩).1

theorem pure_call (k : Nat) :
    run db [] compiled (caller false) Env.nil k = some (PartialEvaluation.done (9 : Nat)) := by with_unfolding_all rfl

theorem effectful_call (k : Nat) :
    run db [] compiled (caller true) Env.nil k =
      some (.request (Directed.raw 7) 9 PartialEvaluation.done) := by with_unfolding_all rfl

theorem required (c : CoreComp 1 Nat)
    (ok : Instance db (scheme db [] compiled) (caller true) c) :
    c.2 (Directed.raw 7) := by
  obtain ⟨x, eq, good⟩ := (sound db protocol [] [] src compiled (caller true) c Env.nil
    1 valid inferred ok ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, fun i => nomatch i⟩).1 0
  rw [effectful_call] at eq
  cases Option.some.inj eq
  exact good.1

def both : Assignment 1 Nat Empty := { caller true with visible := fun _ => true }

theorem ambiguous (c : CoreComp 1 Nat) :
    ¬ Instance db (scheme db [] compiled) both c := by
  intro ok
  have all := (sound db protocol [] [] src compiled both c Env.nil 0 valid inferred ok
    ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, fun i => nomatch i⟩).2.1
  obtain ⟨i, unique, _⟩ := (all _ (.root _ (List.mem_cons_self))).2.2.2
  change [rule false, rule true] = [i] at unique
  cases unique

end Yulang.UnifiedInference.QualifiedExecution.Call
