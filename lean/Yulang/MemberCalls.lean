import Yulang.LinkedMembers
import Yulang.QualifiedCall

/-! Both methods belong to one selected impl. One uses the projected
row, the other has a pure signature. The client calls both of them. -/
namespace Yulang.UnifiedInference.QualifiedExecution.MemberCalls

open DictionaryParameters
open RecursiveExecution.Stream (protocol api atom)
open InfiniteOperationalCorrespondence (CoreComp Model)
open OperationalTyping (Env Expr)
open OperationPackets (compile_exact Related erase)
open InfiniteRowHygiene (emptyRow)
open Roles.Examples (int display)
open Call (caller entry rule signature result method)

def methods : Bundle 1 Nat where
  owner := 17
  first := { label := 3, layout := .arrow .atom .atom, fixed := some emptyRow }
  second := { label := 8, layout := .arrow .atom .atom }

def entries (b : Bool) : Bundle.Bodies 1 Nat Nat :=
  [(8, .lam .atom (if b then .request 7 (.var 0) else .var 0)), (3, .lam .atom (.var 0))]

def db : Decls 1 Nat Nat := { Call.db with
  core := { Call.db.core with headers :=
    [⟨17,(3,.arrow .atom .atom),[(8,.arrow .atom .atom)]⟩] }
  bundle := fun _ => some methods
  body := fun _ => none
  members := fun i => entries (i.key == 1) }

def src : Source 1 Nat Nat :=
  ⟨[display (.var 0)], .finish (.last
    (.app (.field (.var 0) 8) (.app (.field (.var 0) 3) (.lit 9))))⟩

def compiled : Artifact db [] Empty := (infer db protocol [] [] src).get (by decide +kernel)

theorem inferred : infer db protocol [] [] src = some compiled := by rfl

theorem valid : ValidDecls db := Call.valid

theorem executed (k : Nat) :
    run db [] compiled (caller true) Env.nil k =
      some (.request (Directed.raw 7) 9 PartialEvaluation.done) := by with_unfolding_all rfl

theorem returned (k : Nat) :
    run db [] compiled (caller false) Env.nil k =
      some (PartialEvaluation.done (9 : Nat)) := by with_unfolding_all rfl

private def both (b : Bool) : CoreComp 1 Nat :=
  (.pair (signature false).1 (signature b).1, emptyRow)

private theorem refl (x : CoreComp 1 Nat) : Inference.Comp.le (Model 1 Nat) x x :=
  ⟨.refl _, fun _ => id⟩

private theorem bodies (b : Bool) (ρ : Slots Empty → CoreComp 1 Nat) :
    UnifiedInference.Instance (OperationPackets.compile (liftProtocol protocol) []
      (.last (.pair (method false) (method b)))) ρ (both b) := by
  have typed (v : Bool) : OperationPackets.Typing api [] (erase api.describe (method v))
      (signature v) :=
    (compile_exact _ _ _ _ _ [] (RecursiveEffects.EnvRel.nil _ _ _ _)).mp
      (Call.body_solution v ρ)
  apply (compile_exact _ _ _ _ _ [] (RecursiveEffects.EnvRel.nil _ _ _ _)).mpr
  exact .pair (typed false) (typed b) ⟨.refl _, fun _ h => h.elim id id⟩

private theorem clause (b : Bool) :
    Clause db (caller b) (scheme db [] compiled).methods (display int) := by
  have vis : (scope db (caller b)).impls = [entry b] := by cases b <;> rfl
  have only : (scope db (caller b)).cores = [rule b] := by rw [Roles.AssocEnv.cores, vis]; rfl
  refine ⟨entry b, by rw [vis]; exact .head _, ⟨rfl, fun _ => int, rfl⟩, ?_, rfl, ?_,
    OperationPackets.compile (liftProtocol protocol) [] (.last (.pair (method false) (method b))),
    ?_, bodies b _⟩
  · intro j h _
    rw [only] at h
    exact List.mem_singleton.mp h
  · cases b <;> rfl
  · cases b <;> rfl

private def call : Expr 1 Nat Nat [.pair (.arrow .atom .atom) (.arrow .atom .atom)] .atom :=
  StrictApplication.forceApplication (.snd (.var .here))
    (StrictApplication.forceApplication (.fst (.var .here)) (.lit 9))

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
        [.mono (both b)] :=
      (RecursiveEffects.EnvRel.nil (Model 1 Nat) (InfiniteOperationalCorrespondence.rowView 1 Nat)
        api.ops ρ).mono (.pure (.var (Sum.inl (display (.var 0)) : Slots Empty)))
    apply (compile_exact (liftProtocol protocol) _ (.last call) ρ _ _ rel).mpr
    change OperationPackets.Typing api [.mono (both b)] (erase api.describe call) (result b)
    apply RecursiveEffects.Typing.letComputed (a := signature b) (b := result b)
    · exact .snd (a := (signature false).1) (b := (signature b).1) (er := emptyRow)
        (.var (b := .mono (both b)) rfl (.mono (refl _))) (refl _)
    · apply RecursiveEffects.Typing.letComputed (a := atom) (b := result b)
      · apply RecursiveEffects.Typing.letComputed (a := signature false) (b := atom)
        · exact .fst (a := (signature false).1) (b := (signature b).1) (er := emptyRow)
            (.var (b := .mono (both b)) rfl (.mono (refl _))) (refl _)
        · apply RecursiveEffects.Typing.letComputed (a := atom) (b := atom)
          · exact .lit (refl _)
          · apply RecursiveEffects.Typing.app (a := atom) (b := atom) (ef := emptyRow)
            · exact .var (b := .mono (signature false)) rfl (.mono (refl _))
            · exact .var (b := .mono atom) rfl (.mono (refl _))
            · exact ⟨.refl _, fun _ h => h.elim id id⟩
          · exact ⟨.refl _, fun _ h => h.elim id id⟩
        · exact ⟨.refl _, fun _ h => h.elim id id⟩
      · apply RecursiveEffects.Typing.app (a := atom) (b := result b) (ef := emptyRow)
        · exact .var (b := .mono (signature b)) rfl (.mono (refl _))
        · exact .var (b := .mono atom) rfl (.mono (refl _))
        · exact ⟨.refl _, fun _ h => h.elim (fun z => z.elim) id⟩
      · exact ⟨.refl _, fun _ h => h.elim (fun z => z.elim) id⟩
    · exact ⟨.refl _, fun _ h => h.elim (fun z => z.elim) id⟩

theorem safe (b : Bool) (depth : Nat) :
    SafePrefix db protocol [] compiled (caller b) (result b) Env.nil depth :=
  (Members.sound db protocol [] [] src compiled (caller b) (result b) Env.nil depth valid inferred
    (solution b) ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, fun i => nomatch i⟩).1

theorem required (c : CoreComp 1 Nat)
    (ok : Instance db (scheme db [] compiled) (caller true) c) :
    c.2 (Directed.raw 7) := by
  obtain ⟨x, eq, good⟩ := (Members.sound db protocol [] [] src compiled (caller true) c Env.nil
    1 valid inferred ok ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, fun i => nomatch i⟩).1 0
  rw [executed] at eq
  cases Option.some.inj eq
  exact good.1

end Yulang.UnifiedInference.QualifiedExecution.MemberCalls
