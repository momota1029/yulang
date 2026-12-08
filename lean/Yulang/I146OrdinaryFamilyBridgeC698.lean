import Yulang.I146OrdinaryAssemblyModelsC698
import Yulang.I145EmitterReceiptC697

/-! Compare the actual original family emitter, the finite normalized
ledger and the shared internal public checker on the same visited term.
The proof uses the lexical cutoff, not any of the control AST shapes. -/
namespace Yulang.I146.C698.Shared.Assembly

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Emitter
open Yulang.I145.C698.Relation (fixedCap Lower decoder_agrees)
open Yulang.I145.C698.Alloc (WC closed_visited_bound)
open Yulang.I145.C696.Readback (codeSlots code_eval_agrees cleanCode_eval)
open Yulang.I143.C689
open Yulang.I146.C698.Shared

open Yulang.I145.C697.Emitter.FiniteAdapter (RawRead actual_visited_ledger)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)

theorem compare_above_cut (v : Fin n → Common.Ty) (code : Code n) (safe : WC cut code)
    (any : Nat → Computation) :
    code.eval Common.model (Yulang.I145.C697.Emitter.decode v any) =
      code.eval Common.model (FiniteAdapter.semantics 1 cut (fixedCap v) (fun i => any i.val)) := by
  rw [decoder_agrees]
  apply code_eval_agrees
  intro i inCode
  cases i with
  | operation k => rfl
  | parameter a =>
    cases a with
    | center c => rfl
    | localSlot j =>
      have inside : j < cut := (List.mem_append.mp inCode).elim (safe.1 _) (safe.2 _)
      change any j = Yulang.I145.C698.Relation.valuationOf (fixedCap v) (fun i : Fin cut => any i.val) j
      simp [Yulang.I145.C698.Relation.valuationOf,inside]

theorem actual_old_preview (i : SymbolicEntry.Input n) (z : RawRead n)
    (got : FiniteAdapter.run i.table i.ast = some z) (code : Code n)
    (previewed : preview i.table i.ast = some code) :
    code = Yulang.I145.C696.Readback.cleanCode z.before.code ∧ z.before.needs.all Need.trivial = true := by
  have visited := (actual_visited_ledger i.table i.ast z got).1
  simp only [preview,visited,bind,Option.bind_some] at previewed
  split at previewed
  · exact ⟨(Option.some.inj previewed).symm,by assumption⟩
  · cases previewed

theorem ordinary_family_emitter_same (i : SymbolicEntry.Input n) (z : RawRead n)
    (got : FiniteAdapter.run i.table i.ast = some z)
    (old : Yulang.I145.C697.Emitter.Receipt n) (oldRan : read i = some old)
    (d : Draft n) (dRan : simpleDraft z = some d) (rd : Readback (Port n))
    (newRan : checked d.allowed d.code = some rd) (v : Fin n → Common.Ty) (out : Computation) :
    presentation i.table i.ast = some rd ∧
      (old.Up v out ↔ ∃ env : Port n → Computation, Centers v env ∧ rd.Up 1 env out) := by
  cases p : preview i.table i.ast with
  | none => simp [Yulang.I145.C697.Emitter.read,p] at oldRan
  | some code =>
    obtain ⟨rfl,goals⟩ := actual_old_preview i z got code p
    have visitor := (actual_visited_ledger i.table i.ast z got).1
    have under := (closed_visited_bound i.table i.ast z.limit z.before visitor).1
    have assembly := real_ordinary_ledger i.table i.ast z got d dRan rd newRan v out
    refine ⟨assembly.1,(read_models i _ old p oldRan v out).trans ?_⟩
    apply Iff.trans _ assembly.2
    constructor
    · rintro ⟨any,upper⟩
      rw [cleanCode_eval,compare_above_cut v z.before.code under any] at upper
      exact ⟨fun i => any i.val,fun g m => cheap_guard_sound _ _ (List.all_eq_true.mp goals g m),upper⟩
    · rintro ⟨locals,_,upper⟩
      refine ⟨Yulang.I145.C698.Relation.valuationOf (fixedCap v) locals,?_⟩
      rw [cleanCode_eval,← decoder_agrees]
      exact upper

theorem real_family_replay_with_display (i : SymbolicEntry.Input n)
    (p : Yulang.I144.C695.Receipt (Program.family (s := 1) i))
    (resumed : Yulang.I144.C695.FamilyHandoff.run i = .resumed p)
    (old : Yulang.I145.C697.Emitter.Receipt n)
    (oldModel : ∀ v out, Typed (Program.family (s := 1) i) v out ↔ old.Up v out)
    (oldRan : read i = some old) (z : RawRead n) (zRan : FiniteAdapter.run i.table i.ast = some z)
    (d : Draft n) (dRan : simpleDraft z = some d) (rd : Readback (Port n))
    (rdRan : checked d.allowed d.code = some rd) :
    (presentation i.table i.ast = some rd) ∧
    (Yulang.I144.C695.FamilyHandoff.start i = .deferred p.before) ∧
    ∀ v out,
      (p.before.Holds v out ↔ ∃ env : Port n → Computation, Centers v env ∧ rd.Up 1 env out) ∧
      (p.plan.Up v out ↔ ∃ env : Port n → Computation, Centers v env ∧ rd.Up 1 env out) := by
  have authentic := Yulang.I144.C695.FamilyHandoff.authentic_models i p resumed
  have comparison v out := ordinary_family_emitter_same i z zRan old oldRan d dRan rd rdRan v out
  refine ⟨(comparison (fun _ => .bottom) (.top,Common.rowEmpty)).1,authentic.1,fun v out => ?_⟩
  have base := ((Yulang.I144.C690.Rejection.deferred_models p.before v out).trans (oldModel v out)).trans
    (comparison v out).2
  exact ⟨base,(authentic.2 v out).symm.trans base⟩

end Yulang.I146.C698.Shared.Assembly
