import Yulang.I145EchoStripCodeC697

/-! Extract a head-flow subproblem from the actual finite mixed ledger.
Unrecognized row constraints (captured variables, right joins, or raw
head against empty) remain in the ledger and are not reclassified as false.
This is generic constraint extraction, not a source recognizer. -/
namespace Yulang.I145.C697.Heads

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Rows (Test checks)
open CommonSignedRows
open Common (Row rowLe rowEmpty rowJoin)

def empty : Problem n := ⟨[],[]⟩

def append (a b : Problem n) : Problem n :=
  ⟨a.flow ++ b.flow,a.required ++ b.required⟩

theorem empty_models (s : Nat) (free : Fin n → Computation) :
    CommonRowHeadFlow.Models ((empty : Problem n).semantics s) (fun i => (free i).2) :=
  ⟨fun _ h => (by cases h),fun _ h => (by cases h)⟩

theorem append_models (s : Nat) (a b : Problem n) (γ : Fin n → Computation) :
    CommonRowHeadFlow.Models ((append a b).semantics s) (fun i => (γ i).2) ↔
    CommonRowHeadFlow.Models (a.semantics s) (fun i => (γ i).2) ∧
    CommonRowHeadFlow.Models (b.semantics s) (fun i => (γ i).2) := by
  simp only [append,Problem.semantics,CommonRowHeadFlow.Models,RowFlowSchemes.FlatModels,
    List.map_append,List.forall_mem_append]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩⟩

def upperName (bound : Option (Fin n)) : RowTerm (Names Cap n) :=
  match bound with
  | none => .empty
  | some x => .var (.parameter (.inr x))

def left (hi : Option (Fin n)) : RowTerm (Names Cap n) → Option (Problem n)
  | .empty => some empty
  | .var (.parameter (.inl _)) => none
  | .var (.parameter (.inr a)) =>
    some ⟨[match hi with | none => .pure a | some b => .flow a b],[]⟩
  | .var (.operation d) =>
    hi.map (fun b => ⟨[],[(b,d)]⟩)
  | .join a b => do return append (← left hi a) (← left hi b)

theorem name_atom_iff (s head : Nat) (target : Common.Row) :
    rowLe ((commonAlgebra s).head head) target ↔ target (encode s head) := by
  exact ⟨fun h => h _ ⟨_,List.mem_cons_self,rfl⟩,
    fun h _ ⟨_,mode,same⟩ => by obtain rfl := List.mem_singleton.mp mode; exact same ▸ h⟩

theorem left_exact (s : Nat) (cap : Cap → Computation) (γ : Fin n → Computation)
    (hi : Option (Fin n)) (a : RowTerm (Names Cap n)) (result : Problem n)
    (ran : left hi a = some result) :
    rowLe (a.eval Common.model (Named.decode s (Sum.elim cap γ)))
      ((upperName hi).eval Common.model (Named.decode s (Sum.elim cap γ))) ↔
      CommonRowHeadFlow.Models (result.semantics s) (fun i => (γ i).2) := by
  induction a generalizing result with
  | empty =>
    obtain rfl := Option.some.inj ran.symm
    exact ⟨fun _ => empty_models s γ,fun _ => Common.rowEmpty_le _⟩
  | var atom =>
    cases atom with
    | operation d =>
      cases hi with
      | none => cases ran
      | some j =>
        obtain rfl := Option.some.inj ran.symm
        refine (name_atom_iff s d (γ j).2).trans ?_
        exact ⟨fun h => ⟨fun _ no => (by cases no),fun x mem => (List.mem_singleton.mp mem).symm ▸ h⟩,
          fun h => h.2 _ List.mem_cons_self⟩
    | parameter x =>
      cases x with
      | inl c => cases ran
      | inr i =>
        cases hi with
        | none =>
          obtain rfl := Option.some.inj ran.symm
          exact ⟨fun h => ⟨fun x mem => (List.mem_singleton.mp mem).symm ▸ h,fun _ no => by cases no⟩,
            fun h => h.1 _ List.mem_cons_self⟩
        | some j =>
          obtain rfl := Option.some.inj ran.symm
          exact ⟨fun h => ⟨fun x mem => (List.mem_singleton.mp mem).symm ▸ h,fun _ no => by cases no⟩,
            fun h => h.1 _ List.mem_cons_self⟩
  | join a b ha hb =>
    cases ca : left hi a with
    | none => simp [left,ca] at ran
    | some pa =>
      cases cb : left hi b with
      | none => simp [left,ca,cb] at ran
      | some pb =>
        simp only [left,ca,cb] at ran
        obtain rfl := Option.some.inj ran.symm
        exact (Common.rowJoin_le_iff _ _ _).trans
          ((and_congr (ha pa ca) (hb pb cb)).trans (append_models s pa pb γ).symm)

def extract : Test (Names Cap n) → Option (Problem n)
  | .value _ _ => none
  | .effect a .empty => left none a
  | .effect a (.var (.parameter (.inr i))) => left (some i) a
  | .effect _ _ => none

theorem extracted (s : Nat) (cap : Cap → Computation) (γ : Fin n → Computation)
    (g : Test (Names Cap n)) (p : Problem n) (hit : extract g = some p) :
    g.Holds (Named.decode s (Sum.elim cap γ)) ↔
      CommonRowHeadFlow.Models (p.semantics s) (fun i => (γ i).2) := by
  cases g with
  | value _ _ => cases hit
  | effect a b =>
    cases b with
    | empty => exact left_exact s cap γ none a p hit
    | join _ _ => cases hit
    | var k =>
      cases k with
      | operation _ => cases hit
      | parameter term =>
        cases term with
        | inl _ => cases hit
        | inr j => exact left_exact s cap γ (some j) a p hit

def partition : List (Test (Names Cap n)) → Problem n × List (Test (Names Cap n))
  | [] => (empty,[])
  | g::gs =>
    let (compiled,leftover) := partition gs
    match extract g with
    | none => (compiled,g::leftover)
    | some p => (append p compiled,leftover)

theorem partition_exact (s : Nat) (cap : Cap → Computation) (γ : Fin n → Computation)
    (goals : List (Test (Names Cap n))) :
    checks (Named.decode s (Sum.elim cap γ)) goals ↔
      CommonRowHeadFlow.Models ((partition goals).1.semantics s) (fun i => (γ i).2) ∧
      checks (Named.decode s (Sum.elim cap γ)) (partition goals).2 := by
  induction goals with
  | nil => exact ⟨fun h => ⟨empty_models s γ,h⟩,And.right⟩
  | cons g gs ih =>
    cases ready : extract g with
    | none =>
      simp only [partition,ready,checks,List.forall_mem_cons] at *
      exact ⟨fun ⟨h,t⟩ => let v := ih.mp t; ⟨v.1,h,v.2⟩,
        fun ⟨model,h,other⟩ => ⟨h,ih.mpr ⟨model,other⟩⟩⟩
    | some p =>
      have exactOne := extracted s cap γ g p ready
      simp only [partition,ready,checks,List.forall_mem_cons] at ih ⊢
      exact (and_congr exactOne ih).trans
        (and_assoc.symm.trans (and_congr (append_models s p _ γ).symm Iff.rfl))

end Yulang.I145.C697.Heads
