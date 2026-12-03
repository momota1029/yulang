import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OnePrepEntry612

/-! Count calls to the abstract preparation, root and actual planar
field-read boundaries. The counters are not wall-clock claims or
counts of steps inside these operations. The production functions
are compared to the instrumentable interpretations. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Routed611 PreHead

def evaluateWithPreparation {m : Type → Type} [Monad m]
    (prepare : ByteArray → Nat → m (Option PreparedEntry))
    (b : ByteArray) (q : Nat) : m (Option (Report × I116.FileWire)) := do
  let e ← prepare b q
  return e.bind (pairOnePrep q)

theorem pure_preparation_interpretation_is_the_original_byte_entry
    (b : ByteArray) (q : Nat) :
    evaluateWithPreparation (m := Id) (fun file occ => readPreparedEntry file occ) b q =
      evaluateOnce b q := rfl

def evaluateCountingPreparation (b : ByteArray) (q : Nat) :
    StateM Nat (Option (Report × I116.FileWire)) :=
  evaluateWithPreparation (m := StateM Nat) (fun file occ => do
    modify (· + 1)
    return readPreparedEntry file occ) b q

theorem accounted_byte_entry_prepares_once_even_if_preparation_fails
    (b : ByteArray) (q used : Nat) :
    (evaluateCountingPreparation b q).run used = (evaluateOnce b q,used + 1) := rfl

def observeWithReads {m : Type → Type} [Monad m]
    (rootRead : m (Option (Option (Demand × OuterRead))))
    (actualFieldRead : Demand → OuterRead → m (Option (Option Payload.Step))) :
    m RootObservation := do
  let original ← rootRead
  match original with
  | none => return ⟨none,none⟩
  | some (some (d,head@(.recordRoot ..))) =>
    let field ← actualFieldRead d head
    return ⟨original,field⟩
  | _ => return ⟨original,some none⟩

theorem pure_root_and_record_read_interpretation_is_the_batched_observation
    (p : Prepared) (q : Nat) :
    observeWithReads (m := Id) (rootFromPrepared p q)
      (fun d head => fieldAtObservedRoot p (some (d,head))) = observeUsing p q := by
  cases root : rootFromPrepared p q with
  | none => simp [observeWithReads,observeUsing,root] <;> rfl
  | some v =>
    cases v with
    | none => simp [observeWithReads,observeUsing,root,fieldAtObservedRoot] <;> rfl
    | some r =>
      obtain ⟨d,h⟩ := r
      cases h <;> simp [observeWithReads,observeUsing,root,fieldAtObservedRoot] <;> rfl

def armedRecordLookup : Option (Option (Demand × OuterRead)) → Nat
  | some (some (_, .recordRoot ..)) => 1
  | _ => 0

def observeCountingBoundaries (p : Prepared) (q : Nat) : StateM (Nat × Nat) RootObservation :=
  observeWithReads (m := StateM (Nat × Nat))
    (do modify (fun n => (n.1+1,n.2)); return rootFromPrepared p q)
    (fun d head => do
      modify (fun n => (n.1,n.2+1))
      return fieldAtObservedRoot p (some (d,head)))

theorem accounted_observation_reads_one_root_and_only_the_actual_record_field
    (p : Prepared) (q n k : Nat) :
    (observeCountingBoundaries p q).run (n,k) =
      (observeUsing p q,(n+1,k+armedRecordLookup (rootFromPrepared p q))) := by
  cases root : rootFromPrepared p q with
  | none =>
    simp [observeCountingBoundaries,observeWithReads,observeUsing,armedRecordLookup,root,
      StateT.run,modify,modifyGet] <;> rfl
  | some v =>
    cases v with
    | none =>
      simp [observeCountingBoundaries,observeWithReads,observeUsing,armedRecordLookup,root,
        fieldAtObservedRoot,StateT.run,modify,modifyGet] <;> rfl
    | some r =>
      obtain ⟨d,h⟩ := r
      cases h <;> simp [observeCountingBoundaries,observeWithReads,observeUsing,armedRecordLookup,
        root,fieldAtObservedRoot,StateT.run,modify,modifyGet] <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
