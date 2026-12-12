import Fresh.MonoAssemble

/-! Instrument the same three folds as `assemble`. Count index probes
    and freshly built nodes. Key and term comparisons, translating the
    source, payload sizes, and arithmetic on addresses are not charged. -/
namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

namespace Cost
variable {α β : Type}

def step (f : β → α → β × Nat) (acc : β × Nat) (x : α) : β × Nat :=
  let next := f acc.1 x
  (next.1,acc.2 + next.2)

theorem fold (f : β → α → β) (meter : β → α → β × Nat) (weight : α → Nat) (k : Nat)
    (check : ∀ t i, (meter t i).1 = f t i ∧ (meter t i).2 ≤ k * weight i)
    (xs : List α) (acc : β × Nat) :
    (xs.foldl (step meter) acc).1 = xs.foldl f acc.1 ∧
    (xs.foldl (step meter) acc).2 ≤ acc.2 + k * (xs.map weight).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons,List.foldl_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    obtain ⟨eq,bound⟩ := ih (step meter acc i)
    obtain ⟨result,cost⟩ := check acc.1 i
    rw [show (step meter acc i).1 = f acc.1 i from result] at eq
    change _ ≤ acc.2 + (meter acc.1 i).2 + _ at bound
    exact ⟨eq,by omega⟩

def installM (ds : Definitions) (t : Index Draft) (i : Nat) :=
  t.writeMetered i (sketch ds i)

def patchM (t : Index Draft) (s : Pick) : Index Draft × Nat :=
  let i := s.1.site.caller
  let hit := t.readMetered i
  match hit.1 with
  | none => (t,hit.2)
  | some d =>
    let updated := t.writeMetered i (d.choose s)
    (updated.1,hit.2 + updated.2)

def emitM (t : Index Draft) (out : Table) (i : Nat) : Table × Nat :=
  let hit := t.readMetered i
  match hit.1.bind Draft.finish with
  | none => (out,hit.2)
  | some c =>
    let updated := out.writeMetered i c
    (updated.1,hit.2 + updated.2)

theorem install_check (ds : Definitions) (t i) :
    (installM ds t i).1 = install ds t i ∧ (installM ds t i).2 ≤ 1 * Index.height i := by
  simp only [installM,Index.writeMetered_eq,install,Nat.one_mul]
  exact ⟨trivial,Nat.le_refl _⟩

theorem patch_check (t : Index Draft) (s : Pick) :
    (patchM t s).1 = patch t s ∧
    (patchM t s).2 ≤ 2 * Index.height s.1.site.caller := by
  have cost : (t.readMetered s.1.site.caller).2 ≤ Index.height s.1.site.caller :=
    Index.readCost_le ..
  simp only [patchM,patch,Index.readMetered_fst,Index.writeMetered_eq]
  cases t.read s.1.site.caller <;> exact ⟨rfl,by dsimp; omega⟩

theorem emit_check (t : Index Draft) (out i) :
    (emitM t out i).1 = emit t out i ∧ (emitM t out i).2 ≤ 2 * Index.height i := by
  have cost : (t.readMetered i).2 ≤ Index.height i := Index.readCost_le ..
  simp only [emitM,emit,Index.readMetered_fst,Index.writeMetered_eq]
  cases (t.read i).bind Draft.finish <;> exact ⟨rfl,by dsimp; omega⟩

end Cost

def assembleMetered (ds : Definitions) (plan : Scc.Plan) : Table × Nat :=
  let t := ds.names.foldl (Cost.step (Cost.installM ds)) (.empty,0)
  let ready := plan.foldl (Cost.step Cost.patchM) t
  ds.names.foldl (Cost.step (Cost.emitM ready.1)) (.empty,ready.2)

theorem assembleMetered_spec (ds : Definitions) (plan : Scc.Plan) :
    (assembleMetered ds plan).1 = assemble ds plan ∧
      (assembleMetered ds plan).2 ≤ 3 * (ds.names.map Index.height).sum +
        2 * (plan.map fun s => Index.height s.1.site.caller).sum := by
  let t := ds.names.foldl (Cost.step (Cost.installM ds)) (.empty,0)
  let ready := plan.foldl (Cost.step Cost.patchM) t
  obtain ⟨start,tc⟩ := Cost.fold _ _ Index.height 1 (Cost.install_check ds) ds.names (.empty,0)
  obtain ⟨patched,pc⟩ := Cost.fold _ _ (fun s => Index.height s.1.site.caller) 2
    Cost.patch_check plan t
  obtain ⟨finished,ec⟩ := Cost.fold _ _ Index.height 2 (Cost.emit_check ready.1)
    ds.names (.empty,ready.2)
  constructor
  · exact finished.trans (by rw [assemble,← start,← patched])
  · change t.2 ≤ 0 + 1 * _ at tc
    change ready.2 ≤ _ at pc
    change (assembleMetered ds plan).2 ≤ ready.2 + _ at ec
    omega

theorem assembleMetered_fst (ds plan) : (assembleMetered ds plan).1 = assemble ds plan :=
  (assembleMetered_spec ds plan).1

theorem work_le (ds : Definitions) (plan : Scc.Plan) :
    (assembleMetered ds plan).2 ≤ 3 * (ds.names.map Index.height).sum +
      2 * (plan.map fun s => Index.height s.1.site.caller).sum :=
  (assembleMetered_spec ds plan).2

end Fresh.Mono
