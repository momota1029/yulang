import Yulang.ArrowCatalog

/-!
One resolved implementation library, several clients. Compare the
uncompressed reference with `batch`, which checks presence, generates
constraints and compresses methods once per distinct declaration, outside
the client loop. `batch_exact` includes preparation failure. The first
projection counts attempted method preparations, including a missing key.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Session

open DictionaryParameters
open Roles (Impl)
open RecursiveExecution (Ctx)
open InfiniteOperationalCorrespondence (CoreComp)
open OperationPackets (Protocol)
open QualifiedExecution (Scheme)
open QualifiedSession (compress chunks)
open Link (Bodies Code)

variable {n : Nat} {Key Atom α : Type}

structure Client (n : Nat) (Key Atom α : Type) where
  ctx : Ctx n Key (Nat ⊕ α)
  requires : List Roles.Goal
  body : Program n Key Atom

def Client.code (q : Client n Key Atom α) (bodies : Bodies n Key Atom) : Code n Key Atom :=
  ⟨q.requires,bodies,q.body⟩

def keys (cut : Nat) (xs : List Impl) : List Impl :=
  let parts := chunks cut xs
  parts.1 ++ parts.2

-- Hash collisions do not identify declarations.
local instance : Hashable Impl := ⟨fun i => hash i.key⟩

/-- A left-to-right load stops at the first missing body. Each attempted
key takes exactly one call of `read`. On success no second pass is needed. -/
private def load {β : Type 1} (read : Impl → Option β) :
    List Impl → Std.HashMap Impl β → Nat → Nat × Option (Std.HashMap Impl β)
  | [], acc, k => (k,some acc)
  | i :: is, acc, k =>
    match read i with
    | none => (k+1,none)
    | some value => load read is (acc.insert i value) (k+1)

private theorem load_spec {β : Type 1} (read : Impl → Option β) (xs : List Impl)
    (acc : Std.HashMap Impl β) (k : Nat) :
    let result := load read xs acc k
    result.1 ≤ k + xs.length ∧
    match result.2 with
    | none => ∃ i ∈ xs, read i = none
    | some m => result.1 = k + xs.length ∧
        (∀ i ∈ xs, (read i).isSome = true) ∧
        ∀ i, m[i]? = if i ∈ xs then read i else acc[i]? := by
  induction xs generalizing acc k with
  | nil => simp [load]
  | cons i is ih =>
    rw [load]
    cases h : read i with
    | none => exact ⟨by simp,i,.head _,h⟩
    | some v =>
      have prior := ih (acc.insert i v) (k+1)
      have count : k + 1 + is.length = k + (i :: is).length := by simp; omega
      rw [count] at prior
      refine ⟨prior.1,?_⟩
      have tail := prior.2
      dsimp only at tail ⊢
      split at tail
      · obtain ⟨j,mem,missing⟩ := tail
        exact ⟨j,.tail _ mem,missing⟩
      · refine ⟨tail.1,?_,?_⟩
        · intro j mem
          rcases List.mem_cons.mp mem with rfl | hit
          · simp [h]
          · exact tail.2.1 _ hit
        intro j
        rw [tail.2.2]
        by_cases eq : i = j
        · subst j; simp [h]
        · simp [eq,Ne.symm eq,Std.HashMap.getElem?_insert]

variable [DecidableEq Key] (δ : Decls n Key Atom) (M : Machine n Key Atom)
    (p : Protocol Key Atom α) (support : Ctx n Key (Nat ⊕ α)) (bodies : Bodies n Key Atom)

/-- Reference. Check the original list, with repeats, for each client.
Generate a method's uncompressed formula on demand. -/
def reference (q : Client n Key Atom α) : Option (Scheme n Key α) :=
  if δ.library.cores.all (fun i => (bodies i).isSome) then
    some (Catalog.scheme M p support q.ctx (q.code bodies))
  else none

def read : Schemes n Key α := fun i =>
  (bodies i).map fun program =>
    compress (inferGroups M (liftProtocol p) (context i.constraints support) program)

/-- Cache misses outside the library preserve even the reference's
unrestricted method queries. A visible declaration always hits. -/
def prepare (cut : Nat) : Nat × Option (Schemes n Key α) :=
  let fetch := read M p support bodies
  let result := load fetch (keys cut δ.library.cores) ∅ 0
  (result.1, result.2.map fun m i =>
    match m[i]? with
    | some formula => some formula
    | none => fetch i)

def finish (methods : Schemes n Key α) (q : Client n Key Atom α) : Scheme n Key α :=
  ⟨q.requires,methods,compress (inferGroups M (liftProtocol p) (context q.requires q.ctx) q.body)⟩

def batch (cut : Nat) (qs : List (Client n Key Atom α)) :
    Nat × List (Option (Scheme n Key α)) :=
  if qs.isEmpty then (0,[]) else
    let library := prepare δ M p support bodies cut
    (library.1,qs.map fun q => library.2.map fun methods => finish M p methods q)

theorem prepare_spec (cut : Nat) :
    let result := prepare δ M p support bodies cut
    let count := (keys cut δ.library.cores).length
    result.1 ≤ count ∧
    if δ.library.cores.all (fun i => (bodies i).isSome) then
      result.1 = count ∧ result.2 = some (read M p support bodies)
    else result.2 = none := by
  let fetch := read M p support bodies
  let xs := keys cut δ.library.cores
  have domain (i : Impl) : i ∈ xs ↔ i ∈ δ.library.cores := (QualifiedSession.once cut _).2 i
  have check := load_spec fetch xs ∅ 0
  simp only [Nat.zero_add] at check
  refine ⟨check.1,?_⟩
  have status := check.2
  dsimp only [prepare] at *
  unfold xs fetch at status
  split at status
  · rename_i failLoad
    obtain ⟨i,mem,miss⟩ := status
    have fail : ¬ δ.library.cores.all (fun j => (bodies j).isSome) = true := by
      intro all
      have found := List.all_eq_true.mp all i ((domain i).mp mem)
      simp [read] at miss
      simp [miss] at found
    rw [ite_eq_right fail, failLoad]
    rfl
  · rename_i m done
    obtain ⟨cost,all,hits⟩ := status
    have good : δ.library.cores.all (fun j => (bodies j).isSome) = true :=
      List.all_eq_true.mpr fun i mem => by simpa [read] using all i ((domain i).mpr mem)
    rw [ite_eq_left good, done]
    refine ⟨cost,?_⟩
    simp only [Option.map_some,Option.some.injEq]
    funext i
    rw [hits]
    by_cases mem : i ∈ keys cut δ.library.cores
    · rw [ite_eq_left mem]
      cases read M p support bodies i <;> rfl
    · simp [mem]

theorem prepared_exact (cut : Nat) (q : Client n Key Atom α) :
    (prepare δ M p support bodies cut).2.map (fun ms => finish M p ms q) =
      Catalog.infer cut δ M p support q.ctx (q.code bodies) := by
  have check := (prepare_spec δ M p support bodies cut).2
  unfold Catalog.infer
  change _ = if δ.library.cores.all (fun i => (bodies i).isSome) then some _ else none
  split at check
  · rename_i ok
    rw [check.2,ite_eq_left ok,Option.map_some]
    apply congrArg some
    have methods : read M p support bodies =
        (QualifiedSession.publish cut δ (Catalog.scheme M p support q.ctx (q.code bodies))).methods := by
      funext i
      rw [QualifiedSession.method_eq]
      simp [read,Catalog.scheme,Client.code,Function.comp_def]
    rw [methods]
    rfl
  · rename_i fail
    rw [check,ite_eq_right fail]
    rfl

theorem batch_exact (cut : Nat) (qs : List (Client n Key Atom α)) :
    (batch δ M p support bodies cut qs).2 =
      qs.map (fun q => Catalog.infer cut δ M p support q.ctx (q.code bodies)) := by
  cases qs with
  | nil => rfl
  | cons => exact List.map_congr_left (fun q _ => prepared_exact δ M p support bodies cut q)

def use (cut : Nat) (q : Client n Key Atom α) :=
  (prepare δ M p support bodies cut).2.map (fun ms => finish M p ms q)

/-- The only change from the reference is the standard §6 publication.
No validity or typing hypotheses are needed for this equality. -/
theorem reference_eq (cut : Nat) (q : Client n Key Atom α) :
    use δ M p support bodies cut q =
      (reference δ M p support bodies q).map (QualifiedSession.publish cut δ) := by
  rw [use,prepared_exact,reference,Catalog.infer]
  change (if δ.library.cores.all (fun i => (bodies i).isSome) then
    some (QualifiedSession.publish cut δ (Catalog.scheme M p support q.ctx (q.code bodies)))
    else none) = _
  split <;> rfl

theorem same (cut : Nat) (q : Client n Key Atom α) :
    let slow := reference δ M p support bodies q
    let fast := use δ M p support bodies cut q
    (fast = none ↔ slow = none) ∧
    ∀ (σ : Assignment n Key α) (c : CoreComp n Key),
      (∃ s, fast = some s ∧ QualifiedExecution.Instance δ s σ c) ↔
      (∃ s, slow = some s ∧ QualifiedExecution.Instance δ s σ c) := by
  rw [reference_eq]
  cases reference δ M p support bodies q <;> simp [QualifiedSession.instance_iff]

/-- On a complete library the measured number of preparations for any
nonempty batch is the distinct declaration count. -/
theorem batch_work (cut : Nat) (qs : List (Client n Key Atom α))
    (nonempty : qs ≠ []) :
    let schedule := keys cut δ.library.cores
    let work := (batch δ M p support bodies cut qs).1
    schedule.Nodup ∧ (∀ i, i ∈ schedule ↔ i ∈ δ.library.cores) ∧
      work ≤ schedule.length ∧ schedule.length ≤ δ.library.cores.length ∧
      (δ.library.cores.all (fun i => (bodies i).isSome) → work = schedule.length) := by
  cases qs with
  | nil => contradiction
  | cons =>
    obtain ⟨distinct,coverage⟩ := QualifiedSession.once cut δ.library.cores
    have result := prepare_spec δ M p support bodies cut
    refine ⟨distinct,coverage,result.1,
      distinct.length_le_of_subset (fun i mem => (coverage i).mp mem),?_⟩
    intro complete
    have ok := result.2
    rw [ite_eq_left complete] at ok
    exact ok.1

/-- Compare measured preparation counts to running the same algorithm
separately for each client. The strict improvement assumes a complete,
nonempty library and at least two clients. -/
theorem fewer (cut : Nat) (qs : List (Client n Key Atom α))
    (many : 1 < qs.length) (nonempty : δ.library.cores ≠ [])
    (complete : δ.library.cores.all (fun i => (bodies i).isSome)) :
    (batch δ M p support bodies cut qs).1 <
      (qs.map (fun q => (batch δ M p support bodies cut [q]).1)).sum := by
  have all (clients) (h : clients ≠ []) :=
    (batch_work δ M p support bodies cut clients h).2.2.2.2 complete
  have positive : 0 < (keys cut δ.library.cores).length := by
    obtain ⟨i,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact List.length_pos_of_mem ((QualifiedSession.once cut _).2 i |>.mpr mem)
  have cost (xs : List (Client n Key Atom α)) :
      (xs.map (fun q => (batch δ M p support bodies cut [q]).1)).sum =
        xs.length * (keys cut δ.library.cores).length := by
    induction xs with
    | nil => simp
    | cons q qs ih =>
      rw [List.map_cons,List.sum_cons,all [q] (by simp),ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [all qs (by intro eq; simp [eq] at many),cost]
  simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right many positive

end Yulang.UnifiedInference.ArrowPackets.Session
