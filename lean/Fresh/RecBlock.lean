import Fresh.CaptureLet

/-!
A resolved block of pure unary functions. Each body sees its argument,
the monomorphic signatures of its recursive references (including method
bodies), then the captured environment. Repeated occurrences of a target
use the same pair of slots, even across different bodies.
-/
namespace Fresh.RecBlock
open Capture

structure Member where
  id : Nat
  peers : List Nat
  body : Raw

structure Signature where
  arg : Input
  out : Input

def Signature.ty (s : Signature) : Ty := .arr s.arg s.out.ty

abbrev Assumptions := Nat → Signature

/-- One joint choice for the recursive signatures. Each body has its own
    list of witnesses for lambda binders nested inside it. -/
structure Witness where
  types : Assumptions
  nested : List (List Input)

structure Entry where
  id : Nat
  body : Package

structure Scheme where
  start : Nat
  entries : List Entry

def signature (n i : Nat) : Symbolic := .arr (n + 2*i) (.param (n + 2*i + 1))

def Member.symbols (m : Member) (n : Nat) (Δ : List Symbolic) :=
  .param (n + 2*m.id) :: (m.peers.map (signature n) ++ Δ)

def compile (Δ : List Symbolic) (ms : List Member) : Scheme :=
  let n := first Δ
  ⟨n, ms.map fun m => ⟨m.id, prepare (m.symbols n Δ) m.body⟩⟩

def bind (n : Nat) (ρ : Assignment) (σ : Assumptions) : Assignment :=
  fun j => if j < n then ρ j else
    let i := (j-n)/2
    if (j-n)%2 = 0 then (σ i).arg else (σ i).out

private def passes (τ : Assignment) (target : Input) (b : Package) (xs : List Input) :=
  match (if b.shared.all (Constraint.check τ) then b.runLocal τ xs else none) with
  | some t => accepts t target.test
  | none => false

private def verify (τ : Assignment) (σ : Assumptions) : List Entry → List (List Input) → Bool
  | [], [] => true
  | b :: bs, xs :: rest => passes τ (σ b.id).out b.body xs && verify τ σ bs rest
  | _, _ => false

def Scheme.check (s : Scheme) (ρ : Assignment) (w : Witness) : Bool :=
  verify (bind s.start ρ w.types) w.types s.entries w.nested

/-- Reference rule over actual types. No symbolic slot allocation, lookup
    of schemes, or freshening occurs on recursive calls. -/
def Typed (Δ : List Symbolic) (ms : List Member) (ρ : Assignment) (σ : Assumptions) :=
  ∀ m ∈ ms, Derives (fun _ => True)
    ((σ m.id).arg.ty :: (m.peers.map (fun j => (σ j).ty) ++ concrete ρ Δ))
    m.body (σ m.id).out.ty

theorem captured_fixed (Δ ρ σ) :
    concrete (bind (first Δ) ρ σ) Δ = concrete ρ Δ := by
  apply List.map_congr_left
  intro t ht
  apply eval_fixed
  intro i hi
  exact ite_eq_left (captured_lt (Δ := Δ) (List.mem_flatMap.mpr ⟨t, ht, hi⟩))

theorem arg_slot (n ρ σ i) : bind n ρ σ (n + 2*i) = (σ i).arg := by
  unfold bind
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  simp [show 2*i%2 = 0 by omega, show 2*i/2 = i by omega]

theorem signature_exact (n ρ σ i) :
    (signature n i).eval (bind n ρ σ) = (σ i).ty := by
  have out : bind n ρ σ (n + 2*i + 1) = (σ i).out := by
    unfold bind
    rw [ite_eq_right (by omega), Nat.add_assoc, Nat.add_sub_cancel_left]
    simp [show (2*i+1)/2 = i by omega]
  simp only [signature, Symbolic.eval, arg_slot, out, Signature.ty]

theorem environment_exact (m : Member) (Δ ρ σ) :
    concrete (bind (first Δ) ρ σ) (m.symbols (first Δ) Δ) =
      (σ m.id).arg.ty :: (m.peers.map (fun j => (σ j).ty) ++ concrete ρ Δ) := by
  have h := captured_fixed Δ ρ σ
  unfold concrete at h ⊢
  simp only [Member.symbols, List.map_cons, List.map_append, List.map_map, Function.comp_def,
    signature_exact, Symbolic.eval, arg_slot, h]

private theorem passes_exact (Δ e τ target) :
    (∃ xs, passes τ target (prepare Δ e) xs = true) ↔
      Derives (fun _ => True) (concrete τ Δ) e target.ty := by
  rw [synth_principal]
  unfold Fresh.Scheme.Instance
  apply exists_congr
  intro xs
  unfold passes
  rw [one_eq]
  cases (synth (concrete τ Δ) e).instantiate xs <;> simp [input_exact]

/-- Expose the check on a particular list of nested inputs, before
    quantifying over witnesses in block_exact. -/
theorem check_cons (Δ ρ σ) (m : Member) (ms xs ws) :
    (compile Δ (m :: ms)).check ρ ⟨σ, xs :: ws⟩ = true ↔
    (∃ t, (synth ((σ m.id).arg.ty :: (m.peers.map (fun j => (σ j).ty) ++ concrete ρ Δ))
      m.body).instantiate xs = some t ∧ accepts t (σ m.id).out.test = true) ∧
    (compile Δ ms).check ρ ⟨σ,ws⟩ = true := by
  change (passes (bind (first Δ) ρ σ) (σ m.id).out
    (prepare (m.symbols (first Δ) Δ) m.body) xs && (compile Δ ms).check ρ ⟨σ,ws⟩) = true ↔ _
  rw [Bool.and_eq_true, passes, one_eq, environment_exact]
  cases (synth ((σ m.id).arg.ty :: (m.peers.map (fun j => (σ j).ty) ++ concrete ρ Δ))
    m.body).instantiate xs <;> simp

/-- For every fixed joint recursive assumption, the compiled constraints
    have a solution exactly when every body has the required type. -/
theorem block_exact (Δ ms ρ σ) :
    (∃ ws, (compile Δ ms).check ρ ⟨σ, ws⟩ = true) ↔ Typed Δ ms ρ σ := by
  induction ms with
  | nil => exact ⟨fun _ => by simp [Typed], fun _ => ⟨[],rfl⟩⟩
  | cons m ms ih =>
    have head := passes_exact (m.symbols (first Δ) Δ) m.body
      (bind (first Δ) ρ σ) (σ m.id).out
    rw [environment_exact] at head
    rw [Typed, List.forall_mem_cons, ← head]
    constructor
    · rintro ⟨_ | ⟨xs,ws⟩, h⟩
      · contradiction
      · have both := Bool.and_eq_true_iff.mp (show passes (bind (first Δ) ρ σ)
            (σ m.id).out (prepare (m.symbols (first Δ) Δ) m.body) xs &&
            (compile Δ ms).check ρ ⟨σ,ws⟩ = true from h)
        exact ⟨⟨xs,both.1⟩, ih.mp ⟨ws,both.2⟩⟩
    · rintro ⟨⟨xs,ok⟩, tail⟩
      obtain ⟨ws,rest⟩ := ih.mpr tail
      exact ⟨xs :: ws, Bool.and_eq_true_iff.mpr ⟨ok,rest⟩⟩

abbrev Use := Nat × Witness
abbrev Goal := Nat × Ty

/-- Instantiate the entire block, then project the requested member. -/
def Scheme.instantiate (s : Scheme) (ρ : Assignment) (u : Use) : Option Ty :=
  if s.entries.any (fun b => b.id == u.1) && s.check ρ u.2 then
    some (u.2.types u.1).ty
  else none

def Scheme.run (s : Scheme) (ρ : Assignment) (rhs : Witness) (us : List Use) :=
  if s.check ρ rhs then us.mapM (s.instantiate ρ) else none

def Scheme.Admits (s : Scheme) (ρ : Assignment) (gs : List Goal) :=
  ∃ rhs us ts, s.run ρ rhs us = some ts ∧
    us.map Prod.fst = gs.map Prod.fst ∧ Fits ts (gs.map Prod.snd)

def Offers (Δ : List Symbolic) (ms : List Member) (ρ : Assignment) (g : Goal) :=
  g.1 ∈ ms.map Member.id ∧ ∃ σ, Typed Δ ms ρ σ ∧ Below (σ g.1).ty g.2

theorem instance_exact (Δ ms ρ i t) :
    (∃ w u, (compile Δ ms).instantiate ρ (i,w) = some u ∧ Below u t) ↔
      Offers Δ ms ρ (i,t) := by
  have mem : (compile Δ ms).entries.any (fun b => b.id == i) = true ↔
      i ∈ ms.map Member.id := by
    simp [compile, List.any_eq_true]
  simp only [Scheme.instantiate, Bool.and_eq_true, mem, Offers]
  constructor
  · rintro ⟨w,u,h,le⟩
    split at h
    · rename_i ok
      cases h
      exact ⟨ok.1, w.types, (block_exact _ _ _ _).mp ⟨_,ok.2⟩, le⟩
    · contradiction
  · rintro ⟨member, σ, typed, le⟩
    obtain ⟨ws, h⟩ := (block_exact _ _ _ _).mpr typed
    exact ⟨⟨σ,ws⟩, _, ite_eq_left ⟨member,h⟩, le⟩

private theorem uses_exact (Δ ms ρ gs) :
    (∃ us ts, List.mapM ((compile Δ ms).instantiate ρ) us = some ts ∧
      us.map Prod.fst = List.map Prod.fst gs ∧ Fits ts (gs.map Prod.snd)) ↔
      ∀ g ∈ gs, Offers Δ ms ρ g := by
  induction gs with
  | nil => exact ⟨fun _ => by simp, fun _ => ⟨[],[],rfl,rfl,.nil⟩⟩
  | cons g gs ih =>
    obtain ⟨i,t⟩ := g
    rw [List.forall_mem_cons, ← instance_exact, ← ih]
    constructor
    · rintro ⟨us, ts, run, ids, fits⟩
      cases us with
      | nil => contradiction
      | cons u us =>
        obtain ⟨j,w⟩ := u
        obtain ⟨rfl,tailIds⟩ := List.cons.inj ids
        cases fits with
        | cons le rest =>
          simp [List.mapM_cons, Option.bind_eq_some_iff] at run
          exact ⟨⟨w,_,run.1,le⟩, us, _, run.2, tailIds, rest⟩
    · rintro ⟨⟨w,u,h,le⟩, us,ts,run,ids,fits⟩
      exact ⟨(i,w) :: us, u :: ts, by simp [List.mapM_cons,h,run], by simp [ids], .cons le fits⟩

/-- A single shared environment, a mandatory check of the entire RHS,
    and a fresh joint recursive assumption for every external reference. -/
theorem let_exact (Δ ms ρ gs) :
    (compile Δ ms).Admits ρ gs ↔
      (∃ σ, Typed Δ ms ρ σ) ∧ ∀ g ∈ gs, Offers Δ ms ρ g := by
  rw [← uses_exact]
  constructor
  · rintro ⟨w,us,ts,run,ids,fits⟩
    unfold Scheme.run at run
    split at run
    · rename_i h
      exact ⟨⟨_,(block_exact _ _ _ _).mp ⟨_,h⟩⟩, us,ts,run,ids,fits⟩
    · contradiction
  · rintro ⟨⟨σ,typed⟩, us,ts,run,ids,fits⟩
    obtain ⟨ws,h⟩ := (block_exact _ _ _ _).mpr typed
    exact ⟨⟨σ,ws⟩, us,ts,by rw [Scheme.run, ite_eq_left h]; exact run, ids, fits⟩

/-- Forwarding the argument to the first recursive peer imposes both
    inequalities on the very same signatures used to check the peer. -/
theorem forward_call (Δ : List Symbolic) (ρ : Assignment) (σ : Assumptions) (i j peers) :
    Typed Δ [⟨i,j :: peers,.app (.var 1) (.var 0)⟩] ρ σ ↔
      Below (σ i).arg.ty (σ j).arg.ty ∧ Below (σ j).out.ty (σ i).out.ty := by
  simp only [Typed, List.forall_mem_singleton, List.map_cons, List.cons_append,
    Signature.ty, synth_principal, Fresh.Scheme.Instance, ← input_exact]
  simp [synth, Fresh.Scheme.instantiate, Raw.slots, generate, Output.run, Constraint.check,
    Symbolic.eval, accepts, any_ok, invoke]
  split <;> simp_all [input_exact, and_assoc]

/-- Returning the argument on one branch forces a lower bound on the
    result, in addition to the inequalities from the recursive call. -/
theorem return_or_forward (Δ : List Symbolic) (ρ : Assignment) (σ : Assumptions) (i j peers) :
    Typed Δ [⟨i,j :: peers,.branch (.lit .bool) (.var 0) (.app (.var 1) (.var 0))⟩] ρ σ ↔
      Below (σ i).arg.ty (σ j).arg.ty ∧ Below (σ i).arg.ty (σ i).out.ty ∧
        Below (σ j).out.ty (σ i).out.ty := by
  simp only [Typed, List.forall_mem_singleton, List.map_cons, List.cons_append,
    Signature.ty, synth_principal, Fresh.Scheme.Instance, ← input_exact]
  simp [synth, Fresh.Scheme.instantiate, Raw.slots, generate, Output.run, Constraint.check,
    Symbolic.eval, accepts, any_ok, invoke]
  split <;> simp_all [input_exact, and_assoc]
  simp [← input_exact, accepts]

/-- f x = if flag then x else h x, h y = f y. Projecting different
    members on two external uses works even though no one joint
    assumption can serve both requests when a is not below b. -/
theorem separate_instances (Δ : List Symbolic) (ρ : Assignment) (i j : Nat)
    (a b : Input) (apart : ¬ Below a.ty b.ty) :
    let ms : List Member :=
      [⟨i,[j],.branch (.lit .bool) (.var 0) (.app (.var 1) (.var 0))⟩,
       ⟨j,[i],.app (.var 1) (.var 0)⟩]
    let ti := Ty.arr a a.ty
    let tj := Ty.arr b b.ty
    (compile Δ ms).Admits ρ [(i,ti),(j,tj)] ∧
      ¬ ∃ σ, Typed Δ ms ρ σ ∧ Below (σ i).ty ti ∧ Below (σ j).ty tj := by
  intro ms ti tj
  have both (σ) : Typed Δ ms ρ σ ↔
      (Below (σ i).arg.ty (σ j).arg.ty ∧ Below (σ i).arg.ty (σ i).out.ty ∧
        Below (σ j).out.ty (σ i).out.ty) ∧
      (Below (σ j).arg.ty (σ i).arg.ty ∧ Below (σ i).out.ty (σ j).out.ty) := by
    rw [← return_or_forward Δ ρ σ i j [], ← forward_call Δ ρ σ j i []]
    simp [Typed, ms]
  have typable (x : Input) : Typed Δ ms ρ (fun _ => ⟨x,x⟩) :=
    (both _).mpr ⟨⟨.refl _,.refl _,.refl _⟩,⟨.refl _,.refl _⟩⟩
  constructor
  · rw [let_exact]
    refine ⟨⟨_,typable .any⟩, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩⟩
    · exact ⟨by simp [ms], _, typable a, .refl _⟩
    · exact ⟨by simp [ms], _, typable b, .refl _⟩
  · rintro ⟨σ,ok,hi,hj⟩
    obtain ⟨⟨_,returns,_⟩,_,forwards⟩ := (both σ).mp ok
    have arg := ((arrow_order _ _ _ _).mp hi).1
    have out := ((arrow_order _ _ _ _).mp hj).2
    exact apart fun d h => arg d (returns d (forwards d (out d h)))

end Fresh.RecBlock
