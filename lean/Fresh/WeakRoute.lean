import Fresh.MonoIndex

/-! A resolved sequence of computations and aliases. Bindings can shadow
    earlier names. A computation allocates one fresh weak center and an
    alias only forwards the original center. Use sites may fix its type. -/
namespace Fresh.Weak
open Mono (Index)
open Mono.Index (height)

inductive Source (A : Type) where
  | build (a : A)
  | alias (name : Nat)
  deriving Repr, DecidableEq

structure Binding (A T : Type) where
  name : Nat
  rhs : Source A
  target : Option T := none
  deriving Repr, DecidableEq

structure File (A T : Type) where
  body : List (Binding A T)
  result : Nat
  deriving Repr, DecidableEq

structure Bundle (A T : Type) where
  jobs : List (Nat × A)
  demands : List (Nat × T)
  result : Nat
  deriving Repr, DecidableEq

abbrev Names := Nat → Option Nat

variable {A T : Type}

def shadow (g : Names) (x i : Nat) : Names := fun y => if y = x then some i else g y

def ask (i : Nat) (t : Option T) (ds : List (Nat × T)) :=
  match t with
  | none => ds
  | some a => (i,a)::ds

/-- Judgement over a lexical environment. A reference on the right of
    an alias must resolve in the environment *before* shadowing. -/
inductive Resolves (last : Nat) :
    Names → Nat → List (Binding A T) → Bundle A T → Prop where
  | done : g last = some i → Resolves last g n [] ⟨[],[],i⟩
  | build : Resolves last (shadow g x n) (n+1) rest out →
      Resolves last g n (⟨x,.build a,t⟩::rest)
        ⟨(n,a)::out.jobs,ask n t out.demands,out.result⟩
  | alias : g y = some i → Resolves last (shadow g x i) n rest out →
      Resolves last g n (⟨x,.alias y,t⟩::rest)
        ⟨out.jobs,ask i t out.demands,out.result⟩

/-- Count the actual index nodes touched even on a missing reference. -/
def route (last : Nat) (g : Index Nat) (n : Nat) :
    List (Binding A T) → Option (Bundle A T) × Nat
  | [] =>
    let r := g.readMetered last
    (r.1.map fun i => ⟨[],[],i⟩,r.2)
  | ⟨x,.build a,t⟩::rest =>
    let w := g.writeMetered x n
    let r := route last w.1 (n+1) rest
    (r.1.map fun b => ⟨(n,a)::b.jobs,ask n t b.demands,b.result⟩,w.2 + r.2)
  | ⟨x,.alias y,t⟩::rest =>
    let r := g.readMetered y
    match r.1 with
    | none => (none,r.2)
    | some i =>
      let w := g.writeMetered x i
      let l := route last w.1 n rest
      (l.1.map fun b => ⟨b.jobs,ask i t b.demands,b.result⟩,r.2 + (w.2 + l.2))

theorem update (g : Index Nat) (x i) :
    (g.write x i).read = shadow g.read x i := by funext y; simp [shadow]

theorem route_exact (last g n) (bs : List (Binding A T)) (out) :
    (route last g n bs).1 = some out ↔ Resolves last g.read n bs out := by
  induction bs generalizing g n out with
  | nil =>
    simp only [route,Index.readMetered_fst,Option.map_eq_some_iff]
    constructor
    · rintro ⟨i,h,rfl⟩; exact .done h
    · intro h; cases h; exact ⟨_,by assumption,rfl⟩
  | cons b bs ih =>
    obtain ⟨x,src,t⟩ := b
    cases src with
    | build a =>
      simp only [route,Index.writeMetered_eq,Option.map_eq_some_iff,ih,update]
      constructor
      · rintro ⟨_,h,rfl⟩; exact .build h
      · intro h; cases h; exact ⟨_,by assumption,rfl⟩
    | alias y =>
      simp only [route,Index.readMetered_fst,Index.writeMetered_eq]
      cases e : g.read y with
      | none =>
        constructor
        · intro h; contradiction
        · intro h; cases h; simp_all
      | some i =>
        simp only [Option.map_eq_some_iff,ih,update]
        constructor
        · rintro ⟨_,h,rfl⟩; exact .alias e h
        · intro h
          cases h with
          | alias ref tail =>
            cases Option.some.inj (e.symm.trans ref)
            exact ⟨_,tail,rfl⟩

def Binding.budget (b : Binding A T) : Nat :=
  height b.name + match b.rhs with
    | .build _ => 0
    | .alias y => height y

theorem route_cost (last g n) (bs : List (Binding A T)) :
    (route last g n bs).2 ≤ (bs.map Binding.budget).sum + height last := by
  induction bs generalizing g n with
  | nil => simpa [route, Index.readCost] using g.readCost_le last
  | cons b bs ih =>
    obtain ⟨x,src,t⟩ := b
    cases src with
    | build a =>
      simp only [route,Index.writeMetered_eq,List.map_cons,List.sum_cons,Binding.budget]
      have := ih (g.write x n) (n+1)
      omega
    | alias y =>
      have h := g.readCost_le y
      unfold Index.readCost at h
      simp only [route,Index.writeMetered_eq,List.map_cons,List.sum_cons,Binding.budget]
      split
      · dsimp only; omega
      next i _ =>
        have := ih (g.write x i) n
        dsimp only
        omega

def File.resolve (f : File A T) := (route f.result .empty 0 f.body).1
def File.Routes (f : File A T) (out) := Resolves f.result (fun _ => none) 0 f.body out

theorem File.resolved (f : File A T) (out) : f.resolve = some out ↔ f.Routes out :=
  route_exact ..

end Fresh.Weak
