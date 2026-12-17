import Yulang.UpperCost
import Yulang.StructuralSourceLimits

/-!
# From independent uses to a single bound

`original` is the reference judgment. For each use it joins the types
supplied by *all* reachable predecessors. It neither compresses demands
at one port nor inspects a propagated bound. `ground_iff` relates this
judgment to the scalar conflict check at every port. For arbitrary
structural instantiations `structural_iff` isolates the exact additional
condition at a port. `source_iff` transfers the result to strict syntax
whose uncombined demand sites pass the existing independent replay.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper

open Region (Lower)
open Structural.Core (Parameters Value tag supported output_inclusion mask_inclusion join join_le)
open Structural.Core.Source
open Structural.Core.Source.Replay (Limits scalar zero subset subset_iff maximum maximum_iff entails)
open StructuralBase (Subtype)
open InfiniteRowHygiene (Included)

abbrev Demands := Nat → List Lower

def Uses (g : Graph) (ds : Demands) (j : Nat) (a : Lower) :=
  ∃ i, i < g.size ∧ Path g i j ∧ a ∈ ds i

def bound (g : Graph) (ds : Demands) (j : Nat) := (solve g (combine ∘ ds)).read j

variable {g : Graph} {ds : Demands} {j : Nat} {n : Nat}

theorem bound_iff (ok : Bounded g) (ds : Demands) (j : Nat) (t : Option Lower.Tag) :
    Allows (bound g ds j) t ↔ ∀ a, Uses g ds j a → Allows (some a) t := by
  rw [bound,solve_iff ok]
  simp only [Required,Function.comp_apply,allows_combine]
  constructor
  · rintro h a ⟨i,hi,path,mem⟩
    exact h i hi path a mem
  · exact fun h i hi p a m => h a ⟨i,hi,p,m⟩

theorem normal_cost (ok : Bounded g)
    (valid : ∀ i, i < g.size → ∀ a ∈ ds i, a.scalars.toNat < 32 ∧ a.Normal) :
    ∃ p e, Run g (initial g (combine ∘ ds)) p e (solve g (combine ∘ ds)) ∧
      p ≤ 8 * g.size ∧ e ≤ 8 * Local.arcCount g := by
  apply linear (k := 7) ok
  intro i hi
  have h := valid i hi
  change Small 7 (combine (ds i))
  generalize ds i = xs at *
  unfold combine
  suffices ∀ c : Cap, Small 7 c →
      Small 7 (xs.foldl (fun u x => meet u (some x)) c) from
    this none (by simp [Small])
  clear valid
  induction xs with
  | nil => exact fun _ a => a
  | cons x xs ih =>
    intro c small
    apply ih (fun a y => h a (.tail _ y))
    obtain ⟨bits,norm⟩ := h x List.mem_cons_self
    cases c with
    | none => intro a eq; cases eq; exact score_known bits norm
    | some y =>
      intro a eq
      cases eq
      by_cases e : meetLower y x = y
      · rw [e]; exact small _ rfl
      exact Nat.le_trans (Nat.le_of_lt (loss y x e)) (small _ rfl)

/-- The interface to the existing structural judgment. The empty cap
does not impose even a "must be scalar" condition. -/
def Admits (v : Value n) (u : Cap) :=
  ∀ a, u = some a → Subtype Included v (scalar a)

theorem ground_at (ok : Bounded g) (ds : Demands) (j : Nat) (x : Lower) :
    Admits (scalar (n := n) x) (bound g ds j) ↔
      ∀ a, Uses g ds j a → Subtype Included (scalar (n := n) x) (scalar a) := by
  have h (c : Cap) : Admits (scalar (n := n) x) c ↔
      ∀ b, x.Has (tag b) → Allows c (some (tag b)) := by
    cases c <;> simp [Admits,Allows,scalar,output_inclusion]
  rw [h]
  simp only [bound_iff ok,scalar,output_inclusion]
  exact ⟨fun f a m b t => f b t a m,fun f b t a m => f a m b t⟩

/-- All uses are checked separately against a join of actual suppliers.
This deliberately slow reference traverses the original graph per use. -/
def original (g : Graph) (ds : Demands) (v : Nat → Value n) :=
  ∀ i, i < g.size → ∀ a ∈ ds i, Subtype Included
    (join ((Replay.scan g.toList i).map v)) (scalar a)

theorem original_iff (ok : Bounded g) (ds : Demands) (v : Nat → Value n) :
    original g ds v ↔ ∀ j, j < g.size → ∀ a, Uses g ds j a →
      Subtype Included (v j) (scalar a) := by
  simp only [original,join_le,List.forall_mem_map,Replay.scan_iff]
  constructor
  · rintro h j _ a ⟨i,hi,p,m⟩
    exact h i hi a m j p
  · exact fun h i hi a m j p => h j (p.lt ok hi) a ⟨i,hi,p,m⟩

def pass (lo : Lower) (c : Cap) : Bool :=
  match c with
  | none => true
  | some u => decide (meetLower lo u = lo)

theorem pass_iff {x : Lower} (norm : x.Normal) (supportedX : supported x) (c : Cap) :
    pass x c ↔ Admits (scalar (n := n) x) c := by
  cases c with
  | none => simp [pass,Admits]
  | some u =>
    simp only [pass,decide_eq_true_eq,fits norm,Admits,Option.some.injEq,
      forall_eq',scalar,mask_inclusion (zero n) supportedX]

/-- The scalar failure predicate in check_bounds, independent of the
ordering of other diagnostics and without a premise on the upper masks. -/
theorem ground_iff (ok : Bounded g) (ds : Demands) (lo : Nat → Lower)
    (valid : ∀ j, j < g.size → (lo j).Normal ∧ supported (lo j)) :
    (∀ j, j < g.size → pass (lo j) (bound g ds j)) ↔
      original g ds (fun j => scalar (n := n) (lo j)) := by
  rw [original_iff ok]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hi
  exact (pass_iff (n := n) (valid j hi).1 (valid j hi).2 _).trans (ground_at ok ds j _)

/-- An executable form of the exact criterion. Keep original masks
even when several uses are already at the same vertex. -/
def clients (g : Graph) (ds : Demands) : Limits :=
  (List.range g.size).flatMap fun i =>
    (ds i).flatMap fun a => (Replay.scan g.toList i).map (·,a)

theorem clients_iff (g : Graph) (ds : Demands) (j : Nat) (a : Lower) :
    (j,a) ∈ clients g ds ↔ Uses g ds j a := by
  simp only [clients,List.mem_flatMap,List.mem_range,List.mem_map,Replay.scan_iff,
    Prod.mk.injEq,Uses]
  constructor
  · rintro ⟨i,h,_,m,_,p,rfl,rfl⟩; exact ⟨i,h,p,m⟩
  · rintro ⟨i,h,p,m⟩; exact ⟨i,h,a,m,j,p,rfl,rfl⟩

def Least (g : Graph) (ds : Demands) (j : Nat) :=
  (∀ a, ¬ Uses g ds j a) ∨ ∃ a, Uses g ds j a ∧ ∀ b, Uses g ds j b → subset a b

theorem sound (ok : Bounded g) (v : Value n) (yes : Admits v (bound g ds j)) :
    ∀ a, Uses g ds j a → Subtype Included v (scalar a) := by
  intro a mem
  cases e : bound g ds j with
  | none =>
    have bad := (bound_iff ok ds j none).mp (by rw [e]; trivial) a mem
    contradiction
  | some b =>
    have r : Admits (scalar (n := n) b) (bound g ds j) := by
      simp [Admits,e,Subtype.refl]
    exact .trans (yes _ e) ((ground_at ok ds j b).mp r a mem)

theorem structural_iff (ok : Bounded g) (ds : Demands) (j : Nat) :
    (∀ v : Value n, Admits v (bound g ds j) ↔
      ∀ a, Uses g ds j a → Subtype Included v (scalar a)) ↔ Least g ds j := by
  constructor
  · intro all
    cases e : bound g ds j with
    | none =>
      left
      exact fun a m => (bound_iff ok ds j none).mp (by rw [e]; trivial) a m
    | some b =>
      let greatest := (maximum (n := n) (clients g ds) j).1
      have v : Admits greatest (bound g ds j) := (all greatest).mpr <| by
        simpa only [clients_iff] using
          (maximum_iff (clients g ds) j greatest).mp (.refl _)
      obtain ⟨a,m,sub⟩ := (entails (clients g ds) j b).mp (v _ e)
      have aFits : Admits (scalar (n := n) a) (bound g ds j) := by
        simp only [Admits,e,Option.some.injEq,forall_eq',scalar,output_inclusion]
        exact (subset_iff _ _).mp sub
      refine .inr ⟨a,(clients_iff _ _ _ _).mp m,fun c u => (subset_iff _ _).mpr ?_⟩
      exact (output_inclusion _ _ _).mp ((ground_at ok ds j a).mp aFits c u)
  · intro least v
    refine ⟨sound ok v,fun uses b e => ?_⟩
    rcases least with empty|⟨a,m,sub⟩
    · have no := (bound_iff ok ds j none).mpr (fun a u => (empty a u).elim)
      rw [e] at no
      contradiction
    have aFits : Admits (scalar (n := n) a) (bound g ds j) := (ground_at ok ds j a).mpr
      fun c u => (output_inclusion _ _ _).mpr ((subset_iff _ _).mp (sub c u))
    exact .trans (uses a m) (aFits b e)

/-- Independent variables at every port force exactly the local
criterion. For necessity, set every other supplier to bottom. -/
theorem assignments_iff (ok : Bounded g) (ds : Demands) :
    (∀ v : Nat → Value n, (∀ j, j < g.size → Admits (v j) (bound g ds j)) ↔
      original g ds v) ↔ ∀ j, j < g.size → Least g ds j := by
  constructor
  · intro all j hj
    apply (structural_iff (n := n) ok ds j).mp
    intro v
    refine ⟨sound ok v,?_⟩
    intro here
    let val : Nat → Value n := fun i => if i = j then v else .bottom
    have orig : original g ds val := (original_iff ok _ _).mpr <| by
      intro i _ a use
      unfold val
      split
      · rename_i e; subst i; exact here a use
      · exact .bottom _
    simpa [val] using (all val).mpr orig j hj
  · intro all v
    rw [original_iff ok]
    exact forall_congr' fun j => forall_congr' fun hj =>
      (structural_iff ok ds j).mpr (all j hj) (v j)

def perPort (events : Limits) : Demands := fun i =>
  events.filterMap fun (j,a) => if j = i then some a else none

theorem perPort_iff (events : Limits) (i : Nat) (a : Lower) :
    a ∈ perPort events i ↔ (i,a) ∈ events := by
  simp only [perPort,List.mem_filterMap,Prod.exists]
  constructor
  · rintro ⟨j,b,mem,hit⟩
    split at hit
    · rename_i e; cases hit; subst j; exact mem
    contradiction
  · intro h; exact ⟨i,a,h,by simp⟩

open Replay (Trial tagged direct direct_iff Realizes Satisfies)
open Structural.Core.Call (Op)
open ArrowPackets (Machine)

/-- `direct` compares original demand sites to the syntax, without
reading propagated caps. This result does not posit a matching solver
output. It does require a bounded original graph and successful replay. -/
theorem source_iff {Atom : Type} (M : Machine n Op Atom) (e : Expr Atom)
    {d : Trial} (units : List Nat) (events : Limits) (source : Realizes M e d)
    (checked : direct d units events) (ok : Bounded d.graph.before.toArray) :
    (∀ ρ : Parameters n,
      (∀ x ∈ d.scope.inputs.map Prod.fst,
        Admits (ρ x).1 (bound d.graph.before.toArray (perPort events) x)) ↔
      Satisfies (Replay.constraints d.scope units (tagged M.tag e)) ρ) ↔
      ∀ x ∈ d.scope.inputs.map Prod.fst,
        Least d.graph.before.toArray (perPort events) x := by
  obtain ⟨valid,sites⟩ := (direct_iff M e units events source).mp checked
  have facts (x : Nat) (a : Lower) :
      (x,a) ∈ Replay.constraints d.scope units (tagged M.tag e) ↔
        x ∈ d.scope.inputs.map Prod.fst ∧ Uses d.graph.before.toArray (perPort events) x a := by
    rw [sites]
    apply and_congr_right
    intro _
    simp only [Uses,perPort_iff,List.size_toArray]
    exact ⟨fun ⟨i,m,p⟩ => ⟨i,(valid i a m).1.1,p,m⟩, fun ⟨i,_,p,m⟩ => ⟨i,m,p⟩⟩
  constructor
  · intro all x hx
    apply (structural_iff (n := n) ok _ x).mp
    intro v
    refine ⟨sound ok v,?_⟩
    intro here
    let ρ : Parameters n := fun i => (if i = x then v else .bottom,InfiniteRowHygiene.emptyRow)
    have sat : Satisfies (Replay.constraints d.scope units (tagged M.tag e)) ρ := by
      intro i a mem
      dsimp only [ρ]
      split
      · rename_i eq; subst i; exact here a ((facts _ _).mp mem).2
      · exact .bottom _
    simpa [ρ] using (all ρ).mpr sat x hx
  · intro least ρ
    constructor
    · intro h i a mem
      obtain ⟨name,use⟩ := (facts i a).mp mem
      exact sound ok _ (h i name) a use
    · intro h i name
      exact ((structural_iff ok _ i).mpr (least i name) _).mpr fun a u =>
        h i a ((facts i a).mpr ⟨name,u⟩)

end Yulang.UnifiedInference.SccProjection.Upper
