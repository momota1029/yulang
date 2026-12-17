import Yulang.WeakKeys
import Yulang.BoundaryShape

/-!
A named record domain has a port for the caller and a different port
for the declared domain. The weak binding shares the latter. Recover
its formal leaves from the *stored type*, not from arbitrary reachable
predecessors (which may include defaults and results).

The input is the arrow/product fragment of one stored type, with its
owner and the table relating local input slots to opened graph ports.
The Rust replay supplies that fragment separately from its walk. Other
type formers are opaque here. The theorem does not identify owners in
source code or prove that opening populated the table correctly.
-/
namespace Yulang.UnifiedInference.SccProjection.WeakFields

open Region (Lower)

structure Shape where
  ports : List BoundaryShape.Port
  labels : List (Nat × Nat)
  owner : Nat
  shared : List ((Nat × Nat) × Nat)

def Exposed (d : Shape) (p : Nat) : Prop :=
  ∃ i slot, BoundaryShape.Path (BoundaryShape.InterfaceEdge d.ports) (0,true) (i,false) ∧
    d.labels.lookup i = some slot ∧ d.shared.lookup (d.owner,slot) = some p

private def target (d : Shape) (c : Nat) : Option Nat :=
  if c % 2 = 1 then
    (d.labels.lookup (c / 2)).bind fun slot => d.shared.lookup (d.owner,slot)
  else none

def check (d : Shape) (order actual : List Nat) :=
  BoundaryShape.checkRoot d.ports 0 order &&
    decide (order.filterMap (target d) = actual)

variable {d : Shape} {order ids : List Nat}

/-- Every recovered formal has a negative path and shares that
binding's own slot. Every such slot is recovered. -/
theorem precise (h : check d order ids) (p : Nat) : p ∈ ids ↔ Exposed d p := by
  obtain ⟨root,values⟩ := (Bool.and_eq_true _ _).mp h
  rw [← of_decide_eq_true values, List.mem_filterMap]
  constructor
  · rintro ⟨c,mem,hit⟩
    unfold target at hit
    split at hit
    · rename_i odd
      obtain ⟨slot,lbl,put⟩ := Option.bind_eq_some_iff.mp hit
      refine ⟨c/2,slot,(BoundaryShape.root_exact root _).mp ?_,lbl,put⟩
      have eq : BoundaryShape.code (c/2,false) = c := by simp [BoundaryShape.code]; omega
      rwa [eq]
    · contradiction
  · rintro ⟨i,slot,path,lbl,put⟩
    refine ⟨_,(BoundaryShape.root_exact root _).mpr path,?_⟩
    have odd : (2*i+1) % 2 = 1 := by omega
    have div : (2*i+1) / 2 = i := by omega
    simp [target, BoundaryShape.code, odd, div, lbl, put]

/-- Sharing in the type graph cannot cause repeated visits at one sign. -/
theorem bounded (h : check d order ids) : order.length ≤ 2 * d.ports.length := by
  obtain ⟨root,_⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨small,sound⟩ := (Bool.and_eq_true _ _).mp root
  have sub : order ⊆ List.range (2 * d.ports.length) := by
    intro c mem
    exact List.mem_range.mpr (of_decide_eq_true ((List.all_eq_true.mp small) c mem))
  simpa using (ReachCertificate.nodup_of_check sound).length_le_of_subset sub

/-- The module can contain several independent stored bindings.
The union may be deduplicated and enumerated in any order. -/
abbrev Sample := Shape × List Nat × List Nat
private def same (xs ys : List Nat) :=
  xs.all ys.contains && ys.all xs.contains

private theorem equal {xs ys : List Nat} (h : same xs ys) (i : Nat) :
    i ∈ xs ↔ i ∈ ys := by
  simp [same,List.all_eq_true] at h
  exact ⟨h.1 _ ,h.2 _⟩

def collect (types : List Sample) (roots : List Nat) :=
  types.all (fun t => check t.1 t.2.1 t.2.2) &&
    same roots (types.flatMap fun t => t.2.2)

theorem collected {types : List Sample} {roots : List Nat} (h : collect types roots) (p : Nat) :
    p ∈ roots ↔ ∃ t ∈ types, Exposed t.1 p := by
  obtain ⟨walks,union⟩ := (Bool.and_eq_true _ _).mp h
  rw [equal union, List.mem_flatMap]
  have valid := List.all_eq_true.mp walks
  exact ⟨fun ⟨t,mem,atT⟩ => ⟨t,mem,(precise (valid t mem) _).mp atT⟩,
    fun ⟨t,mem,exp⟩ => ⟨t,mem,(precise (valid t mem) _).mpr exp⟩⟩

/-- A weak variable can acquire a product after opening. Only actual
tuple coordinates, required and optional named fields are inputs. No
flow edge, default expression or dictionary result is followed. -/
abbrev Products := Array (List (Nat × Bool × Bool × Bool))

def children (g : Products) (i : Nat) : List Nat :=
  (g[i]?.getD []).filterMap fun (j,tuple,required,optional) =>
    if tuple || required || optional then some j else none

def Member (types : List Sample) (g : Products) (p : Nat) :=
  ∃ t ∈ types, ∃ r, Exposed t.1 r ∧
    BoundaryShape.Path (fun i j => j ∈ children g i) r p

structure Walk where
  types : List Sample
  roots : List Nat
  parts : Products
  seen : List Nat

def expanded (w : Walk) :=
  collect w.types w.roots && ReachCertificate.check (children w.parts) w.roots w.seen &&
    w.seen.all (fun i => decide (i < w.parts.size))

theorem members {w : Walk} (ok : expanded w) (p : Nat) :
    p ∈ w.seen ↔ Member w.types w.parts p := by
  obtain ⟨both,_⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨types,walk⟩ := (Bool.and_eq_true _ _).mp both
  rw [ReachCertificate.exact_of_check walk]
  constructor
  · intro reached
    induction reached with
    | seed mem =>
      obtain ⟨t,atT,neg⟩ := (collected types _).mp mem
      exact ⟨t,atT,_,neg,.start⟩
    | step _ edge ih =>
      obtain ⟨t,atT,r,neg,path⟩ := ih
      exact ⟨t,atT,r,neg,.step path edge⟩
  · rintro ⟨t,atT,r,neg,path⟩
    induction path with
    | start => exact .seed ((collected types _).mpr ⟨t,atT,neg⟩)
    | step _ edge ih => exact .step ih edge

theorem linear {w : Walk} (ok : expanded w) : w.seen.length ≤ w.parts.size := by
  obtain ⟨both,small⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨_,walk⟩ := (Bool.and_eq_true _ _).mp both
  have sub : w.seen ⊆ List.range w.parts.size := by
    intro i mem
    exact List.mem_range.mpr (of_decide_eq_true ((List.all_eq_true.mp small) i mem))
  simpa using (ReachCertificate.nodup_of_check walk).length_le_of_subset sub

def inputs (w : Walk) (openIds annotated actual : List Nat) :=
  expanded w &&
    same actual ((openIds ++ w.seen).filter fun p => !annotated.contains p)

def Eligible (s : WeakKeys.Input) (w : Walk) (openIds annotated : List Nat) (p : Nat) :=
  Path s.g s.src p ∧ p ∈ s.shared ∧
    ((p ∈ openIds ∨ Member w.types w.parts p) ∧ p ∉ annotated) ∧
    ∃ t, WeakDisplays.Emits s.g s.low p t

variable {s : WeakKeys.Input} {w : Walk} {openIds annotated : List Nat}

theorem pinned (h : inputs w openIds annotated s.formal) (p : Nat) :
    WeakKeys.Pin s p ↔ Eligible s w openIds annotated p := by
  obtain ⟨exp,res⟩ := (Bool.and_eq_true _ _).mp h
  simp [WeakKeys.Pin, Eligible, equal res, members exp, or_and_right]

/-- Merely having a default cannot create a cap on a port with no
evidence. The chosen caps still contain exactly the supplied tags. -/
theorem applied {b : Fresh.Base} {out : WeakKeys.Caps}
    (walk : inputs w openIds annotated s.formal)
    (ok : WeakKeys.check s b (some out)) (p : Nat) (x : Lower) :
    (p,x) ∈ out ↔ Eligible s w openIds annotated p ∧ x.Normal ∧
      ∀ t, x.Has t ↔ WeakDisplays.Emits s.g s.low p t := by
  rw [WeakKeys.applied ok, pinned walk]

end Yulang.UnifiedInference.SccProjection.WeakFields
