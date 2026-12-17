import Yulang.WeakDisplays
import Yulang.RustPacked

/-!
# Weak dictionaries with two terminating stack loops

The bounded algorithm in `resolve` uses bounds on the number of
transitions. The port implementation has no such counters. `execute_iff`
characterizes all its terminating runs and supplies one with a linear
bound. `compatible` is independent of the pop orders.
-/
namespace Yulang.UnifiedInference.SccProjection.WeakDisplays.Rust

open Region (Lower)
open Upper (Cap)
open Upper.History (get)
open Kosaraju (reverse)

def union (a b : Lower) : Lower :=
  ⟨a.scalars ||| b.scalars, a.unit || b.unit, a.range || b.range⟩

theorem bits (x y : Mask) : raw (x ||| y) = union (raw x) (raw y) := by
  simp only [raw,union,BitVec.setWidth_or,BitVec.getLsbD_or]

theorem raw_inverse : ∀ w : Mask, encode (raw w) = w := by decide +kernel

theorem union_eq (x y : Lower) :
    encode (union x y) = encode x ||| encode y := by
  have same := bits (encode x) (encode y)
  rw [unpack,unpack] at same
  rw [← same,raw_inverse]

/-- An existing cap is left in place. A new cap uses the same meet as
the ordinary upper-bound pass. This is the only write per position. -/
def install (ws : Array Mask) (c : Array Cap) (i : Nat) :=
  if (get c i).isSome then c
  else c.modify i (fun x => Upper.meet x (some (supply ws i)))

theorem install_eq (ws : Array Mask) : install ws = put ws := by
  funext c i
  apply Array.ext_getElem?
  intro j
  by_cases eq : i = j
  · subst j
    unfold install
    rw [put_get]
    cases h : c[i]? with
    | none => simp [Upper.History.get,h,Array.getElem?_modify]
    | some v => cases v <;> simp [Upper.History.get,h,Array.getElem?_modify,Upper.meet]
  · unfold install
    split <;> simp [put_get,eq,Array.getElem?_modify]

abbrev First (g : Graph) (low : Nat → Lower) :=
  PackedDispatch.Rust.Run (reverse g) (Packed.initial (reverse g) (encode ∘ low))

def Second (g : Graph) (c : Array Cap) (d : Demands) (ws : Array Mask) :=
  Upper.Rust.Loop g (Upper.initial g (get (d.ids.foldl (install ws) c)))

abbrev Result := Except Role (Array Cap)

inductive Execute (g : Graph) (low : Nat → Lower) (c : Array Cap) (d : Demands) :
    Nat → List Nat → Result → Prop where
  | reject {p w r} : First g low p w → problem w.table c d = some r →
      Execute g low c d p [] (.error r)
  | accept {p w ids r} : First g low p w → problem w.table c d = none →
      Second g c d w.table ids r → Execute g low c d p ids (.ok r.table)

variable {g : Graph} (ok : Bounded g) {low : Nat → Lower} {c : Array Cap} {d : Demands}
    {p : Nat} {ids : List Nat} {out : Result}

include ok in
theorem first_eq {w : Packed.Buffer 10} (h : First g low p w) :
    w.table = lower g low := by
  obtain ⟨q,_,run⟩ := cost ok low
  have left := (PackedDispatch.Rust.finishes_iff.mp h).exact.2 (p+q) (by omega)
  have right := run.exact.2 (p+q) (by omega)
  exact congrArg Packed.Buffer.table (left.symm.trans right)

include ok in
theorem complete (h : Execute g low c d p ids out) :
    resolve g low c d = out := by
  cases h with
  | reject run bad => rw [resolve,← first_eq ok run]; simp [bad]
  | accept run good loop =>
    unfold Second at loop
    rw [install_eq] at loop
    rw [resolve,← first_eq ok run]
    simp [good,loop.result ok,publish,stage]

def Work (g : Graph) (p : Nat) (ids : List Nat) :=
  p ≤ g.size + 10 * Local.arcCount g ∧
  ids.length ≤ 12 * g.size ∧ Upper.Rust.reads g ids ≤ 12 * Local.arcCount g

include ok in
theorem execute_iff :
    (∃ p ids, Execute g low c d p ids out ∧ Work g p ids) ↔ resolve g low c d = out := by
  constructor
  · rintro ⟨p,ids,h,_⟩; exact complete ok h
  · rintro rfl
    obtain ⟨p,hp,run⟩ := cost ok low
    have fst : First g low p _ := PackedDispatch.Rust.finishes_iff.mpr run
    cases h : problem (lower g low) c d with
    | some r =>
      rw [resolve]; simp only [h]
      exact ⟨p,[],.reject fst h,hp,Nat.zero_le _,Nat.zero_le _⟩
    | none =>
      let seed := get (stage (lower g low) c d.ids)
      obtain ⟨_,_,r,a,b⟩ := Upper.linear ok (Upper.all_low g seed)
      obtain ⟨ids,loop,rfl,rfl⟩ := (Upper.Rust.loop_iff _ _).mp r
      rw [resolve]; simp only [h]
      refine ⟨p,ids,.accept fst h ?_,hp,a,b⟩
      unfold Second
      rw [install_eq]
      exact loop

include ok in
theorem compatible (sz : c.size = g.size) {a : Array Cap}
    (h : Execute g low c d p ids (.ok a)) :
    (∀ j, j < g.size → ∀ t, (low j).Has t → Upper.Allows (get a j) (some t)) ↔
      Compatible g low c :=
  consistent_iff ok low c d sz (complete ok h)

theorem unique {a b : Result} {q : Nat} {js : List Nat}
    (h : Execute g low c d p ids a) (k : Execute g low c d q js b) :
    p = q ∧ ids = js ∧ a = b := by
  cases h with
  | reject l first =>
    cases k with
    | reject r other =>
      obtain ⟨rfl,rfl⟩ := PackedDispatch.Rust.Run.unique l r
      rw [first] at other
      cases other
      exact ⟨rfl,rfl,rfl⟩
    | accept r other _ =>
      obtain ⟨rfl,rfl⟩ := PackedDispatch.Rust.Run.unique l r
      rw [first] at other
      contradiction
  | accept l first loop =>
    cases k with
    | reject r other =>
      obtain ⟨rfl,rfl⟩ := PackedDispatch.Rust.Run.unique l r
      rw [first] at other
      contradiction
    | accept r _ second =>
      obtain ⟨rfl,rfl⟩ := PackedDispatch.Rust.Run.unique l r
      obtain ⟨rfl,rfl⟩ := Upper.Rust.Loop.unique loop second
      exact ⟨rfl,rfl,rfl⟩

include ok in
theorem bounded (h : Execute g low c d p ids out) : Work g p ids := by
  obtain ⟨_,_,other,bound⟩ := (execute_iff ok).mpr (complete ok h)
  obtain ⟨rfl,rfl,_⟩ := unique h other
  exact bound

include ok in
/-- Two traversal orders may check different lists of exposed uses.
The contents of the published array and the diagnostic agree. -/
theorem independent {e : Demands} {q : Nat} {js : List Nat} {b : Result}
    (same : d.Equivalent e) (h : Execute g low c d p ids out)
    (k : Execute g low c e q js b) : out = b :=
  (complete ok h).symm.trans ((order low c d e same).trans (complete ok k))

end Yulang.UnifiedInference.SccProjection.WeakDisplays.Rust
