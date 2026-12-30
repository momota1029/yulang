import Yulang.WeakLower

/-!
# Incremental string evidence for indexed writes

During a sequence of forced string writes the probe graph is fixed.
Use the string bit of its existing lower table as a one-bit view. Every
stack item carries that bit only. Packed.pop forwards it on the transpose
exactly when the bit was absent, so even an old string fact can stop a walk.
The view and the final merge specify the relevant bits of each word.
Rust may keep the bit in place throughout.
-/
namespace Yulang.UnifiedInference.SccProjection.WeakDisplays.Delta

open Region (Lower)
open Kosaraju (reverse reverse_bounded reverse_path)

variable {g : Graph} {low : Nat → Lower} {roots : List Nat}
  {m : Nat} {r : Packed.Buffer 1}

/-- Positions receiving new string evidence, in initial stack order.
Each can be a write center or a previous value read by the splice. -/
def begin (g : Graph) (low : Nat → Lower) (roots : List Nat) : Packed.Buffer 1 :=
  ⟨(lower g low).map (fun w => BitVec.ofBool (w.getLsbD 2)), roots.map (·,1)⟩

private def seed (low : Nat → Lower) (roots : List Nat) (i : Nat) :=
  BitVec.ofBool ((encode (low i)).getLsbD 2 || decide (i ∈ roots))

private theorem initial_bit (ok : Bounded g) (i k : Nat) :
    (Packed.read (begin g low roots).table i).getLsbD k ↔
      k = 0 ∧ Packed.Has (reverse g) (encode ∘ low) i 2 := by
  rw [← Packed.solve_iff (reverse_bounded ok)]
  simp only [begin,lower,Packed.read,Array.getElem?_map]
  cases (Packed.solve (reverse g) (encode ∘ low)).table[i]? <;>
    simp [BitVec.getLsbD_ofBool]

private theorem size (ok : Bounded g) (low : Nat → Lower) :
    (lower g low).size = g.size := by
  have h := (Packed.begin_run (reverse g) (encode ∘ low)).execute (reverse_bounded ok)
    (Packed.limit 10 (reverse g))
  exact h.size.trans (Kosaraju.reverse_size _)

private theorem ready (ok : Bounded g) (inside : ∀ i ∈ roots, i < g.size) :
    Packed.Correct (reverse g) (seed low roots) (begin g low roots) := by
  refine ⟨by simp [begin,size ok],?_,?_,?_,?_⟩
  · intro x mem
    obtain ⟨i,hit,rfl⟩ := List.mem_map.mp mem
    simpa using inside i hit
  · rintro i k (seen|⟨w,mem,on⟩)
    · obtain ⟨rfl,j,hj,bit,path⟩ := (initial_bit ok i k).mp seen
      exact ⟨j,hj,by simp [seed,show (encode (low j)).getLsbD 2 from bit],path⟩
    · obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
      cases eq
      simp [BitVec.getLsbD_one] at on
      exact ⟨i,by simpa using inside i hj,by simp [seed,hj,on],.start⟩
  · intro i hi k bit
    simp [seed,BitVec.getLsbD_ofBool] at bit
    rcases bit with ⟨rfl,h|h⟩
    · exact .inl ((initial_bit ok i 0).mpr ⟨rfl,i,hi,h,.start⟩)
    · exact .inr ⟨1,List.mem_map.mpr ⟨i,h,rfl⟩,by decide⟩
  · intro i k bit j edge
    obtain ⟨zero,a,ha,on,path⟩ := (initial_bit ok i k).mp bit
    exact .inl ((initial_bit ok j k).mpr ⟨zero,a,ha,on,path.step edge⟩)

abbrev Run (g : Graph) (low : Nat → Lower) (roots : List Nat) :=
  Packed.Finishes (reverse g) (begin g low roots)

theorem terminates (ok : Bounded g) (low : Nat → Lower)
    (inside : ∀ i ∈ roots, i < g.size) :
    ∃ m r, Run g low roots m r := by
  obtain ⟨m,_,run⟩ := Packed.terminates (reverse_bounded ok) _
    (ready (low := low) ok inside) (Nat.le_refl _)
  exact ⟨m,_,run⟩

/-- A bit is present precisely when it was there already or a new
source is reachable by following suppliers from the queried port. -/
theorem reached (ok : Bounded g) (inside : ∀ i ∈ roots, i < g.size)
    (run : Run g low roots m r) (i : Nat) :
    (Packed.read r.table i).getLsbD 0 ↔ (Packed.read (lower g low) i).getLsbD 2 ∨
      ∃ j ∈ roots, Path g i j := by
  have h := (ready (low := low) ok inside).execute (reverse_bounded ok) m
  rw [run.exact.2 m (Nat.le_refl _)] at h
  rw [h.complete run.exact.1,lower,Packed.solve_iff (reverse_bounded ok)]
  simp only [Packed.Has,seed,BitVec.getLsbD_ofBool,Bool.and_eq_true,decide_eq_true_eq,
    true_and,Bool.or_eq_true,Function.comp_apply,Kosaraju.reverse_size,reverse_path ok]
  constructor
  · rintro ⟨j,lt,on|hit,p⟩
    · exact .inl ⟨j,lt,on,p⟩
    exact .inr ⟨j,hit,p⟩
  · rintro (⟨j,lt,on,p⟩|⟨j,hit,p⟩)
    · exact ⟨j,lt,.inl on,p⟩
    exact ⟨j,inside j hit,.inr hit,p⟩

def text : Lower := ⟨4,false,false⟩

/-- Preserve the raw numeric bits. Decoding canonicalizes them later. -/
def inject (x : Lower) : Lower := { x with scalars := x.scalars ||| text.scalars }

def add (low : Nat → Lower) (roots : List Nat) (i : Nat) :=
  if i ∈ roots then inject (low i) else low i

private theorem encoded (x : Lower) :
    encode (inject x) = encode x ||| BitVec.twoPow 10 2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  have eq : text.scalars = BitVec.twoPow 8 2 := rfl
  simp only [encode,inject,eq,BitVec.getLsbD_or,BitVec.getLsbD_append,BitVec.getLsbD_twoPow]
  split
  · rfl
  · have h : 2 ≠ k := by omega
    simp [h]

private theorem string_bit (k : Nat) : (BitVec.twoPow 10 2).getLsbD k ↔ k = 2 := by
  rw [BitVec.getLsbD_twoPow]
  simp only [Bool.and_eq_true,decide_eq_true_eq,show 2 < 10 by decide,true_and]
  exact eq_comm

private theorem added (low : Nat → Lower) (roots : List Nat) (i k : Nat) :
    (encode (add low roots i)).getLsbD k ↔
      (encode (low i)).getLsbD k ∨ i ∈ roots ∧ k = 2 := by
  by_cases hit : i ∈ roots
  · rw [add,ite_eq_left hit,encoded,BitVec.getLsbD_or,Bool.or_eq_true,string_bit]
    simp only [hit,true_and]
  · rw [add,ite_eq_right hit]; simp only [hit,false_and,or_false]

private theorem bit (ok : Bounded g) (inside : ∀ i ∈ roots, i < g.size) (i k : Nat) :
    (Packed.read (lower g (add low roots)) i).getLsbD k ↔
    (Packed.read (lower g low) i).getLsbD k ∨ k = 2 ∧ ∃ j ∈ roots, Path g i j := by
  simp only [lower,Packed.solve_iff (reverse_bounded ok),Packed.Has,Function.comp_apply,
    Kosaraju.reverse_size,reverse_path ok,added]
  constructor
  · rintro ⟨j,lt,on|⟨hit,eq⟩,p⟩
    · exact .inl ⟨j,lt,on,p⟩
    exact .inr ⟨eq,j,hit,p⟩
  · rintro (⟨j,lt,on,p⟩|⟨eq,j,hit,p⟩)
    · exact ⟨j,lt,.inl on,p⟩
    exact ⟨j,inside j hit,.inr ⟨hit,eq⟩,p⟩

private theorem added_bit (b : Bool) (k : Nat) :
    (if b then BitVec.twoPow 10 2 else 0).getLsbD k ↔ b ∧ k = 2 := by
  cases b
  · simp
  · exact (string_bit k).trans ⟨fun e => ⟨rfl,e⟩,And.right⟩

def patch (words : Array Mask) (r : Packed.Buffer 1) :=
  Array.ofFn (n := words.size) fun i =>
    words[i.val]'i.isLt ||| (if (Packed.read r.table i).getLsbD 0 then BitVec.twoPow 10 2 else 0)

private theorem patch_eq {a b : Array Mask} {hit : Nat → Prop}
    (size : a.size = b.size)
    (flag : ∀ i, (Packed.read r.table i).getLsbD 0 ↔ (Packed.read a i).getLsbD 2 ∨ hit i)
    (bits : ∀ i k, (Packed.read b i).getLsbD k ↔
      (Packed.read a i).getLsbD k ∨ k = 2 ∧ hit i) :
    patch a r = b := by
  apply Array.ext
  · exact Array.size_ofFn.trans size
  intro i hi hi'
  have old : i < a.size := by simpa [patch] using hi
  simp only [patch,Array.getElem_ofFn]
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  apply Bool.eq_iff_iff.mpr
  have lhs : Packed.read a i = a[i] := by simp [Packed.read,old]
  have rhs : Packed.read b i = b[i] := by simp [Packed.read,hi']
  rw [← rhs,bits,BitVec.getLsbD_or,Bool.or_eq_true,added_bit,flag,lhs]
  by_cases two : k = 2
  · subst k
    simp only [and_true,true_and,← or_assoc,or_self]
  · simp only [two,and_false,false_and]

/-- The merged ten-bit table is exactly a fresh propagation with the
string bit added at the sources. Thus another batch can use it directly. -/
theorem raw_table (ok : Bounded g) (inside : ∀ i ∈ roots, i < g.size)
    (run : Run g low roots m r) :
    patch (lower g low) r = lower g (add low roots) := by
  exact patch_eq (hit := fun i => ∃ j ∈ roots, Path g i j)
    ((size ok low).trans (size ok _).symm) (reached ok inside run) (bit ok inside)

def joined (low : Nat → Lower) (roots : List Nat) (i : Nat) :=
  if i ∈ roots then (low i).join text else low i

/-- Canonical queries agree even when joining the new evidence into
a local bound removes redundant numeric bits at that port. -/
theorem canonical (ok : Bounded g) (inside : ∀ i ∈ roots, i < g.size)
    (run : Run g low roots m r) (i : Nat) :
    supply (patch (lower g low) r) i = supply (lower g (joined low roots)) i := by
  rw [raw_table ok inside run]
  apply Lower.equal (normal ..) (normal ..)
  intro t
  rw [supply_iff ok,supply_iff ok]
  unfold Emits
  apply exists_congr
  intro j
  by_cases hit : j ∈ roots
  · have eq : (inject (low j)).join Lower.empty = (low j).join text := by
      simp [inject,Lower.join,Lower.empty,text]
    simp [add,joined,hit,← eq,Lower.has_join,Lower.has_empty]
  simp [add,joined,hit]

end Yulang.UnifiedInference.SccProjection.WeakDisplays.Delta
