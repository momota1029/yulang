import Fresh.IntervalPairWitness
import Fresh.IntervalMemoSolver

/-! §4.1. Lift the primitive order through covariant fields, invariant
    constructors, and contravariant arrow domains. The solver only needs
    equality at its leaves. A private covariant field represents each
    level of the numeric chain. -/
namespace Fresh.Interval.Numeric
open Refine
abbrev Labels := Rigid.Labels

def Le (v : Labels) : Input → Input → Prop
  | _, .any => True
  | .atom a, .atom b => Base.below a b
  | .field k a, .field l b => k = l ∧ (if v k then a = b else Le v a b)
  | .arr a b, .arr c d => Le v c a ∧ Le v b d
  | _, _ => False
termination_by x y => sizeOf x + sizeOf y
decreasing_by all_goals simp <;> omega

def Sat (v : Labels) (cs : Constraints) (ρ : Assignment) :=
  ∀ a b, (a,b) ∈ cs → Le v (a.read ρ) (b.read ρ)

/-- Reserve a field outside the finite problem. Arbitrary assignments may
    themselves use this field. Erasing it to top before encoding preserves
    every source comparison and leaves the problem syntax untouched. -/
def width : I → Nat
  | .field k a => k.utf8ByteSize + width a
  | .arr a b => width a + width b
  | _ => 0

def extent : Constraints → Nat
  | [] => 0
  | (a,b)::rest => width a + width b + extent rest

def pad : Nat → String
  | 0 => "x"
  | n+1 => "x" ++ pad n

theorem pad_large (n) : n < (pad n).utf8ByteSize := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pad,String.utf8ByteSize_append,show "x".utf8ByteSize = 1 from rfl]
    omega

variable (m : String)
def fixed (m : String) (v : Labels) (k : String) := if k = m then false else v k

def leaf (m : String) : Base → Input
  | .float => .field m .any
  | .rat => .field m (.field m .any)
  | .int => .field m (.field m (.field m .any))
  | a => .atom a

def encode (m : String) : Input → Input
  | .any => .any
  | .atom b => leaf m b
  | .field k a => if k = m then .any else .field k (encode m a)
  | .arr a b => .arr (encode m a) (encode m b)

/-- Decode every solver witness, even ones outside the image of encode. -/
def tag : Input → Base
  | .field _ (.field ..) => .int
  | .field .. => .rat
  | _ => .float

def decode (m : String) : Input → Input
  | .any => .any
  | .atom b => .atom b
  | .field k a => if k = m then .atom (tag a) else .field k (decode m a)
  | .arr a b => .arr (decode m a) (decode m b)

theorem leaf_exact (v a b) : Rigid.Le (fixed m v) (leaf m a) (leaf m b) ↔ Base.below a b := by
  cases a <;> cases b <;> simp [leaf,Rigid.Le,Rigid.test,fixed,Base.below]

theorem encode_mono (v) {x y} (h : Le v x y) : Rigid.Le (fixed m v) (encode m x) (encode m y) := by
  cases x <;> cases y <;> simp only [Le] at h
  all_goals try contradiction
  all_goals try exact show Rigid.Le _ _ .any from by simp [Rigid.Le,Rigid.test]
  · exact (leaf_exact ..).mpr h
  · rename_i k a l b
    obtain ⟨rfl,p⟩ := h
    by_cases key : k = m
    · simp only [encode,key,↓reduceIte]; exact Rigid.refl ..
    simp only [encode,Rigid.field,fixed,key,↓reduceIte,true_and]
    split at p
    · rename_i e; simp [e,p]
    · rename_i e; simp only [e]; exact encode_mono v p
  · exact (Rigid.arrow ..).mpr ⟨encode_mono v h.1,encode_mono v h.2⟩
termination_by sizeOf x + sizeOf y
decreasing_by all_goals simp_wf; simp_all only [Input.field.sizeOf_spec,Input.arr.sizeOf_spec] <;> omega

theorem tag_mono {v x y} (h : Rigid.Le v x y) : Base.below (tag x) (tag y) := by
  have top (a) : Base.below (tag a) .float := by
    cases a with
    | field _ t => cases t <;> rfl
    | _ => rfl
  cases y with
  | any | atom | arr => exact top x
  | field k b =>
    have shape := (Rigid.align_le h (by simp)).1
    cases x <;> simp [Small.head] at shape
    rename_i l a
    have child := ((Rigid.field ..).mp h).2
    split at child
    · subst_vars; exact Base.refl _
    · cases b with
      | field =>
        have next := (Rigid.align_le child (by simp)).1
        cases a <;> simp [Small.head] at next
        rfl
      | _ => cases a <;> rfl

theorem decode_mono (v) {x y} (h : Rigid.Le (fixed m v) x y) : Le v (decode m x) (decode m y) := by
  by_cases top : y = .any
  · subst y; simp [decode,Le]
  have shape := (Rigid.align_le h top).1
  cases x <;> cases y <;> simp [Small.head] at shape top
  · subst_vars; simp [decode,Le]
  · rename_i k a l b
    subst l
    have child := ((Rigid.field ..).mp h).2
    by_cases same : k = m
    · simp only [decode,Le,fixed,same,↓reduceIte,Bool.false_eq_true] at child ⊢
      exact tag_mono child
    · simp only [decode,Le,fixed,same,↓reduceIte,true_and] at child ⊢
      split at child
      · rename_i e; simp [e,child]
      · rename_i e; simp only [e]; exact decode_mono v child
  · obtain ⟨l,r⟩ := (Rigid.arrow ..).mp h
    rw [decode,decode,Le]
    exact ⟨decode_mono v l,decode_mono v r⟩
termination_by sizeOf x + sizeOf y
decreasing_by all_goals simp_wf; simp_all only [Input.field.sizeOf_spec,Input.arr.sizeOf_spec] <;> omega

def lower (m : String) : I → I
  | .any => .any
  | .hole i => .hole i
  | .atom a => I.rigid (leaf m a)
  | .field k a => .field k (lower m a)
  | .arr a b => .arr (lower m a) (lower m b)

def problem (m : String) (cs : Constraints) : Constraints := cs.map fun (a,b) => (lower m a,lower m b)

theorem mapped (a : I) (ρ : Assignment) (h : width a < m.utf8ByteSize) :
    (lower m a).read (encode m ∘ ρ) = encode m (a.read ρ) := by
  induction a with
  | field k a ih =>
    rw [width] at h
    have ne : k ≠ m := fun e => by subst k; omega
    simp only [lower,I.read,encode,ne,↓reduceIte,ih (by omega)]
  | arr a b ia ib =>
    rw [width] at h
    simp only [lower,I.read,encode,ia (by omega),ib (by omega)]
  | _ => simp_all [lower,I.read,encode]

theorem decoded (a : I) (ρ : Assignment) (h : width a < m.utf8ByteSize) :
    decode m ((lower m a).read ρ) = a.read (decode m ∘ ρ) := by
  induction a with
  | atom a =>
    rw [lower,I.read_rigid,I.read]
    cases a <;> simp [leaf,decode,tag]
  | field k a ih =>
    rw [width] at h
    have ne : k ≠ m := fun e => by subst k; omega
    simp only [lower,I.read,decode,ne,↓reduceIte,ih (by omega)]
  | arr a b ia ib =>
    rw [width] at h
    simp only [lower,I.read,decode,ia (by omega),ib (by omega)]
  | _ => rfl

theorem fresh {a b cs} (large : extent cs < m.utf8ByteSize) (h : (a,b) ∈ cs) :
    width a < m.utf8ByteSize ∧ width b < m.utf8ByteSize := by
  induction cs with
  | nil => contradiction
  | cons x cs ih =>
    obtain ⟨l,r⟩ := x
    rw [extent] at large
    rcases List.mem_cons.mp h with e|e
    · cases e; constructor <;> omega
    · exact ih (by omega) e

theorem preserves {v cs ρ} (large : extent cs < m.utf8ByteSize) (ok : Sat v cs ρ) :
    Rigid.Sat (fixed m v) (problem m cs) (encode m ∘ ρ) := by
  intro x y h
  obtain ⟨⟨a,b⟩,mem,e⟩ := List.mem_map.mp h
  cases e
  obtain ⟨l,r⟩ := fresh m large mem
  rw [mapped m _ _ l,mapped m _ _ r]
  exact encode_mono m v (ok a b mem)

theorem reflects {v cs ρ} (large : extent cs < m.utf8ByteSize)
    (ok : Rigid.Sat (fixed m v) (problem m cs) ρ) : Sat v cs (decode m ∘ ρ) := by
  intro a b h
  obtain ⟨l,r⟩ := fresh m large h
  rw [← decoded m _ _ l,← decoded m _ _ r]
  exact decode_mono m _ (ok _ _ (List.mem_map.mpr ⟨(a,b),h,rfl⟩))

def solve (v : Labels) (cs : Constraints) :=
  let k := pad (extent cs)
  (Rigid.solve (fixed k v) (problem k cs)).map fun ρ => decode k ∘ ρ

theorem sound {v cs ρ} (ok : solve v cs = some ρ) : Sat v cs ρ := by
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact reflects _ (pad_large _) (Rigid.solve_sound h)

theorem complete (v cs) : (∃ ρ, solve v cs = some ρ) ↔ ∃ ρ, Sat v cs ρ := by
  constructor
  · rintro ⟨ρ,h⟩; exact ⟨ρ,sound h⟩
  · rintro ⟨ρ,h⟩
    exact ⟨_,Option.map_eq_some_iff.mpr
      ⟨_,Rigid.solve_complete (preserves _ (pad_large _) h),rfl⟩⟩

def count : I → Nat
  | .hole _ | .any | .atom _ => 1
  | .field _ a => count a + 1
  | .arr a b => count a + count b + 1

theorem expansion (a) : count (lower m a) ≤ 4 * count a := by
  induction a with
  | atom b => cases b <;> simp [lower,leaf,I.rigid,count]
  | _ => simp only [count,lower]; omega

def prepare (v : Labels) (cs : Constraints) :=
  let k := pad (extent cs)
  let f := fixed k v
  (Rigid.Pair.prepare f (problem k cs)).map fun g => decode k ∘ Rigid.Pair.decode f g

theorem prepare_eq (v cs) : prepare v cs = solve v cs := by
  dsimp only [prepare,solve]
  rw [← Rigid.Pair.decode_eq,Option.map_map]
  rfl

def memo (v : Labels) (cs : Constraints) :=
  let k := pad (extent cs)
  (Rigid.Memo.solve (fixed k v) (problem k cs)).map fun ρ => decode k ∘ ρ

theorem memo_sound {v cs ρ} (ok : memo v cs = some ρ) : Sat v cs ρ := by
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact reflects _ (pad_large _) (Rigid.Memo.solve_sound h)

theorem memo_complete (v cs) : (∃ ρ, memo v cs = some ρ) ↔ ∃ ρ, Sat v cs ρ := by
  constructor
  · rintro ⟨ρ,h⟩; exact ⟨ρ,memo_sound h⟩
  · rintro ⟨ρ,h⟩
    obtain ⟨_,e⟩ := (Rigid.Memo.solve_exact ..).mpr ⟨_,preserves _ (pad_large _) h⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,e,rfl⟩⟩

end Fresh.Interval.Numeric
