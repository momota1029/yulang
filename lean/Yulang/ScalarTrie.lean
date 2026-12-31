import Yulang.ScalarShare

/-!
# A finite bitmap trie for shared scalar supports

Addresses carry the high bits of a key as a path and the six low bits as
a position in the word. Empty nodes omit all descendants. This is the
logical trie, independently of path compression or handle allocation.
-/
namespace Yulang.ScalarTrie

inductive Addr : Nat → Type where
  | bit (i : Fin 64) : Addr 0
  | step (side : Bool) (tail : Addr d) : Addr (d+1)
  deriving DecidableEq

inductive Trie : Nat → Type where
  | empty : Trie d
  | word (u : UInt64) : Trie 0
  | fork (left right : Trie d) : Trie (d+1)
  deriving DecidableEq

variable {d : Nat} {x y : Trie d}

def Has : {d : Nat} → Trie d → Addr d → Prop
  | _, .empty, _ => False
  | _, .word u, .bit i => u.toNat.testBit i = true
  | _, .fork l _, .step false k => Has l k
  | _, .fork _ r, .step true k => Has r k

def Normal : {d : Nat} → Trie d → Prop
  | _, .empty => True
  | _, .word u => u ≠ 0
  | _, .fork l r => Normal l ∧ Normal r ∧ (l ≠ .empty ∨ r ≠ .empty)

/-- Equal handles can skip the entire subtree. No converse is needed. -/
structure Shortcut where
  same : {d : Nat} → Trie d → Trie d → Bool
  sound : ∀ {d : Nat} {x y : Trie d}, same x y = true → x = y

def join (s : Shortcut) : {d : Nat} → Trie d → Trie d → Trie d
  | _, .empty, y => y
  | _, x, .empty => x
  | _, .word u, .word v => .word (u ||| v)
  | _, .fork a b, .fork c e =>
    if s.same (.fork a b) (.fork c e) then .fork a b
    else .fork (join s a c) (join s b e)

theorem mem_join (s : Shortcut) (x y : Trie d) (k : Addr d) :
    Has (join s x y) k ↔ Has x k ∨ Has y k := by
  induction x with
  | empty => simp [join, Has]
  | word u =>
    cases y with
    | empty => simp [join, Has]
    | word v =>
      cases k
      simp [join, Has, UInt64.toNat_or, Nat.testBit_or]
  | fork a b ihl ihr =>
    cases y with
    | empty => simp [join, Has]
    | fork c e =>
      rw [join]
      split
      · next h => rw [← s.sound h, or_self]
      · cases k with
        | step side k => cases side <;> simp [Has, ihl, ihr]

private theorem word_eq {u v : UInt64}
    (same : ∀ i : Fin 64, u.toNat.testBit i = true ↔ v.toNat.testBit i = true) :
    u = v := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < 64
  · exact Bool.eq_iff_iff.mpr (same ⟨i,h⟩)
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u.toNat_lt le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.toNat_lt le)]

theorem Normal.witness (h : Normal x) (ne : x ≠ .empty) : ∃ k, Has x k := by
  induction x with
  | empty => contradiction
  | word u =>
    apply Classical.byContradiction
    intro no
    apply h
    apply word_eq
    intro i
    simp only [UInt64.toNat_zero, Nat.zero_testBit, Bool.false_eq_true, iff_false]
    exact fun yes => no ⟨.bit i, yes⟩
  | fork l r ihl ihr =>
    rcases h with ⟨hl,hr,nl | nr⟩
    · obtain ⟨i,hi⟩ := ihl hl nl
      exact ⟨.step false i, hi⟩
    · obtain ⟨i,hi⟩ := ihr hr nr
      exact ⟨.step true i, hi⟩

theorem canonical (hx : Normal x) (hy : Normal y)
    (same : ∀ k, Has x k ↔ Has y k) : x = y := by
  induction x with
  | empty =>
    apply Classical.byContradiction
    intro h
    obtain ⟨k,hi⟩ := hy.witness (Ne.symm h)
    exact (same k).mpr hi
  | word u =>
    cases y with
    | empty =>
      obtain ⟨k,hi⟩ := hx.witness (by simp)
      exact False.elim ((same k).mp hi)
    | word v =>
      exact congrArg Trie.word (word_eq fun i => same (.bit i))
  | fork a b ihl ihr =>
    cases y with
    | empty =>
      obtain ⟨k,hi⟩ := hx.witness (by simp)
      exact False.elim ((same k).mp hi)
    | fork c e =>
      have l : a = c := ihl hx.1 hy.1 fun i => same (.step false i)
      have r : b = e := ihr hx.2.1 hy.2.1 fun i => same (.step true i)
      rw [l, r]

private theorem join_ne (s : Shortcut) (hx : Normal x) (ne : x ≠ .empty) (y : Trie d) :
    join s x y ≠ .empty := by
  obtain ⟨k,h⟩ := hx.witness ne
  have m := (mem_join s x y k).mpr (.inl h)
  intro eq
  rw [eq] at m
  exact m

theorem normal_join (s : Shortcut) (hx : Normal x) (hy : Normal y) :
    Normal (join s x y) := by
  induction x with
  | empty => simpa only [join] using hy
  | word u =>
    cases y with
    | empty => simpa only [join] using hx
    | word v =>
      obtain ⟨k,h⟩ := hx.witness (by simp)
      have m := (mem_join s _ (.word v) k).mpr (.inl h)
      cases k
      simp only [join, Has] at m
      rw [join, Normal]
      intro eq
      simp [eq] at m
  | fork a b ihl ihr =>
    cases y with
    | empty => simpa only [join] using hx
    | fork c e =>
      rw [join]
      split
      · exact hx
      · refine ⟨ihl hx.1 hy.1, ihr hx.2.1 hy.2.1, ?_⟩
        exact hx.2.2.imp (fun h => join_ne s hx.1 h c) (fun h => join_ne s hx.2.1 h e)

def members : {d : Nat} → Trie d → List (Addr d)
  | _, .empty => []
  | _, .word u => ((List.finRange 64).filter fun (i : Fin 64) => u.toNat.testBit i).map Addr.bit
  | _, .fork l r => (members l).map (.step false) ++ (members r).map (.step true)

theorem mem_members (x : Trie d) (k : Addr d) : k ∈ members x ↔ Has x k := by
  induction x with
  | empty => simp [members, Has]
  | word u => cases k; simp [members, Has, List.mem_finRange]
  | fork l r ihl ihr =>
    cases k with
    | step side k => cases side <;> simp [members, Has, ihl, ihr]

theorem members_nodup (x : Trie d) : (members x).Nodup := by
  induction x with
  | empty => simp [members]
  | word u =>
    rw [members]
    apply List.Pairwise.map (R := Ne) _ (fun a b ne eq => ne (Addr.bit.inj eq))
    exact List.Pairwise.filter _ (List.nodup_finRange _)
  | fork l r ihl ihr =>
    rw [members, List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun a b ne eq => ne (Addr.step.inj eq).2) ihl,
      List.Pairwise.map _ (fun a b ne eq => ne (Addr.step.inj eq).2) ihr, ?_⟩
    simp

/-- Charge one visit per node (including absent siblings), one bit probe
per word position, and the map and append traversals of the output lists. -/
def work : {d : Nat} → Trie d → Nat
  | _, .empty => 1
  | _, .word u => 1 + 64 + (members (.word u)).length
  | _, .fork l r =>
    1 + work l + work r + 2 * (members l).length + (members r).length

private theorem length_pos (hx : Normal x) (ne : x ≠ .empty) : 0 < (members x).length := by
  obtain ⟨k,h⟩ := hx.witness ne
  exact List.length_pos_of_mem ((mem_members x k).mpr h)

theorem work_le (hx : Normal x) :
    work x ≤ 1 + (65 + 4*d) * (members x).length := by
  induction x with
  | empty => simp [work, members]
  | word u =>
    have h := length_pos hx (by simp)
    rw [work]
    omega
  | fork l r ihl ihr =>
    have left := ihl hx.1
    have right := ihr hx.2.1
    have pos : 0 < (members l).length ∨ 0 < (members r).length :=
      hx.2.2.imp (length_pos hx.1) (length_pos hx.2.1)
    rw [work, members, List.length_append, List.length_map, List.length_map]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at left right ⊢
    omega

/-- Numeric keys need only fit in d+6 bits, with no density assumption. -/
def Addr.key : {d : Nat} → Addr d → Nat
  | _, .bit i => i
  | _, .step false k => k.key
  | n+1, .step true k => 64 * 2^n + k.key

def address : (d i : Nat) → i < 64 * 2^d → Addr d
  | 0, i, h => .bit ⟨i, by simpa using h⟩
  | n+1, i, h =>
    if low : i < 64 * 2^n then .step false (address n i low)
    else .step true (address n (i - 64 * 2^n) (by
      rw [Nat.pow_succ, ← Nat.mul_assoc] at h
      omega))

theorem key_address (d i : Nat) (h : i < 64 * 2^d) : (address d i h).key = i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [address]
    split <;> rw [Addr.key, ih] <;> omega

theorem Addr.key_lt (k : Addr d) : k.key < 64 * 2^d := by
  induction k with
  | bit i => simp [key]
  | step b k ih =>
    cases b <;> rw [key, Nat.pow_succ, ← Nat.mul_assoc] <;> omega

theorem Addr.key_inj {i j : Addr d} (eq : i.key = j.key) : i = j := by
  induction i with
  | bit i =>
    cases j with
    | bit j => exact congrArg Addr.bit (Fin.ext eq)
  | step b i ih =>
    cases j with
    | step c j =>
      have hi := i.key_lt
      have hj := j.key_lt
      cases b <;> cases c <;> simp only [key] at eq
      · exact congrArg (Addr.step false) (ih eq)
      · omega
      · omega
      · exact congrArg (Addr.step true) (ih (Nat.add_left_cancel eq))

def single : {d : Nat} → Addr d → Trie d
  | _, .bit i => .word (UInt64.ofNatLT (2^i.val) (Nat.pow_lt_pow_right (by decide) i.isLt))
  | _, .step false k => .fork (single k) .empty
  | _, .step true k => .fork .empty (single k)

theorem mem_single (i j : Addr d) : Has (single i) j ↔ i = j := by
  induction i with
  | bit i =>
    cases j
    simp [single, Has, UInt64.toNat_ofNatLT, Nat.testBit_two_pow, Fin.ext_iff]
  | step b i ih =>
    cases j with
    | step c j => cases b <;> cases c <;> simp [single, Has, ih]

theorem normal_single (i : Addr d) : Normal (single i) := by
  induction i with
  | bit i =>
    simp only [single, Normal, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_ofNatLT, UInt64.toNat_zero]
    exact Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))
  | step b i ih =>
    have ne : single i ≠ .empty := by
      have h := (mem_single i i).mpr rfl
      intro eq
      rw [eq] at h
      exact h
    cases b <;> simp [single, Normal, ih, ne]

def read (x : Trie d) : List Nat := (members x).map Addr.key

theorem read_sorted (x : Trie d) : (read x).Pairwise (· < ·) := by
  have ordered : (members x).Pairwise (fun a b => a.key < b.key) := by
    induction x with
    | empty => simp [members]
    | word u =>
      rw [members]
      exact List.Pairwise.map _ (fun _ _ lt => lt)
        ((List.pairwise_lt_finRange 64).filter _)
    | fork l r ihl ihr =>
      rw [members, List.pairwise_append]
      refine ⟨ihl.map _ (fun _ _ lt => lt), ihr.map _ (fun _ _ lt => Nat.add_lt_add_left lt _), ?_⟩
      intro a ha b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
      exact Nat.lt_of_lt_of_le i.key_lt (Nat.le_add_right _ _)
  exact ordered.map _ (fun _ _ lt => lt)

theorem read_nodup (x : Trie d) : (read x).Nodup :=
  List.Pairwise.map _ (fun _ _ ne eq => ne (Addr.key_inj eq)) (members_nodup x)

theorem read_join (s : Shortcut) (x y : Trie d) (i : Nat) :
    i ∈ read (join s x y) ↔ i ∈ read x ∨ i ∈ read y := by
  simp only [read, List.mem_map, mem_members, mem_join, or_and_right, exists_or]

theorem canonical_ids (hx : Normal x) (hy : Normal y)
    (same : ∀ i, i ∈ read x ↔ i ∈ read y) : x = y := by
  apply canonical hx hy
  intro k
  have eq (z : Trie d) : k.key ∈ read z ↔ Has z k := by
    simp only [read, List.mem_map, mem_members]
    constructor
    · rintro ⟨j,h,e⟩
      exact Addr.key_inj e ▸ h
    · exact fun h => ⟨k,h,rfl⟩
  exact (eq x).symm.trans ((same k.key).trans (eq y))

/-- An arbitrary assignment of source variables to graph vertices. A bucket
can contain several variables, and any number of vertices can share it. -/
def arena (s : Shortcut) (bucket : Nat → Trie d) : ScalarShare.Arena (Trie d) where
  params i := read (bucket i)
  read := read
  empty := .empty
  leaf := bucket
  join := join s
  nil := by simp [read, members]
  one _ _ := rfl
  both := read_join s

/-- The logical count after omitting absent nodes and unary forks. Charge
one per remaining node and 64 probes per word, even for a sparse word.
This models traversal separately from encoding or looking up handles. -/
def packedWork : {d : Nat} → Trie d → Nat
  | _, .empty => 0
  | _, .word _ => 65
  | _, .fork l r => packedWork l + packedWork r +
    if l = .empty ∨ r = .empty then 0 else 1

private theorem packed_pos (hx : Normal x) (ne : x ≠ .empty) :
    packedWork x + 1 ≤ 66 * (read x).length := by
  simp only [read, List.length_map]
  induction x with
  | empty => contradiction
  | word u =>
    have h := length_pos hx ne
    rw [packedWork]
    omega
  | fork l r ihl ihr =>
    rw [packedWork, members, List.length_append, List.length_map, List.length_map]
    by_cases a : l = .empty
    · have b := hx.2.2.resolve_left (fun ne => ne a)
      simpa [a, packedWork, members] using ihr hx.2.1 b
    by_cases b : r = .empty
    · simpa [b, packedWork, members] using ihl hx.1 a
    simp only [a, b, or_self, ↓reduceIte]
    have left := ihl hx.1 a
    have right := ihr hx.2.1 b
    omega

theorem packedWork_le (hx : Normal x) : packedWork x ≤ 66 * (read x).length := by
  by_cases h : x = .empty
  · simp [h, packedWork]
  · exact Nat.le_of_succ_le (packed_pos hx h)

end Yulang.ScalarTrie
