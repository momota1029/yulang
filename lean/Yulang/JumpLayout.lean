import Yulang.JumpPair
import Yulang.JumpTable

/-!
# Relocation across fused reads

A tape address is the position of a group head in the sequence emitted
by the forward pass. Rust records these offsets when it pushes commands.
Here idxOf specifies the offset, not the implementation of lookup.
It is only used at heads. No assumption about unused slots is needed.
-/

namespace Yulang.Jump

variable {c : Code} {t : Table} {k i j p : Nat}

def fused (c : Code) (t : Table) (i : Nat) : Bool :=
  c[i]? == some .get && c[i+1]? == some .get && c[i+2]? == some .binary &&
    !target t (i+1) && !target t (i+2)

def next (c : Code) (t : Table) (i : Nat) : Nat :=
  if fused c t i then i+3 else i+1

theorem next_lt (c : Code) (t : Table) (i : Nat) : i < next c t i := by
  unfold next; split <;> omega

def headsFrom (c : Code) (t : Table) (i : Nat) : List Nat :=
  if i < c.size then i :: headsFrom c t (next c t i) else []
termination_by c.size - i
decreasing_by have := next_lt c t i; omega

def heads (c : Code) (t : Table) := headsFrom c t 0

def offset (c : Code) (t : Table) (i : Nat) := (heads c t).idxOf i

theorem fused_iff (h : index c = some (t,k)) :
    fused c t i = true ↔
      c[i]? = some .get ∧ c[i+1]? = some .get ∧ c[i+2]? = some .binary ∧
      (¬ ∃ p, Edge c p (i+1)) ∧ (¬ ∃ p, Edge c p (i+2)) := by
  have exactTargets := (indexed h).2.2.2.2
  simp [fused,← exactTargets,and_assoc]

/-- Semantics of a selected group, when the two sources and the binary
operation are the operands at the three displayed addresses. -/
theorem at_pair {α β : Type} (h : index c = some (t,k)) (hf : fused c t i = true)
    (cells stack : Array α) (base : Nat) (x y : Source α) (op : α → α → β) :
    c[i]? = some .get ∧ c[i+1]? = some .get ∧ c[i+2]? = some .binary ∧
    (∀ p, ¬ Edge c p (i+1) ∧ ¬ Edge c p (i+2)) ∧
    pair cells stack base x y op = separate cells stack base x y op := by
  obtain ⟨a,b,d,f,g⟩ := (fused_iff h).mp hf
  exact ⟨a,b,d,fun p => ⟨fun e => f ⟨p,e⟩,fun e => g ⟨p,e⟩⟩,pair_eq ..⟩

private theorem bounds (c : Code) (t : Table) (p i : Nat) (hi : i ∈ headsFrom c t p) :
    p ≤ i ∧ i < c.size := by
  induction p using headsFrom.induct c t with
  | case1 p hp ih =>
    rw [headsFrom,ite_eq_left hp,List.mem_cons] at hi
    rcases hi with rfl | h
    · omega
    obtain ⟨_,_⟩ := ih h
    have := next_lt c t p
    omega
  | case2 p hp => simp [headsFrom,hp] at hi

theorem ordered (c : Code) (t : Table) : (heads c t).Pairwise (· < ·) := by
  suffices ∀ p, (headsFrom c t p).Pairwise (· < ·) from this 0
  intro p
  induction p using headsFrom.induct c t with
  | case1 p hp ih =>
    rw [headsFrom,ite_eq_left hp,List.pairwise_cons]
    exact ⟨fun i hi => Nat.lt_of_lt_of_le (next_lt ..) (bounds _ _ _ _ hi).1,ih⟩
  | case2 p hp => simp [headsFrom,hp]

theorem destination (h : index c = some (t,k)) (edge : Edge c i j) :
    j ∈ heads c t := by
  have hj := ((indexed h).1 _ _ edge).2
  suffices ∀ p, p ≤ j → j ∈ headsFrom c t p from this 0 (Nat.zero_le _)
  intro p
  induction p using headsFrom.induct c t with
  | case1 p hp ih =>
    intro le
    rw [headsFrom,ite_eq_left hp,List.mem_cons]
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact .inl rfl
    right
    apply ih
    unfold next
    split
    · rename_i hf
      obtain ⟨_,_,_,no1,no2⟩ := (fused_iff h).mp hf
      have n1 : j ≠ p+1 := fun e => no1 ⟨i,e ▸ edge⟩
      have n2 : j ≠ p+2 := fun e => no2 ⟨i,e ▸ edge⟩
      omega
    · omega
  | case2 p hp => omega

private theorem first (h : i < c.size) :
    i ∈ headsFrom c t i ∧ (headsFrom c t i).idxOf i = 0 := by
  rw [headsFrom,ite_eq_left h]
  simp

theorem entry (h : 0 < c.size) : 0 ∈ heads c t ∧ offset c t 0 = 0 := first h

/-- Sequential execution advances exactly one command, even when
the original PC advances by three. -/
theorem fallthrough (hi : i ∈ heads c t) (hn : next c t i < c.size) :
    next c t i ∈ heads c t ∧ offset c t (next c t i) = offset c t i + 1 := by
  suffices ∀ p, i ∈ headsFrom c t p →
      next c t i ∈ headsFrom c t p ∧
      (headsFrom c t p).idxOf (next c t i) = (headsFrom c t p).idxOf i + 1 from this 0 hi
  intro p
  induction p using headsFrom.induct c t with
  | case1 p hp ih =>
    rw [headsFrom,ite_eq_left hp,List.mem_cons]
    have lt := next_lt c t i
    rintro (rfl|h)
    · obtain ⟨mem,eq⟩ := first (t := t) hn
      simp [mem,List.idxOf_cons,eq,Nat.ne_of_lt lt]
    · have lt' := Nat.lt_of_lt_of_le (next_lt ..) (bounds _ _ _ _ h).1
      obtain ⟨mem,eq⟩ := ih h
      simp [mem,List.idxOf_cons,eq,Nat.ne_of_lt lt',Nat.ne_of_lt (Nat.lt_trans lt' lt)]
  | case2 p hp => simp [headsFrom,hp]

/-- Control projection. A fused command uses the ordinary "other"
tag as it is neither a branch nor a return. -/
def lower (c : Code) (t : Table) (i : Nat) : Op → Op
  | .jump d => .jump (offset c t d)
  | .test d => .test (offset c t d)
  | .get => if fused c t i then .other else .get
  | op => op

def tape (c : Code) (t : Table) : Code :=
  ((heads c t).map fun i => lower c t i (c[i]?.getD .other)).toArray

theorem relocated {op} (hi : i ∈ heads c t) (e : c[i]? = some op) :
    (tape c t)[offset c t i]? = some (lower c t i op) := by
  have hlt := List.idxOf_lt_length_iff.mpr hi
  simp only [tape,offset,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_eq_getElem hlt,List.getElem_idxOf hlt,Option.map_some,e,Option.getD_some]

theorem branch (h : index c = some (t,k)) (hi : i ∈ heads c t) (e : Edge c i j) :
    Edge (tape c t) (offset c t i) (offset c t j) ∧ offset c t j < (tape c t).size := by
  constructor
  · rcases e with a | b
    · exact .inl (relocated hi a)
    · exact .inr (relocated hi b)
  · simpa [tape,offset] using List.idxOf_lt_length_iff.mpr (destination h e)

/-- The exact sequence of unconditional jumps ending in Return (or
the first other instruction) survives relocation. In particular a
conditional branch remains a barrier, even if both arms return. -/
theorem chase_relocated {cost b} (h : index c = some (t,k)) (hi : i ∈ heads c t)
    (hc : Chase c i cost b) : Chase (tape c t) (offset c t i) cost b := by
  induction hc with
  | hop e _ ih => exact .hop (relocated hi e) (ih (destination h (.inl e)))
  | @done i op e no =>
    have terminal : ∀ d, lower c t i op ≠ .jump d := by
      cases op <;> simp [lower] at no ⊢
      split <;> simp
    have preserved : (op == Op.ret) = (lower c t i op == Op.ret) := by
      cases op <;> try rfl
      simp only [lower]; split <;> rfl
    rw [preserved]
    exact .done (relocated hi e) terminal

theorem invoke (h : index c = some (t,k)) (hi : i ∈ heads c t)
    (e : c[i]? = some .invoke) (hn : i+1 < c.size) :
    (tape c t)[offset c t i]? = some .invoke ∧
    (tail t (i+1) = true ↔ Returns c (i+1)) ∧
    (tail t (i+1) = true ↔ Returns (tape c t) (offset c t i + 1)) ∧
    ∃ n, Chase c (i+1) n (tail t (i+1)) ∧
      Chase (tape c t) (offset c t i + 1) n (tail t (i+1)) := by
  have step : next c t i = i+1 := by simp [next,fused,e]
  have hs := fallthrough hi (step ▸ hn)
  rw [step] at hs
  obtain ⟨cost,hc,_⟩ := agrees h hn
  have ht := chase_relocated h hs.1 hc
  rw [hs.2] at ht
  exact ⟨relocated hi e,hc.correct,ht.correct,cost,hc,ht⟩

/-! ## Omitting the caller's return address

The callee is parameterized by its argument and remaining logical
depth. Its environment and choice of entry are fixed. In particular
it cannot inspect discarded caller locals, and returns its result on
top of the stack without changing the caller's prefix. These are the
frame interface required here, not a simulation of arbitrary callees.
An exception may denote timeout, abort, or an invalid operation. -/

variable {α ε : Type}

/-- Execute exactly n Jump/Return commands in a restored frame. A
malformed continuation, including an empty stack, fails this replay. -/
def resume (c : Code) (base : Nat) (stack : Array α) :
    Nat → Nat → Option (Array α × α)
  | 0, _ => none
  | n+1, pc =>
    match c[pc]? with
    | some (.jump d) => resume c base stack n d
    | some .ret => do
      guard (n == 0)
      let result ← stack.back?
      return (stack.pop.extract 0 base, result)
    | _ => none

theorem ReturnPath.resume_eq {n} (path : ReturnPath c i n)
    (outer locals : Array α) (result : α) :
    resume c outer.size ((outer ++ locals).push result) n i = some (outer,result) := by
  induction path with
  | ret e => simp [resume,e,guard]
  | jump e _ ih => simpa [resume,e] using ih

/-- Active depth is positive. Even when the address is omitted, depth
one leaves no budget for another call. -/
def call (timeout : ε) (body : Nat → α → Except ε α) (depth : Nat) (arg : α) :=
  if depth = 1 then Except.error timeout else body (depth-1) arg

/-- The spent instructions n are for a *successful* return through
the restored caller, independent of callee cost. Faults bypass both
the continuation and the outer frame. The omitted version delivers the
result directly to that frame. -/
theorem omit_frame (h : index c = some (t,k)) (hi : i ∈ heads c t)
    (e : c[i]? = some .invoke) (hn : i+1 < c.size) (ht : tail t (i+1) = true)
    (timeout : ε) (body : Nat → α → Except ε α) (depth : Nat) (arg : α)
    (outer locals : Array α) :
    ∃ n, 0 < n ∧ (i+1) + n ≤ c.size ∧
      (call timeout body (depth + 1) arg).map
        (fun x => resume c outer.size ((outer ++ locals).push x) n (i+1)) =
      (call timeout body (depth + 1) arg).map (fun x => some (outer,x)) ∧
      (call timeout body (depth + 1) arg).map
        (fun x => resume (tape c t) outer.size ((outer ++ locals).push x) n (offset c t i + 1)) =
      (call timeout body (depth + 1) arg).map (fun x => some (outer,x)) := by
  have step : next c t i = i+1 := by simp [next,fused,e]
  have hs := fallthrough hi (step ▸ hn)
  rw [step] at hs
  obtain ⟨n,hc,hk,_⟩ := agrees h hn
  rw [ht] at hc
  have moved := chase_relocated h hs.1 hc
  rw [hs.2] at moved
  have hp := returnPath_iff.mpr hc
  have hp' := returnPath_iff.mpr moved
  exact ⟨n,by cases hp <;> omega,hk,
    congrArg (fun f => (call timeout body (depth + 1) arg).map f) (funext (hp.resume_eq outer locals)),
    congrArg (fun f => (call timeout body (depth + 1) arg).map f) (funext (hp'.resume_eq outer locals))⟩

end Yulang.Jump
