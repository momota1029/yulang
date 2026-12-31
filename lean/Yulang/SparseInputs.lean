import Std

/-!
# Directional inputs

A scalar judgement carries an ordered list of suppliers. Until a second
one arrives, no separate row is needed. Once allocated, a row remains
private to its destination even after a cut removes some of its inputs.
-/
namespace Yulang.UnifiedInference.SparseInputs

inductive Slot where
  | empty
  | one (s : Nat)
  | many (r : Nat)
  deriving DecidableEq

def encode (h : Nat) : Slot → Nat
  | .empty => 2*h - 1
  | .one s => s
  | .many r => h + r

def decode (h n : Nat) : Slot :=
  if n < h then .one n else if n = 2*h-1 then .empty else .many (n-h)

def Fits (h : Nat) : Slot → Prop
  | .empty => 0 < h
  | .one s => s < h
  | .many r => r + 1 < h

theorem tag {h : Nat} {s : Slot} (ok : Fits h s) : decode h (encode h s) = s := by
  cases s with
  | empty =>
    change 0 < h at ok
    simp [encode, decode, show ¬2*h-1 < h by omega]
  | one i => simp [encode, decode, show i < h from ok]
  | many r =>
    change r+1 < h at ok
    simp [encode, decode, show h+r ≠ 2*h-1 by omega]

abbrev Rows := Nat → List Nat

structure Table where
  slot : Nat → Slot
  rows : Rows
  next : Nat

def Table.read (t : Table) (i : Nat) : List Nat :=
  match t.slot i with
  | .empty => []
  | .one s => [s]
  | .many r => t.rows r

def Table.Valid (t : Table) : Prop :=
  ∀ i r, t.slot i = .many r →
    r < t.next ∧ ∀ j, t.slot j = .many r → j = i

def start : Table := ⟨fun _ => .empty, fun _ => [], 0⟩

theorem initial : start.Valid ∧ start.read = fun _ => [] := by
  exact ⟨by simp [Table.Valid, start], rfl⟩

private def put {A : Type} (f : Nat → A) (i : Nat) (x : A) :=
  fun j => if j = i then x else f j

def Table.replace (t : Table) (i : Nat) (v : List Nat) : Table :=
  match t.slot i with
  | .many r => { t with rows := put t.rows r v }
  | _ =>
    match v with
    | [] => { t with slot := put t.slot i .empty }
    | [s] => { t with slot := put t.slot i (.one s) }
    | _ :: _ :: _ =>
      ⟨put t.slot i (.many t.next), put t.rows t.next v, t.next + 1⟩

variable {t : Table}

private theorem install (h : t.Valid) (i : Nat) (v : List Nat) :
    (t.replace i v).Valid := by
  unfold Table.replace
  split
  · exact h
  · split
    · intro a r e
      simp only [put] at *
      by_cases ai : a = i
      · simp [ai] at e
      obtain ⟨lt, only⟩ := h a r (by simpa [ai] using e)
      exact ⟨lt, fun b f => only b (by split at f <;> simp_all)⟩
    · intro a r e
      simp only [put] at *
      by_cases ai : a = i
      · simp [ai] at e
      obtain ⟨lt, only⟩ := h a r (by simpa [ai] using e)
      exact ⟨lt, fun b f => only b (by split at f <;> simp_all)⟩
    · intro a r e
      simp only [put] at e ⊢
      by_cases ai : a = i
      · simp [ai] at e
        subst r
        refine ⟨by omega, fun b f => ?_⟩
        split at f
        · exact ‹b = i›.trans ai.symm
        · exact (Nat.lt_irrefl _ (h b _ f).1).elim
      obtain ⟨lt, only⟩ := h a r (by simpa [ai] using e)
      refine ⟨by omega, fun b f => ?_⟩
      split at f
      · simp at f
        omega
      exact only b f

private theorem write (h : t.Valid) (i : Nat) (v : List Nat) :
    (t.replace i v).read = put t.read i v := by
  funext j
  by_cases ji : j = i
  · subst j
    unfold Table.replace
    split
    · rename_i r e
      simp [Table.read, put, e]
    · split <;> simp [Table.read, put]
  simp only [put, ji, ite_false]
  unfold Table.replace
  split
  · rename_i r e
    have diff : t.slot j ≠ .many r := fun f => ji ((h i r e).2 j f)
    simp only [Table.read]
    cases k : t.slot j <;> simp_all [put]
  · have diff : t.slot j ≠ .many t.next := fun f => Nat.lt_irrefl _ (h j _ f).1
    split <;> simp [Table.read, put, ji]
    cases k : t.slot j <;> simp_all

inductive Action where
  | push (dst src : Nat)
  | truncate (dst n : Nat)

def dense (f : Rows) : Action → Rows
  | .push i s => put f i (f i ++ [s])
  | .truncate i n => put f i ((f i).take n)

def step (t : Table) : Action → Table
  | .push i s => t.replace i (t.read i ++ [s])
  | .truncate i n => t.replace i ((t.read i).take n)

theorem trace (h : t.Valid) (ops : List Action) :
    (ops.foldl step t).Valid ∧ (ops.foldl step t).read = ops.foldl dense t.read := by
  induction ops generalizing t with
  | nil => exact ⟨h, rfl⟩
  | cons a rest ih =>
    have inv : (step t a).Valid := by cases a <;> apply install h
    have sim : (step t a).read = dense t.read a := by cases a <;> apply write h
    simpa only [List.foldl_cons, sim] using ih inv

/-- A speculative suffix of appends can be undone for all destinations,
    including a singleton promoted by the first speculative edge. -/
theorem restore (h : t.Valid) (i : Nat) (tail : List Nat) :
    let u := t.replace i (t.read i ++ tail)
    (u.replace i ((u.read i).take (t.read i).length)).read = t.read := by
  dsimp only
  rw [write (install h _ _), write h]
  funext j
  by_cases e : j = i <;> simp [put, e]

end Yulang.UnifiedInference.SparseInputs
