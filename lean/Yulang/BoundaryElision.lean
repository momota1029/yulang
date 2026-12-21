import Yulang.SourceCalls

/-!
Static discharge for a direct callback of a shallow handler. Interpret one
operation bit at a time. A send here denotes a request that reaches the
handler under consideration. Nested handlers must forget that guarantee.
The compiler must separately ensure the absence of local reinstallation
and the completeness of the callback's possible operations.
-/
namespace Yulang.BoundaryElision

inductive Event
  | send
  | invoke
  | other

structure Facts where
  sent : Bool
  before : Bool
  deriving DecidableEq

-- before is true precisely if the first invocation, if any, follows a send.
def observe : List Event → Facts
  | [] => ⟨false, true⟩
  | .send :: _ => ⟨true, true⟩
  | .invoke :: xs => ⟨(observe xs).sent, false⟩
  | .other :: xs => observe xs

def seq (x y : Facts) : Facts :=
  ⟨x.sent || y.sent, x.before && (x.sent || y.before)⟩

def choice (x y : Facts) : Facts :=
  ⟨x.sent && y.sent, x.before && y.before⟩

def Covers (a : Facts) (xs : List Event) : Prop :=
  (a.sent = true → (observe xs).sent = true) ∧
  (a.before = true → (observe xs).before = true)

theorem append (xs ys : List Event) :
    observe (xs ++ ys) = seq (observe xs) (observe ys) := by
  induction xs with
  | nil => simp [seq, observe]
  | cons x xs ih => cases x <;> simp [observe, ih, seq]

theorem sequence_sound {a b : Facts} {xs ys : List Event} (x : Covers a xs) (y : Covers b ys) :
    Covers (seq a b) (xs ++ ys) := by
  unfold Covers at *
  rw [append]
  simp only [seq, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨Or.imp x.1 y.1, fun h => ⟨x.2 h.1, Or.imp x.1 y.2 h.2⟩⟩

theorem choice_sound {a b : Facts} {xs : List Event} (h : Covers a xs ∨ Covers b xs) :
    Covers (choice a b) xs := by
  simp only [Covers, choice, Bool.and_eq_true] at *
  rcases h with h | h
  · exact ⟨fun e => h.1 e.1, fun e => h.2 e.1⟩
  · exact ⟨fun e => h.1 e.2, fun e => h.2 e.2⟩

def Live : List Event → Prop
  | [] => True
  | .send :: _ => False
  | _ :: xs => Live xs

theorem live_use {a : Facts} (xs ys : List Event) (live : Live xs)
    (covers : Covers a (xs ++ .invoke :: ys)) : a.before = false := by
  have no : (observe (xs ++ .invoke :: ys)).before = false := by
    clear covers
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases x with
      | send => exact False.elim live
      | invoke => rfl
      | other => exact ih live
  cases h : a.before with
  | false => rfl
  | true => exact Bool.noConfusion ((covers.2 h).symm.trans no)

-- May sets can share buckets without losing a conflict. A collision
-- can only prevent removal. Must-send facts need unique representatives.
theorem bucket_apart {Key Bucket : Type} (index : Key → Bucket)
    (possible exposed : Key → Prop) (requests walls : Bucket → Prop)
    (p : ∀ k, possible k → requests (index k)) (w : ∀ k, exposed k → walls (index k))
    (empty : ∀ b, requests b → ¬ walls b) :
    ∀ k, possible k → ¬exposed k :=
  fun k hp hw => empty (index k) (p k hp) (w k hw)

-- A local resumption can introduce another handler, so in that case
-- the conservative watch set contains every local installation.
theorem watch_live {a : Facts} (xs ys : List Event) (resumes : Bool)
    (path : resumes = false → Live xs ∧ Covers a (xs ++ .invoke :: ys)) :
    (resumes || !a.before) = true := by
  cases resumes with
  | true => rfl
  | false =>
    obtain ⟨l, c⟩ := path rfl
    simp [live_use xs ys l c]

-- A handler whose key can be sent by the callback cannot lie inside
-- the erased interval, if all keys of live handlers are covered.
theorem select_eq {Key : Type} (possible exposed : Key → Prop)
    (apart : ∀ k, possible k → ¬exposed k) (k : Key) (sends : possible k)
    (candidates : List Nat) (other inside : Nat → Bool)
    (cover : ∀ i, inside i = true → exposed k) :
    candidates.find? (fun i => other i && !inside i) = candidates.find? other := by
  have skip (i : Nat) : inside i = false := by
    cases h : inside i with
    | false => rfl
    | true => exact False.elim (apart k sends (cover i h))
  simp [skip]

end Yulang.BoundaryElision
