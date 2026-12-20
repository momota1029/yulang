import Std

/-! Byte searches propose cuts. The ordinary operation accepts only
    cuts at the boundaries of whole graphemes. Byte offsets and the
    validity of a particular boundary are supplied by the caller. -/
namespace Yulang.FieldBoundary

-- Try the first byte hit without building the rest of the list.
-- A rejected hit must not hide a later valid (even overlapping) one.
def first (valid fast : Nat → Bool) (hits : List Nat) : Option Nat :=
  match hits with
  | [] => none
  | i :: rest => if fast i then some i else (i :: rest).find? valid

theorem first_eq (valid fast : Nat → Bool) (safe : ∀ i, fast i → valid i)
    (hits : List Nat) : first valid fast hits = hits.find? valid := by
  cases hits with
  | nil => rfl
  | cons i is =>
    simp only [first]
    split
    · next h => simp [List.find?, safe i h]
    · rfl

-- The byte splitter is used only when every separator is aligned.
theorem all_eq (valid : Nat → Bool) (hits : List Nat)
    (safe : ∀ i ∈ hits, valid i) : hits.filter valid = hits := by
  exact List.filter_eq_self.mpr safe

-- When trimming ends at a whole cluster, the entire removed prefix
-- is whitespace and the next cluster (if present) contains other text.
theorem trim_eq {A : Type} (blank : A → Bool) (front body : List A)
    (space : ∀ c ∈ front, blank c)
    (stop : ∀ c rest, body = c :: rest → blank c = false) :
    (front ++ body).dropWhile blank = body := by
  induction front with
  | nil =>
    cases body with
    | nil => rfl
    | cons c rest => simp [stop c rest rfl]
  | cons c cs ih =>
    have h := space c (by simp)
    simp [h, ih (fun x hx => space x (by simp [hx]))]


-- For ASCII, use the two-byte CR LF cluster and singleton bytes
-- everywhere else. Count adjacent pairs independently of the walk.
def clusters : List UInt8 → Nat
  | [] => 0
  | 13 :: 10 :: rest => clusters rest + 1
  | _ :: rest => clusters rest + 1

def joins (bs : List UInt8) := (bs.zip bs.tail).count (13, 10)

theorem clusters_eq (bs : List UInt8) :
    clusters bs + joins bs = bs.length := by
  induction bs using clusters.induct with
  | case1 => rfl
  | case2 rest ih =>
    have h : joins (13 :: 10 :: rest) = joins rest + 1 := by
      cases rest <;> simp [joins]
    rw [clusters, h]
    simp only [List.length_cons]
    omega
  | case3 x rest h ih =>
    have k : joins (x :: rest) = joins rest := by
      cases rest with
      | nil => rfl
      | cons y ys =>
        have no : (x,y) ≠ ((13,10) : UInt8 × UInt8) := by
          intro eq
          cases eq
          exact h ys rfl rfl
        simp [joins, no]
    rw [k]
    simp only [clusters, List.length_cons]
    grind

-- Neither edge of an ASCII delimiter such as ',' or '.' can
-- bisect CR LF. Hit positions here are offsets in the original text.
def cut (bs : List UInt8) (i : Nat) :=
  !(bs[i-1]? == some 13 && bs[i]? == some 10)

theorem separator_eq (bs : List UInt8) (sep : UInt8) (cr : sep ≠ 13) (lf : sep ≠ 10)
    (hits : List Nat) (hit : ∀ i ∈ hits, bs[i]? = some sep) :
    hits.filter (fun i => cut bs i && cut bs (i+1)) = hits := by
  apply all_eq
  intro i hi
  simp [cut, hit i hi, cr, lf]

end Yulang.FieldBoundary
