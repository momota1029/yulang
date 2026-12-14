import Fresh.ScriptShallowClient
import Yulang.JunctionEffects

/-! §§3c, 5.3, 5.9. Count requests of one external class on every
    execution path. An offer can rerun the rest of the guard. It cannot
    repeat an earlier statement or cross its condition delimiter. -/
namespace Fresh.ScriptSuffix.Multiplicity.Replay
open Yulang.Directed Yulang.SignatureRequests Yulang.JunctionEffects

variable {K A B : Type} {n : Nat} {ext : Signature K}
abbrev Code (n : Nat) (ext : Signature K) (A : Type) := Tree n (signature ext) A
abbrev Mark (n : Nat) (K : Type) := Occurrence n (Operation K)

section
variable {sig : Signature K}
variable (cost : Occurrence n K → Nat)

/-- Counts below two are exact upper bounds. At two we allow any number
    of requests, including on different branches of the same client. -/
def Within : Tree n sig A → Nat → Prop
  | .pure _, _ => True
  | .request o _ k, m => cost o ≤ m ∧ ∀ v, Within (k v) (m - cost o)

def Fits (t : Tree n sig A) (m : Nat) := 2 ≤ m ∨ Within cost t m

theorem zero (t : Tree n sig A) :
    Within cost t 0 ↔ t.AllRequests (fun o => cost o = 0) := by
  induction t with
  | pure => exact Iff.rfl
  | request o _ _ ih => simp [Within,Tree.AllRequests,ih]

theorem weaken (t : Tree n sig A) {a b : Nat} (le : a ≤ b)
    (ok : Fits cost t a) : Fits cost t b := by
  by_cases large : 2 ≤ b
  · exact .inl large
  right
  replace ok := ok.resolve_left (by omega)
  clear large
  induction t generalizing a b with
  | pure => trivial
  | request o _ _ ih =>
    exact ⟨Nat.le_trans ok.1 le, fun x => ih x (Nat.sub_le_sub_right le _) (ok.2 x)⟩

def Returns (p : A → Prop) : Tree n sig A → Prop
  | .pure x => p x
  | .request _ _ k => ∀ x, Returns p (k x)

theorem bindReturns (t : Tree n sig A) (k : A → Tree n sig B) (a b : Nat)
    (first : Fits cost t a) (rest : Returns (fun x => Fits cost (k x) b) t) :
    Fits cost (t.bind k) (a+b) := by
  by_cases large : 2 ≤ a+b
  · exact .inl large
  induction t generalizing a with
  | pure x => exact weaken cost _ (by omega) (show Fits cost (k x) b from rest)
  | request o p f ih =>
    have h := first.resolve_left (by omega)
    have le := h.1
    right
    refine ⟨by omega,fun x => ?_⟩
    rw [show a+b-cost o = a-cost o+b by omega]
    exact (ih x _ (.inr (h.2 x)) (rest x) (by omega)).resolve_left (by omega)

theorem sequence (t : Tree n sig A) (k : A → Tree n sig B) (a b : Nat)
    (first : Fits cost t a) (rest : ∀ x, Fits cost (k x) b) :
    Fits cost (t.bind k) (a+b) := by
  apply bindReturns cost _ _ _ _ first
  clear first
  induction t with
  | pure x => exact rest x
  | request _ _ _ ih => exact ih

end

variable (cost : Mark n K → Nat)

/-- A fold evaluates the seed once. Both curried stages of its callback
    can be visited zero or more times. The accumulator can affect the
    next action. -/
def fold (f : A → Code n ext (B → Code n ext A)) (z : A) : List B → Code n ext A
  | [] => .pure z
  | x::xs => (f z).bind fun g => (g x).bind fun z' => fold f z' xs

theorem iteration (f : A → Code n ext (B → Code n ext A)) (seed : Code n ext A)
    (s a b : Nat) (initial : Fits cost seed s)
    (first : ∀ z, Fits cost (f z) a)
    (step : ∀ z, Returns (fun g => ∀ x, Fits cost (g x) b) (f z))
    (xs : List B) :
    Fits cost (seed.bind fun z => fold f z xs) (s + 2*(a+b)) := by
  apply sequence cost _ _ _ _ initial
  intro z
  by_cases many : 2 ≤ 2*(a+b)
  · exact .inl many
  have za : a = 0 := by omega
  have zb : b = 0 := by omega
  subst a b
  induction xs generalizing z with
  | nil => exact .inr trivial
  | cons x xs ih =>
    rw [fold]
    apply bindReturns cost _ _ 0 0 (first z)
    generalize eq : f z = t
    have h := eq ▸ step z
    clear eq
    induction t with
    | pure g => exact sequence cost _ _ 0 0 (h x) ih
    | request _ _ _ rec => exact fun v => rec v (h v)

variable [DecidableEq K]

def Quiet (o : Mark n K) := Capturable handled o → o.key = .finish

theorem prefixBound (t : Code n ext A) (k : A → Code n ext Bool) (a b : Nat)
    (h : t.AllRequests Quiet) (first : Fits cost t a)
    (last : ∀ x, Fits cost (run ext (k x)) b) :
    Fits cost (run ext (t.bind k)) (a+b) := by
  by_cases large : 2 ≤ a+b
  · exact .inl large
  induction t generalizing a with
  | pure x => exact weaken cost _ (by omega) (last x)
  | request o payload f ih =>
    rw [Tree.bind]
    by_cases cap : Capturable handled o
    · rw [run_captured _ _ _ _ cap]
      have endKey := h.1 cap
      obtain ⟨key,w⟩ := o
      change key = .finish at endKey
      subst key
      exact .inr trivial
    · rw [run_forwarded _ _ _ _ cap]
      have start := first.resolve_left (by omega)
      have le := start.1
      right
      refine ⟨by omega,fun x => ?_⟩
      rw [show a+b-cost o = a-cost o+b by omega]
      exact (ih x _ (h.2 x) (.inr (start.2 x)) (by omega)).resolve_left (by omega)

structure Stage where
  limit : Nat
  offers : Bool

/-- A stage with an unresolved internal order may itself be replayed.
    Later stages run under the same choice until the delimiter. -/
def charge : Bool → List Stage → Nat
  | _, [] => 0
  | seen, s :: ss =>
    let again := seen || s.offers
    (if again then 2 else 1) * s.limit + charge again ss

inductive Source : List Stage → Code n ext Bool → Prop
  | done (b) : Source [] (.pure b)
  | seq {s ss} {X : Type} (t : Code n ext X) (k : X → Code n ext Bool)
      (bound : Fits cost t s.limit)
      (quiet : s.offers = false → t.AllRequests Quiet)
      (rest : ∀ x, Source ss (k x)) : Source (s :: ss) (t.bind k)

omit [DecidableEq K] in
theorem small {ss : List Stage} {t : Code n ext Bool} (src : Source cost ss t)
    (h : charge true ss < 2) : Within cost t 0 := by
  induction src with
  | done => trivial
  | @seq s ss X t k bound _ _ ih =>
    simp only [charge,Bool.true_or,↓reduceIte] at h
    have z : s.limit = 0 := by omega
    rw [z] at bound
    exact (sequence cost t k 0 0 bound (fun x => .inr (ih x (by omega)))).resolve_left
      (by decide)

theorem guard {ss : List Stage} {t : Code n ext Bool} (src : Source cost ss t) :
    Fits cost (run ext t) (charge false ss) := by
  induction src with
  | done => exact .inr trivial
  | @seq s ss X t k bound quiet rest ih =>
    by_cases offer : s.offers = true
    · have input : Source cost (s :: ss) (t.bind k) := .seq t k bound quiet rest
      have eq : charge false (s :: ss) = charge true (s :: ss) := by simp [charge,offer]
      rw [eq]
      by_cases high : 2 ≤ charge true (s :: ss)
      · exact .inl high
      have none := (zero cost _).mp (small cost input (by omega))
      have passed := run_requests ext _ _ none
      have clean := Tree.allRequests_mono _ _ (fun _ h => h.1) _ passed
      exact weaken cost _ (Nat.zero_le _) (.inr ((zero cost _).mpr clean))
    · have no := Bool.eq_false_iff.mpr offer
      simpa only [charge,no,Bool.false_or,Bool.false_eq_true,↓reduceIte,Nat.one_mul] using
        prefixBound cost t k _ _ (quiet no) bound ih

/-- The replay bound extracted from ordered source positions is checked
    independently of the graph solver's worklist. -/
theorem checked (p : Graph) (updates : List (Nat × Nat)) (i : Nat) (ss : List Stage)
    (ok : check p updates = true) (covers : min 2 (charge false ss) ≤ solved p updates i)
    {t : Code n ext Bool} (src : Source cost ss t) :
    Fits cost (run ext t) (solved p updates i) ∧ Possible p i (min 2 (charge false ss)) := by
  refine ⟨?_,(Multiplicity.exact p updates ok i _ (Nat.min_le_left ..)).mp covers⟩
  by_cases high : 2 ≤ solved p updates i
  · exact .inl high
  exact weaken cost _ (by omega) (guard cost src)

end Fresh.ScriptSuffix.Multiplicity.Replay
