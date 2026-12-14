import Fresh.ScriptReplay

/-! §§5.2–5.4. Count requests of an external class across user-defined
    arms. The ordinary path and a resumption share one action. A second
    shot repeats the remainder only after its triggering operation. -/
namespace Fresh.ScriptSuffix.Multiplicity.Replay.Shots
open Yulang.Directed Yulang.SignatureRequests

/-- The arm can choose the next argument, or stop, using a previous
    result. Each shot chooses a bare or a reinstalled continuation. -/
inductive Plan (R A : Type) where
  | done (x : A)
  | shot (again : Bool) (arg : R) (rest : A → Plan R A)

variable {K R A B : Type} {n : Nat} {sig : Signature K}

def Plan.limited : Plan R A → Nat → Prop
  | .done _, _ => True
  | .shot _ _ _, 0 => False
  | .shot _ _ k, m+1 => ∀ x, (k x).limited m

def Plan.eval (bare again : R → Tree n sig A) : Plan R A → Tree n sig A
  | .done v => .pure v
  | .shot wrap r k =>
    (if wrap then again r else bare r).bind fun v => (k v).eval bare again

structure Policy (K : Type) where
  keys : List K
  multi : List K

structure Handler (sig : Signature K) (A : Type) extends Policy K where
  body : (op : K) → sig.Payload op → Plan (sig.Response op) A
  single : ∀ op p, op ∉ multi → (body op p).limited 1

variable [DecidableEq K] (policy : Policy K) (h : Handler sig A)

def run : Tree n sig A → Tree n sig A
  | .pure v => .pure v
  | .request o p k =>
    if Capturable h.keys o then
      (h.body o.key p).eval k (fun x => run (k x))
    else .request o p (fun x => run (k x))

theorem shallow (t : Tree n sig A) :
    run h t = t.shallowHandle h.keys .pure
      (fun o _ p k => (h.body o.key p).eval k (fun x => run h (k x))) := by
  induction t with
  | pure => rfl
  | request o p k ih =>
    by_cases yes : Capturable h.keys o
    · simp [run,Tree.shallowHandle,yes]
    · simp [run,Tree.shallowHandle,yes,ih]

variable (cost : Occurrence n K → Nat)

omit [DecidableEq K] in
theorem Plan.bound (bare again : R → Tree n sig A) (plan : Plan R A) (m : Nat)
    (first : ∀ r, Fits cost (bare r) m) (next : ∀ r, Fits cost (again r) m)
    (uses : m = 0 ∨ plan.limited 1) : Fits cost (plan.eval bare again) m := by
  induction plan with
  | done => exact .inr trivial
  | shot wrap r k ih =>
    rw [Plan.eval, ← Nat.add_zero m]
    apply sequence
    · split
      · exact next _
      · exact first _
    intro v
    rcases uses with rfl | single
    · exact ih v (.inl rfl)
    · have z : (k v).limited 0 := single v
      cases e : k v with
      | done => exact .inr trivial
      | shot => rw [e] at z; contradiction

abbrev triggers (o : Occurrence n K) := Capturable policy.keys o ∧ o.key ∈ policy.multi

/-- Below saturation any continuation that may be run more than once
    must have zero cost. The prefix retains its ordinary budget. -/
def Safe : Tree n sig B → Nat → Prop
  | .pure _, _ => True
  | .request o _ k, m =>
    cost o ≤ m ∧ ∀ x, Safe (k x) (if triggers policy o then 0 else m-cost o)

theorem preserve (t : Tree n sig A) (m : Nat) (ok : Safe h.toPolicy cost t m) :
    Fits cost t m ∧ Fits cost (run h t) m := by
  induction t generalizing m with
  | pure => exact ⟨.inr trivial,.inr trivial⟩
  | request o p k ih =>
    by_cases high : 2 ≤ m
    · exact ⟨.inl high,.inl high⟩
    obtain ⟨le,rest⟩ := ok
    let u := if triggers h.toPolicy o then 0 else m-cost o
    have small : u ≤ m - cost o := by unfold u; split <;> omega
    have children (x) := ih x u (rest x)
    constructor
    · exact .inr ⟨le,fun x => (weaken cost _ small (children x).1).resolve_left (by omega)⟩
    rw [run]
    split
    · rename_i cap
      apply weaken cost _ (Nat.le_trans small (Nat.sub_le ..))
      apply Plan.bound cost _ _ _ _ (fun x => (children x).1) (fun x => (children x).2)
      by_cases many : o.key ∈ h.multi
      · exact .inl (ite_eq_left ⟨cap,many⟩)
      · exact .inr (h.single _ _ many)
    · exact .inr ⟨le,fun x => (weaken cost _ small (children x).2).resolve_left (by omega)⟩

theorem prefixBound (t : Tree n sig B) (k : B → Tree n sig A) (a b : Nat)
    (quiet : t.AllRequests fun o => ¬triggers policy o) (bound : Within cost t a)
    (rest : ∀ x, Safe policy cost (k x) b) : Safe policy cost (t.bind k) (a+b) := by
  induction t generalizing a with
  | pure v =>
    have up (s : Tree n sig A) (m l : Nat) (le : m ≤ l) (ok : Safe policy cost s m) :
        Safe policy cost s l := by
      induction s generalizing m l with
      | pure => trivial
      | request o p f ih =>
        refine ⟨Nat.le_trans ok.1 le,fun x => ih x _ _ ?_ (ok.2 x)⟩
        split <;> omega
    exact up _ b _ (Nat.le_add_left ..) (rest v)
  | request o p f ih =>
    rw [Tree.bind]
    refine ⟨Nat.le_trans bound.1 (Nat.le_add_right ..),fun x => ?_⟩
    have le := bound.1
    rw [ite_eq_right quiet.1, show a+b-cost o = a-cost o+b by omega]
    exact ih x _ (quiet.2 x) (bound.2 x)

inductive Ordered : List Stage → Tree n sig A → Prop
  | done (v) : Ordered [] (.pure v)
  | seq {s ss} {X : Type} (t : Tree n sig X) (k : X → Tree n sig A)
      (bound : Fits cost t s.limit)
      (quiet : s.offers = false → t.AllRequests fun o => ¬triggers policy o)
      (rest : ∀ x, Ordered ss (k x)) : Ordered (s :: ss) (t.bind k)

omit [DecidableEq K] in
theorem free {t : Tree n sig A} {ss} (src : Ordered policy cost ss t)
    (low : charge true ss < 2) : t.AllRequests (fun o => cost o = 0) := by
  induction src with
  | done => trivial
  | @seq s ss X t k bound quiet rest ih =>
    simp only [charge,Bool.true_or,↓reduceIte] at low
    have eq : s.limit = 0 := by omega
    rw [eq] at bound
    exact Tree.allRequests_bind _ _ _ ((zero cost _).mp (bound.resolve_left (by decide)))
      fun x => ih x (by omega)

theorem clean (u : Tree n sig A) (quiet : u.AllRequests (fun o => cost o = 0)) (m : Nat) :
    Safe policy cost u m := by
  induction u generalizing m with
  | pure => trivial
  | request o p f ih =>
    exact ⟨Nat.le_trans (Nat.le_of_eq quiet.1) (Nat.zero_le _),fun x => ih x (quiet.2 x) _⟩

/-- Capturing the only occurrence in this class consumes it. Arbitrary
    fanout in the arm cannot make it reappear in its own suffix. -/
theorem isolated (o : Occurrence n K) (p : sig.Payload o.key)
    (k : sig.Response o.key → Tree n sig A) (cap : Capturable h.keys o)
    (one : cost o = 1) (rest : ∀ x, (k x).AllRequests (fun u => cost u = 0)) :
    Fits cost (.request o p k) 1 ∧ Fits cost (run h (.request o p k)) 0 := by
  have both (x) := preserve h cost _ 0 (clean h.toPolicy cost _ (rest x) 0)
  constructor
  · right
    exact ⟨Nat.le_of_eq one,fun x => by rw [one]; exact (zero cost _).mpr (rest x)⟩
  · rw [run,ite_eq_left cap]
    exact Plan.bound cost _ _ _ _ (fun x => (both x).1) (fun x => (both x).2) (.inl rfl)

theorem ordered {ss} {t : Tree n sig A} (src : Ordered policy cost ss t)
    (low : charge false ss < 2) : Safe policy cost t (charge false ss) := by
  induction src with
  | done => trivial
  | @seq s ss X t k bound quiet rest ih =>
    by_cases trigger : s.offers = true
    · have eq : charge false (s::ss) = charge true (s::ss) := by simp [charge,trigger]
      rw [eq] at low
      exact clean policy cost _ (free policy cost (t := t.bind k) (.seq t k bound quiet rest) low) _
    · have no := Bool.eq_false_iff.mpr trigger
      simp only [charge,no,Bool.false_or,Bool.false_eq_true,↓reduceIte,Nat.one_mul] at low ⊢
      exact prefixBound policy cost _ _ _ _ (quiet no) (bound.resolve_left (by omega))
        (fun x => ih x (by omega))

theorem checked (p : Graph) (updates : List (Nat × Nat)) (i : Nat) (ss : List Stage)
    (ok : check p updates = true) (covers : min 2 (charge false ss) ≤ solved p updates i)
    {t : Tree n sig A} (src : Ordered h.toPolicy cost ss t) :
    Fits cost (run h t) (solved p updates i) ∧ Possible p i (min 2 (charge false ss)) := by
  refine ⟨?_,(Multiplicity.exact p updates ok i _ (Nat.min_le_left ..)).mp covers⟩
  by_cases high : 2 ≤ solved p updates i
  · exact .inl high
  exact weaken cost _ (by omega) (preserve h cost _ _ (ordered h.toPolicy cost src (by omega))).2

end Fresh.ScriptSuffix.Multiplicity.Replay.Shots
