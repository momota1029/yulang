import Fresh.ScriptShots

/-! §§5.2–5.4. A shot can duplicate a suffix but does not by itself enter
    the operation arm again. Reinstallation and another visible trigger
    are necessary for a second visit. The arm can emit its own requests,
    both before the first shot and after any shot returns. -/
namespace Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects
open Yulang.Directed Yulang.SignatureRequests

variable {K R A : Type} {n : Nat} {sig : Signature K}

inductive Body (n : Nat) (sig : Signature K) (R A : Type) where
  | done (v : A)
  | emit (o : Occurrence n K) (p : sig.Payload o.key)
      (k : sig.Response o.key → Body n sig R A)
  | shot (again : Bool) (r : R) (next : A → Body n sig R A)

def Body.eval (bare again : R → Tree n sig A) : Body n sig R A → Tree n sig A
  | .done v => .pure v
  | .emit o p k => .request o p fun r => (k r).eval bare again
  | .shot wrap r k =>
    (if wrap then again r else bare r).bind fun v => (k v).eval bare again

structure Handler (n : Nat) (sig : Signature K) (A : Type) extends Policy K where
  reinstall : Bool
  body : (op : K) → sig.Payload op → Body n sig (sig.Response op) A

variable (cost : Occurrence n K → Nat)

/-- Local emissions consume budget. The shot allowance is shared across
    the entire arm, including continuations of its own requests. -/
def Body.Valid (multi install : Bool) : Body n sig R A → Nat → Bool → Prop
  | .done _, _, _ => True
  | .emit o _ k, b, live =>
    cost o ≤ b ∧ ∀ x, (k x).Valid multi install (b-cost o) live
  | .shot wrap _ k, b, live =>
    live = true ∧ (wrap = true → install = true) ∧ ∀ x, (k x).Valid multi install b multi

theorem Body.bound (multi install : Bool) (bare again : R → Tree n sig A)
    (p : Body n sig R A) (m b : Nat) (live : Bool)
    (first : ∀ r, Fits cost (bare r) m)
    (next : install = true → ∀ r, Fits cost (again r) m)
    (repeatable : multi = true → m = 0)
    (ok : p.Valid cost multi install b live) :
    Fits cost (p.eval bare again) ((if live then m else 0) + b) := by
  induction p generalizing b live with
  | done => exact .inr trivial
  | emit o v k ih =>
    by_cases high : 2 ≤ (if live then m else 0) + b
    · exact .inl high
    obtain ⟨le,rest⟩ := ok
    right
    rw [eval]
    refine ⟨by omega,fun x => ?_⟩
    rw [show (if live then m else 0) + b - cost o =
      (if live then m else 0) + (b - cost o) by omega]
    exact (ih x _ _ (rest x)).resolve_left (by omega)
  | shot wrap r k ih =>
    obtain ⟨rfl,allowed,rest⟩ := ok
    rw [eval]
    apply sequence
    · split
      · exact next (allowed ‹_›) r
      · exact first r
    intro x
    have noFee : (if multi then m else 0) = 0 := by split <;> simp_all
    simpa only [noFee,Nat.zero_add] using ih x b multi (rest x)

variable [DecidableEq K] (h : Handler n sig A)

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

def entry (o : Occurrence n K) : Nat := if Capturable h.keys o then 1 else 0

theorem no_entry (t : Tree n sig A) (quiet : Within (entry h) t 0) : run h t = t := by
  have none := (zero (entry h) t).mp quiet
  have miss : t.AllRequests (fun o => ¬Capturable h.keys o) := by
    apply Tree.allRequests_mono _ _ _ t none
    intro o free captured
    simp [entry,captured] at free
  rw [shallow,Tree.noncapture _ _ _ _ miss,Tree.bind_return]

def Local (b : Nat) := ∀ op ∈ h.keys, ∀ p,
  (h.body op p).Valid cost (decide (op ∈ h.multi)) h.reinstall b true

theorem visit (t : Tree n sig A) (m b : Nat) (arms : Local cost h b)
    (action : Safe h.toPolicy cost t m)
    (once : h.reinstall = true → b ≠ 0 → Within (entry h) t 1) :
    Fits cost t m ∧ Fits cost (run h t) (m+b) := by
  induction t generalizing m with
  | pure => exact ⟨.inr trivial,.inr trivial⟩
  | request o p k ih =>
    by_cases high : 2 ≤ m
    · exact ⟨.inl high,.inl (by omega)⟩
    obtain ⟨le,rest⟩ := action
    let u := if triggers h.toPolicy o then 0 else m-cost o
    have small : u ≤ m-cost o := by unfold u; split <;> omega
    have children (x) := ih x u (rest x) (by
      intro yes pos
      have q := (once yes pos).2 x
      by_cases cap : Capturable h.keys o
      · have z : Within (entry h) (k x) 0 := by simpa [entry,cap] using q
        exact (weaken (entry h) _ (show 0 ≤ 1 by decide) (.inr z)).resolve_left (by decide)
      · simpa [entry,cap] using q)
    constructor
    · exact .inr ⟨le,fun x => (weaken cost _ small (children x).1).resolve_left (by omega)⟩
    by_cases big : 2 ≤ m+b
    · exact .inl big
    rw [run]
    split
    · rename_i cap
      apply weaken cost _ (show u+b ≤ m+b by omega)
      apply Body.bound cost _ _ _ _ _ u b true (fun x => (children x).1) _ _ (arms _ cap.1 p)
      · intro yes x
        by_cases z : b = 0
        · simpa only [z,Nat.add_zero] using (children x).2
        · have no : Within (entry h) (k x) 0 := by
            simpa [entry,cap] using (once yes z).2 x
          rw [no_entry _ _ no]
          exact (children x).1
      · intro many
        exact ite_eq_left ⟨cap,of_decide_eq_true many⟩
    · right
      refine ⟨by omega,fun x => ?_⟩
      exact (weaken cost _ (show u+b ≤ m+b-cost o by omega)
        (children x).2).resolve_left (by omega)

/-- Amount charged for arm emissions at a single handler application.
    Zero possible triggers still retains the arm as an upper bound. -/
def bill (install : Bool) (triggers b : Nat) : Nat :=
  if install ∧ 2 ≤ triggers then 2*b else b

theorem budget {ss} {t : Tree n sig A} (b v : Nat)
    (arms : Local cost h b) (action : Ordered h.toPolicy cost ss t)
    (visits : Fits (entry h) t v) :
    Fits cost (run h t) (charge false ss + bill h.reinstall v b) := by
  by_cases high : 2 ≤ charge false ss + bill h.reinstall v b
  · exact .inl high
  have safe := ordered h.toPolicy cost action (by omega)
  have q : h.reinstall = true → b ≠ 0 → Within (entry h) t 1 := by
    intro yes pos
    have low : v ≤ 1 := by
      unfold bill at high
      split at high <;> simp_all <;> omega
    exact (weaken _ _ low visits).resolve_left (by decide)
  apply weaken cost _ _ (visit cost h _ _ b arms safe q).2
  unfold bill
  split <;> omega

/-- Use independent checked rows for the input triggers and the
    resulting external requests. The latter includes ordinary forwards
    and requests emitted in the body. -/
theorem checked (pin pout : Graph) (xin xout : List (Nat × Nat)) (i j : Nat)
    (inOK : check pin xin = true) (outOK : check pout xout = true)
    (ss : List Stage) (b : Nat)
    (covers : min 2 (charge false ss + bill h.reinstall (solved pin xin i) b)
      ≤ solved pout xout j)
    {t : Tree n sig A} (arms : Local cost h b) (action : Ordered h.toPolicy cost ss t)
    (visits : Fits (entry h) t (solved pin xin i)) :
    Fits cost (run h t) (solved pout xout j) ∧
    (2 ≤ solved pin xin i ↔ Possible pin i 2) ∧
    Possible pout j (min 2 (charge false ss + bill h.reinstall (solved pin xin i) b)) := by
  refine ⟨?_, Multiplicity.exact _ _ inOK _ _ (by decide),
    (Multiplicity.exact _ _ outOK _ _ (Nat.min_le_left ..)).mp covers⟩
  by_cases high : 2 ≤ solved pout xout j
  · exact .inl high
  exact weaken cost _ (by omega) (budget cost h b _ arms action visits)

end Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects
