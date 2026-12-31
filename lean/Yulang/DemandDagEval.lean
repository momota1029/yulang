import Yulang.DemandDagBudget

/-!
# Short-circuit evaluation under one fixed input

Every cached answer is true or false of this particular assignment.
Even a failed alternative can pass its answers to the next branch.
Insert an answer only after the defining test has returned. Fuel limits
the nesting of misses, while the counter adds all expansions actually
visited. A failed lookup or exhausted fuel leaves the query undecided.
-/
namespace Yulang.Demand.Interface.Dag

open Inference (Comp)
open SignedStructural
open StructuralDecisions (checkSigned checkSigned_exact signedRowCheck signedRowCheck_exact)

variable {d : Nat} {K ι : Type}
local notation "C" => Comp (model d K)
local notation "P" => Port (ι ⊕ Nat) d K
local notation "A" => Test (ι ⊕ Nat) d K

private structure Answers (d : Nat) (K : Type) where
  yes : Seen d K
  no : Seen d K

local notation "S" => Answers d K
local notation "R" => Option (Bool × S × Nat)

private def record (s : S) (i : Nat) (x : Need d K) (b : Bool) : S :=
  if b then ⟨s.yes.add i x, s.no⟩ else ⟨s.yes, s.no.add i x⟩

private def run (atom : A → S → R) : Circuit A → S → R
  | .yes, s => some (true, s, 0)
  | .no, s => some (false, s, 0)
  | .atom x, s => atom x s
  | .both p q, s => do
    let (l, u, n) ← run atom p s
    if l then
      let (r, t, m) ← run atom q u
      return (r, t, n + m)
    else return (false, u, n)
  | .either p q, s => do
    let (l, u, n) ← run atom p s
    if l then return (true, u, n)
    else
      let (r, t, m) ← run atom q u
      return (r, t, n + m)

variable [DecidableEq K]

private def cached (miss : Nat → Need d K → S → R) (i : Nat) (x : Need d K) (s : S) : R :=
  if s.yes.has i x then some (true, s, 0)
  else if s.no.has i x then some (false, s, 0)
  else miss i x s

private def dispatch (w : ι → C) (miss : Nat → Need d K → S → R) : A → S → R
  | .lo (.inl i) c, s => some (checkComp c (w i), s, 0)
  | .value (.inl i) t, s => some (checkSigned (w i).1 t, s, 0)
  | .row (.inl i) r, s => some (signedRowCheck (w i).2 r, s, 0)
  | .lo (.inr _) _, _ => none
  | .value (.inr i) t, s => cached miss i (.value t) s
  | .row (.inr i) r, s => cached miss i (.row r) s

private def resolveTest (lookup : Nat → Option P) (w : ι → C) : Nat → A → S → R
  | 0 => dispatch w fun _ _ _ => none
  | fuel + 1 => dispatch w fun i x s => do
    let p ← lookup i
    let (b, t, n) ← run (resolveTest lookup w fuel) (x.project p) s
    return (b, record t i x b, n + 1)

def evaluateFrom (lookup : Nat → Option P) (fuel : Nat) (w : ι → C) (q : Circuit A)
    (initial : Seen d K) :
    Option (Bool × Nat) := do
  let (b, _, n) ← run (resolveTest lookup w fuel) q ⟨initial, .empty⟩
  return (b, n)

def evaluate (lookup : Nat → Option P) (fuel : Nat) (w : ι → C) (q : Circuit A) :
    Option (Bool × Nat) :=
  evaluateFrom lookup fuel w q .empty

private def Sound (v : ι ⊕ Nat → C) (s : S) : Prop :=
  ∀ i x, (s.yes.has i x = true → Need.Holds (v (.inr i)) x) ∧
    (s.no.has i x = true → ¬ Need.Holds (v (.inr i)) x)

private def Decides (v : ι ⊕ Nat → C) (claim : Prop) (s : S) (out : R) : Prop :=
  ∀ b t n, out = some (b, t, n) → Sound v s → (b = true ↔ claim) ∧ Sound v t

variable {lookup : Nat → Option (Port (ι ⊕ Nat) d K)}
  {v : ι ⊕ Nat → Comp (model d K)} {s : Answers d K}

private theorem sound_start {initial : Seen d K}
    (h : Seen.Holds (fun i => v (.inr i)) initial) : Sound v ⟨initial, .empty⟩ := by
  intro i x
  exact ⟨fun hit => Seen.get h hit, by simp [Seen.has_empty]⟩

private theorem sound_record {b : Bool} {i : Nat} {x : Need d K} (h : Sound v s)
    (hb : b = true ↔ Need.Holds (v (.inr i)) x) : Sound v (record s i x b) := by
  intro j y
  cases b
  · refine ⟨(h j y).1, fun hit => ?_⟩
    rcases (Seen.has_add_iff ..).mp hit with ⟨rfl, rfl⟩ | old
    · exact fun pos => Bool.false_ne_true (hb.mpr pos)
    · exact (h j y).2 old
  · refine ⟨fun hit => ?_, (h j y).2⟩
    rcases (Seen.has_add_iff ..).mp hit with ⟨rfl, rfl⟩ | old
    · exact hb.mp rfl
    · exact (h j y).1 old

private theorem run_correct {atom : A → S → R}
    (spec : ∀ x s, Decides v (Test.Holds v x) s (atom x s))
    (q : Circuit A) (s : S) : Decides v (q.Holds (Test.Holds v)) s (run atom q s) := by
  induction q generalizing s with
  | yes | no =>
    intro b t n found hs
    cases found
    exact ⟨by simp [Circuit.Holds], hs⟩
  | atom x => exact spec x s
  | both p q lp rq =>
    intro b t n found hs
    rw [run] at found
    obtain ⟨⟨l, u, j⟩, hl, tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨left, hu⟩ := lp _ _ _ _ hl hs
    cases l
    · cases tail
      exact ⟨by simp [Circuit.Holds, ← left], hu⟩
    · obtain ⟨⟨r, z, m⟩, hr, eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      obtain ⟨right, hz⟩ := rq _ _ _ _ hr hu
      exact ⟨by simpa only [Circuit.Holds, ← left, true_and] using right, hz⟩
  | either p q lp rq =>
    intro b t n found hs
    rw [run] at found
    obtain ⟨⟨l, u, j⟩, hl, tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨left, hu⟩ := lp _ _ _ _ hl hs
    cases l
    · obtain ⟨⟨r, z, m⟩, hr, eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      obtain ⟨right, hz⟩ := rq _ _ _ _ hr hu
      exact ⟨by simp [Circuit.Holds, ← left, right], hz⟩
    · cases tail
      exact ⟨by simp [Circuit.Holds, ← left], hu⟩

private theorem cached_correct {miss : Nat → Need d K → S → R}
    (spec : ∀ i x s, Decides v (Need.Holds (v (.inr i)) x) s (miss i x s))
    (i : Nat) (x : Need d K) (s : S) :
    Decides v (Need.Holds (v (.inr i)) x) s (cached miss i x s) := by
  unfold cached
  split
  · rename_i hit
    intro b t n found hs
    cases found
    exact ⟨iff_of_true rfl ((hs i x).1 hit), hs⟩
  split
  · rename_i hit
    intro b t n found hs
    cases found
    exact ⟨iff_of_false Bool.false_ne_true ((hs i x).2 hit), hs⟩
  · exact spec i x s

private theorem dispatch_correct {miss : Nat → Need d K → S → R}
    (spec : ∀ i x s, Decides v (Need.Holds (v (.inr i)) x) s (miss i x s))
    (a : A) (s : S) :
    Decides v (Test.Holds v a) s (dispatch (fun i => v (.inl i)) miss a s) := by
  cases a with
  | lo i c =>
    cases i with
    | inl i =>
      intro b t n found hs
      cases found
      exact ⟨checkComp_iff .., hs⟩
    | inr i => intro b t n found; cases found
  | value i t =>
    cases i with
    | inl i =>
      intro b z n found hs
      cases found
      exact ⟨checkSigned_exact .., hs⟩
    | inr i => exact cached_correct spec i (.value t) s
  | row i r =>
    cases i with
    | inl i =>
      intro b t n found hs
      cases found
      exact ⟨signedRowCheck_exact .., hs⟩
    | inr i => exact cached_correct spec i (.row r) s

private theorem resolveTest_correct (fits : ∀ i p, lookup i = some p → v (.inr i) = p.read v)
    (fuel : Nat) (a : A) (s : S) :
    Decides v (Test.Holds v a) s (resolveTest lookup (fun i => v (.inl i)) fuel a s) := by
  induction fuel generalizing a s with
  | zero =>
    rw [resolveTest]
    apply dispatch_correct
    intro i x s b t n found
    cases found
  | succ fuel ih =>
    rw [resolveTest]
    apply dispatch_correct
    intro i x s b t n found hs
    obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨r, u, m⟩, hr, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨answer, valid⟩ := run_correct ih _ _ _ _ _ hr hs
    have result : b = true ↔ Need.Holds (v (.inr i)) x := by
      rw [fits i p hp]
      exact answer.trans (Need.project_iff v x p)
    exact ⟨result, sound_record valid result⟩

variable {fuel n : Nat} {q : Circuit (Test (ι ⊕ Nat) d K)} {b : Bool} {initial : Seen d K}

theorem evaluateFrom_iff (fits : ∀ i p, lookup i = some p → v (.inr i) = p.read v)
    (known : Seen.Holds (fun i => v (.inr i)) initial)
    (found : evaluateFrom lookup fuel (fun i => v (.inl i)) q initial = some (b,n)) :
    b = true ↔ q.Holds (Test.Holds v) := by
  obtain ⟨⟨r, u, m⟩, hr, eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  exact (run_correct (resolveTest_correct fits fuel) _ _ _ _ _ hr (sound_start known)).1

theorem evaluate_iff (fits : ∀ i p, lookup i = some p → v (.inr i) = p.read v)
    (found : evaluate lookup fuel (fun i => v (.inl i)) q = some (b,n)) :
    b = true ↔ q.Holds (Test.Holds v) :=
  evaluateFrom_iff fits (Seen.empty_holds _) found

/-! A single logical table represents the union of both caches. It is
used only by the proof. An expansion of register i touches only older
registers, so its own demand is still absent when the answer is stored. -/

local notation "D" => List (Nat × Need d K)
variable {B : List (Nat × Need d K)} {t u : Answers d K} {m : Nat}
  {w : ι → Comp (model d K)} {r : Circuit (Test (ι ⊕ Nat) d K)}

private def UnionCache (s : S) (z : Seen d K) : Prop :=
  ∀ i x, z.has i x = true ↔ s.yes.has i x = true ∨ s.no.has i x = true

private theorem cache_record {z : Seen d K} (h : UnionCache s z)
    (i : Nat) (x : Need d K) (b : Bool) :
    UnionCache (record s i x b) (z.add i x) := by
  intro j y
  cases b <;> simp only [record, Bool.false_eq_true, ite_false, ite_true,
    Seen.has_add_iff, h j y] <;> grind only

private def Pays (B : D) (q : Circuit A) (s t : S) (n : Nat) : Prop :=
  ∀ z, UnionCache s z → ∃ z', UnionCache t z' ∧ n + remaining B z' ≤ remaining B z ∧
    ∀ i x, Requires q (fun j _ => j < i) → z'.has i x = true → z.has i x = true

private theorem free : Pays B q s s 0 :=
  fun z init => ⟨z, init, by simp, fun _ _ _ h => h⟩

private theorem sequential {p : Circuit A}
    (left : Pays B q s u n) (right : Pays B r u t m)
    (split : ∀ f, Requires p f → Requires q f ∧ Requires r f) :
    Pays B p s t (n + m) := by
  intro z init
  obtain ⟨a, ha, l, hl⟩ := left z init
  obtain ⟨c, hc, r, hr⟩ := right a ha
  refine ⟨c, hc, by omega, fun i x old hit => ?_⟩
  obtain ⟨lo, ro⟩ := split _ old
  exact hl i x lo (hr i x ro hit)

private theorem skipRight {p : Circuit A}
    (left : Pays B q s t n) (sub : ∀ f, Requires p f → Requires q f) :
    Pays B p s t n := by
  intro z init
  obtain ⟨a, ha, l, hl⟩ := left z init
  exact ⟨a, ha, l, fun i x old => hl i x (sub _ old)⟩

omit [DecidableEq K] in
private theorem splitEither {f : Nat → Need d K → Prop} (h : Requires (.either q r) f) :
    Requires q f ∧ Requires r f := by
  simp only [Requires, Circuit.atoms_either, List.mem_append] at h
  exact ⟨fun i x m => h i x (.inl m), fun i x m => h i x (.inr m)⟩

private theorem run_pays {atom : A → S → R}
    (spec : ∀ a s b t n, Requires (.atom a) (fun i x => (i,x) ∈ B) →
      atom a s = some (b,t,n) → Pays B (.atom a) s t n)
    (cover : Requires q (fun i x => (i,x) ∈ B))
    (found : run atom q s = some (b,t,n)) : Pays B q s t n := by
  induction q generalizing s b t n with
  | yes | no => cases found; exact free
  | atom a => exact spec a _ _ _ _ cover found
  | both p q lp rq =>
    rw [run] at found
    obtain ⟨⟨l, u, j⟩, hl, tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨hp, hq⟩ := Budget.requires_both.mp cover
    have left := lp hp hl
    cases l
    · cases tail
      exact skipRight left (fun _ h => (Budget.requires_both.mp h).1)
    · obtain ⟨⟨r, z, m⟩, hr, eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      exact sequential left (rq hq hr) (fun _ h => Budget.requires_both.mp h)
  | either p q lp rq =>
    rw [run] at found
    obtain ⟨⟨l, u, j⟩, hl, tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨hp, hq⟩ := splitEither cover
    have left := lp hp hl
    cases l
    · obtain ⟨⟨r, z, m⟩, hr, eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      exact sequential left (rq hq hr) (fun _ => splitEither)
    · cases tail
      exact skipRight left (fun _ h => (splitEither h).1)

private theorem dispatch_pays {miss : Nat → Need d K → S → R}
    (spec : ∀ i x s b t n, (i, x) ∈ B → (¬s.yes.has i x = true) → (¬s.no.has i x = true) →
      miss i x s = some (b,t,n) → Pays B (ι := ι) (.atom (x.atReg i)) s t n)
    {a : Test (ι ⊕ Nat) d K} (cover : Requires (.atom a) (fun i x => (i,x) ∈ B))
    (found : dispatch w miss a s = some (b,t,n)) : Pays B (.atom a) s t n := by
  have reg (i : Nat) (x : Need d K)
      (ok : Requires (ι := ι) (.atom (x.atReg i)) (fun j y => (j,y) ∈ B))
      (hit : cached miss i x s = some (b,t,n)) :
      Pays B (ι := ι) (.atom (x.atReg i)) s t n := by
    unfold cached at hit
    split at hit
    · cases hit; exact free
    rename_i yes
    split at hit
    · cases hit; exact free
    rename_i no
    exact spec i x _ _ _ _ (Budget.requires_reg.mp ok) yes no hit
  cases a with
  | lo j c =>
    cases j with
    | inl => cases found; exact free
    | inr => cases found
  | value j ty =>
    cases j with
    | inl => cases found; exact free
    | inr i => exact reg i (.value ty) cover found
  | row j row =>
    cases j with
    | inl => cases found; exact free
    | inr i => exact reg i (.row row) cover found

private theorem evaluate_pays
    (closed : ∀ i x, (i,x) ∈ B → ∀ p, lookup i = some p →
      Requires (Need.project x p) (fun j y => (j,y) ∈ B))
    (older : ∀ i p, lookup i = some p → ∀ x : Need d K,
      Requires (x.project p) (fun j _ => j < i))
    (cover : Requires q (fun i x => (i,x) ∈ B))
    (found : run (resolveTest lookup w fuel) q s = some (b,t,n)) : Pays B q s t n := by
  induction fuel generalizing q s b t n with
  | zero =>
    rw [resolveTest] at found
    refine run_pays ?_ cover found
    intro a s b t n
    apply dispatch_pays
    intro i x s b t n _ _ _ impossible
    cases impossible
  | succ fuel ih =>
    rw [resolveTest] at found
    refine run_pays ?_ cover found
    intro a s b t n
    apply dispatch_pays
    intro i x s b t n mem hy hn hit
    obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨r, u, m⟩, hr, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    intro z init
    obtain ⟨mid, state, paid, keep⟩ := ih (closed i x mem p hp) hr z init
    have fresh : ¬mid.has i x = true := fun h =>
      ((init i x).mp (keep i x (older i p hp x) h)).elim hy hn
    have cost := (Budget.remaining_add mem fresh).1
    refine ⟨mid.add i x, cache_record state i x b, by omega, ?_⟩
    intro j y limit prev
    have lt := Budget.requires_reg.mp limit
    rcases (Seen.has_add_iff ..).mp prev with ⟨rfl, rfl⟩ | old
    · exact False.elim (Nat.lt_irrefl _ lt)
    · exact keep j y (fun l a h => Nat.lt_trans (older i p hp x l a h) lt) old

/-- Under a fixed assignment, any supplied initial answers pay for
their demands before evaluation starts. This counts expansions only. -/
theorem evaluateFrom_work_le (B : D) (cover : Requires q (fun i x => (i,x) ∈ B))
    (closed : ∀ i x, (i,x) ∈ B → ∀ p, lookup i = some p →
      Requires (Need.project x p) (fun j y => (j,y) ∈ B))
    (older : ∀ i p, lookup i = some p → ∀ x : Need d K,
      Requires (x.project p) (fun j _ => j < i))
    (found : evaluateFrom lookup fuel w q initial = some (b,n)) :
    n ≤ remaining B initial := by
  obtain ⟨⟨r, u, m⟩, hr, eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  have init : UnionCache ⟨initial, .empty⟩ initial := by
    intro i x
    simp [Seen.has_empty]
  obtain ⟨_, _, paid, _⟩ := evaluate_pays closed older cover hr initial init
  exact Nat.le_trans (Nat.le_add_right _ _) paid

/-- Both the query and every projected cell may contain arbitrary
disjunctions. Both positive and negative hits avoid another expansion. -/
theorem evaluate_work_le (B : D) (cover : Requires q (fun i x => (i,x) ∈ B))
    (closed : ∀ i x, (i,x) ∈ B → ∀ p, lookup i = some p →
      Requires (Need.project x p) (fun j y => (j,y) ∈ B))
    (older : ∀ i p, lookup i = some p → ∀ x : Need d K,
      Requires (x.project p) (fun j _ => j < i))
    (found : evaluate lookup fuel w q = some (b,n)) : n ≤ B.length :=
  Nat.le_trans (evaluateFrom_work_le B cover closed older found) (List.length_filter_le _ _)

end Yulang.Demand.Interface.Dag
