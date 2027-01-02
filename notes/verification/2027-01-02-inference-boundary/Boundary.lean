import Std

/-!
Each step is a deterministic, terminating tree of adaptive reads followed
by an ordered patch and a result. V includes every observable aspect of a
binding, including origin and sharing identities. Missing keys return none.
The step's entire visible effect, including any effect on failure, must be
encoded in the patch and result. The guard is read-only. No completeness
claim about the Rust observer, key stability or matching of syntax is made.
-/
namespace Yuami.Boundary

abbrev State (K V : Type) := K → Option V
abbrev Log (K V : Type) := List (K × Option V)
abbrev Change (K V A E : Type) := Log K V × Except E A

inductive Tree (K V A E : Type) where
  | finish (change : Change K V A E)
  | ask (key : K) (next : Option V → Tree K V A E)

variable {K V A E : Type}

def eval (s : State K V) : Tree K V A E → Log K V × Change K V A E
  | .finish c => ([], c)
  | .ask k next =>
    let t := eval s (next (s k))
    ((k, s k) :: t.1, t.2)

def Fits (s : State K V) (reads : Log K V) : Prop :=
  ∀ e, e ∈ reads → s e.1 = e.2

theorem validate (old now : State K V) (p : Tree K V A E)
    (ok : Fits now (eval old p).1) : eval now p = eval old p := by
  induction p with
  | finish c => rfl
  | ask k next ih =>
    rw [eval] at ok
    have same : now k = old k := ok (k, old k) (.head _)
    have rest : Fits now (eval old (next (old k))).1 :=
      fun e h => ok e (.tail _ h)
    rw [eval, eval, same, ih (old k) rest]

structure Step (K V A E : Type) where
  tree : Tree K V A E
  saved : Option (Log K V × Change K V A E)
  accept : State K V → Log K V → Bool
  /-- Saved entries were produced by this tree, for some earlier state. -/
  genuine : ∀ entry, saved = some entry → ∃ old, eval old tree = entry
  /-- False negatives are harmless. Acceptance covers every recorded read. -/
  sound : ∀ s log, accept s log = true → Fits s log

def normal (p : Step K V A E) (s : State K V) := (eval s p.tree).2

def choose (p : Step K V A E) (s : State K V) : Change K V A E :=
  match p.saved with
  | none => normal p s
  | some entry => if p.accept s entry.1 then entry.2 else normal p s

theorem one (p : Step K V A E) (s : State K V) : choose p s = normal p s := by
  unfold choose
  cases h : p.saved with
  | none => rfl
  | some entry =>
    change (if p.accept s entry.1 then entry.2 else normal p s) = normal p s
    split
    · rename_i accepted
      obtain ⟨old, produced⟩ := p.genuine entry h
      subst entry
      exact congrArg Prod.snd (validate old s p.tree (p.sound _ _ accepted)).symm
    · rfl

variable [DecidableEq K]

/-- Apply writes and deletions to the current state in order. -/
def applyPatch (s : State K V) : Log K V → State K V
  | [] => s
  | (k, v) :: tail => applyPatch (fun j => if j = k then v else s j) tail

theorem frame (s : State K V) (patch : Log K V) (k : K)
    (untouched : ∀ e, e ∈ patch → k ≠ e.1) : applyPatch s patch k = s k := by
  induction patch generalizing s with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨j,v⟩ := e
    have ne : k ≠ j := untouched (j,v) (.head _)
    rw [applyPatch, ih _ (fun e h => untouched e (.tail _ h)), ite_eq_right ne]

/-- Keep prior outputs, stop at the first error, and preserve the state
at that point. Rollback on error is represented by an empty error patch. -/
def run (pick : Step K V A E → State K V → Change K V A E) (s : State K V) :
    List (Step K V A E) → State K V × List A × Option E
  | [] => (s, [], none)
  | p :: ps =>
    let (patch, outcome) := pick p s
    let now := applyPatch s patch
    match outcome with
    | .error e => (now, [], some e)
    | .ok a =>
      let (last, answers, err) := run pick now ps
      (last, a :: answers, err)

theorem replay (steps : List (Step K V A E)) (s : State K V) :
    run choose s steps = run normal s steps := by
  induction steps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [run, run, one]
    cases normal p s with
    | mk patch outcome =>
      cases outcome with
      | error => rfl
      | ok a =>
        change (_, a :: _, _) = (_, a :: _, _)
        rw [ih]

#print axioms validate
#print axioms one
#print axioms frame
#print axioms replay
end Yuami.Boundary
