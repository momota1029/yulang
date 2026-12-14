import Fresh.EffectCondition

/-! §5.9. A pending choice saves the false continuation, together with
    the answer that short-circuits it. Resolve pops as many frames as
    have accepted the current answer. The stack belongs to one boundary. -/
namespace Fresh.Condition.Stack
open Yulang.Directed Yulang.SignatureRequests Yulang.JunctionEffects
variable {E : Type} {n : Nat} {ext : Signature E}
abbrev Code (n : Nat) (ext : Signature E) := Expr n ext Bool
abbrev Stack (n : Nat) (ext : Signature E) := List (Bool × Code n ext)

inductive State (n : Nat) (ext : Signature E) where
  | eval (x : Code n ext) (pending : Stack n ext)
  | done (b : Bool)

def resolve (b : Bool) : Stack n ext → State n ext
  | [] => .done b
  | (stop,alt)::rest => if b = stop then resolve b rest else .eval alt rest

inductive Move : State n ext → State n ext → Prop where
  | disjoin (k : Bool → Code n ext) (s) :
    Move (.eval (.request (raw .disjoin) () k) s)
      (.eval (k true) ((true,k false)::s))
  | conjoin (k : Bool → Code n ext) (s) :
    Move (.eval (.request (raw .conjoin) () k) s)
      (.eval (k true) ((false,k false)::s))
  | ret (b) (s) : Move (.eval (.pure b) s) (resolve b s)
  | finish (b : Bool) (k : Empty → Code n ext) (s) :
    Move (.eval (.request (raw .finish) b k) s) (resolve b s)

inductive Path : State n ext → State n ext → Prop where
  | here (a) : Path a a
  | next {a b c} (m : Move a b) (p : Path b c) : Path a c

theorem Path.append {a b c : State n ext} (p : Path a b) (q : Path b c) : Path a c := by
  induction p with
  | here => exact q
  | next m _ ih => exact .next m (ih q)

variable [DecidableEq E]

/-- Meaning of the as yet untried branches. A request for another
    handler may occur at any point, including in a saved continuation. -/
def plug (s : Stack n ext) (x : Code n ext) : Code n ext :=
  match s with
  | [] => x
  | (stop,alt)::rest => plug rest (x.bind (fun b => if b = stop then .pure b else run ext alt))

def meaning : State n ext → Code n ext
  | .eval x s => plug s (run ext x)
  | .done b => .pure b

theorem discharge (b) (s : Stack n ext) : meaning (resolve b s) = plug s (.pure b) := by
  induction s with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨stop,alt⟩ := pair
    rw [resolve,plug,Tree.bind_pure]
    split
    · exact ih
    · rfl

theorem preserved {a b : State n ext} (m : Move a b) : meaning a = meaning b := by
  cases m with
  | disjoin k s =>
    simp [meaning,plug,run,raw,operationBody,Capturable,handled]
    congr 2
    funext v
    cases v <;> rfl
  | conjoin k s =>
    simp [meaning,plug,run,raw,operationBody,Capturable,handled]
    congr 2
    funext v
    cases v <;> rfl
  | ret => rw [meaning,run_pure,discharge]
  | finish =>
    rw [discharge]
    simp [meaning,run,raw,operationBody,Capturable,handled]

theorem run_result {x : Code n ext} {b} (path : Path (.eval x []) (.done b)) :
    run ext x = .pure b := by
  have same {a c : State n ext} (p : Path a c) : meaning a = meaning c := by
    induction p with
    | here => rfl
    | next m _ ih => exact (preserved m).trans ih
  exact same path

theorem result {x : Code n ext} {b} (path : Path (.eval x []) (.done b))
    {row} (typed : Tree.BoundedBy row x) : wrap row x = .pure b :=
  (correct typed).trans (run_result path)

/-- Only the three captured operations, no assumptions on the size of
    the continuation tree. The trees are well-founded. -/
inductive Local : Code n ext → Prop where
  | ret (b : Bool) : Local (.pure b)
  | finish (b : Bool) (k : Empty → Code n ext) : Local (.request (raw .finish) b k)
  | disjoin (k : Bool → Code n ext) (ok : ∀ b, Local (k b)) :
      Local (.request (raw .disjoin) () k)
  | conjoin (k : Bool → Code n ext) (ok : ∀ b, Local (k b)) :
      Local (.request (raw .conjoin) () k)

omit [DecidableEq E] in
theorem local_path {x : Code n ext} (closed : Local x) (s : Stack n ext) :
    ∃ b, Path (.eval x s) (resolve b s) := by
  have pick (stop : Bool) (k : Bool → Code n ext)
      (ih : ∀ v s, ∃ b, Path (.eval (k v) s) (resolve b s)) (rest) :
      ∃ b, Path (.eval (k true) ((stop,k false)::rest)) (resolve b rest) := by
    obtain ⟨b,p⟩ := ih true ((stop,k false)::rest)
    rw [resolve] at p
    split at p
    · exact ⟨b,p⟩
    · obtain ⟨r,q⟩ := ih false rest
      exact ⟨r,p.append q⟩
  induction closed generalizing s with
  | ret b => exact ⟨b,.next (.ret b s) (.here _)⟩
  | finish b k => exact ⟨b,.next (.finish b k s) (.here _)⟩
  | disjoin k _ ih =>
    obtain ⟨b,p⟩ := pick true k ih s
    exact ⟨b,.next (.disjoin k s) p⟩
  | conjoin k _ ih =>
    obtain ⟨b,p⟩ := pick false k ih s
    exact ⟨b,.next (.conjoin k s) p⟩

theorem equivalence {x : Code n ext} (closed : Local x) {row} (typed : Tree.BoundedBy row x) (b) :
    Path (.eval x []) (.done b) ↔ wrap row x = .pure b := by
  refine ⟨fun p => result p typed,fun h => ?_⟩
  obtain ⟨v,p⟩ := local_path closed []
  have eq := (result (b := v) p typed).symm.trans h
  cases eq
  exact p

omit [DecidableEq E] in
theorem any_local {A : Type} (xs : List A) (k : A → Code n ext) (ok : ∀ a, Local (k a)) :
    Local ((chooseAny ext xs).bind k) := by
  induction xs with
  | nil => exact .finish false _
  | cons x xs ih =>
    apply Local.disjoin
    intro b
    cases b
    · exact ih
    · exact ok x

omit [DecidableEq E] in
theorem all_local {A : Type} (xs : List A) (k : A → Code n ext) (ok : ∀ a, Local (k a)) :
    Local ((chooseAll ext xs).bind k) := by
  induction xs with
  | nil => exact .finish true _
  | cons x xs ih =>
    apply Local.conjoin
    intro b
    cases b
    · exact ih
    · exact ok x

theorem all_any {A B : Type} (xs : List A) (ys : List B) (cmp : A → B → Bool) (b : Bool) :
    Path (.eval (n := n) ((chooseAll ext xs).bind
      (fun x => (chooseAny ext ys).map (cmp x))) []) (.done b) ↔
    xs.all (fun x => ys.any (cmp x)) = b := by
  have spec := run_all_any (n := n) ext xs ys cmp
  constructor
  · intro p
    exact Tree.pure.inj (spec.symm.trans (run_result p))
  · intro eq
    have closed := all_local (n := n) (ext := ext) xs
      (fun x => (chooseAny ext ys).map (cmp x))
      (fun x => any_local ys (fun y => .pure (cmp x y)) (fun _ => .ret _))
    obtain ⟨v,p⟩ := local_path closed []
    have ev := Tree.pure.inj ((run_result (b := v) p).symm.trans spec)
    rw [← eq,← ev]
    exact p

end Fresh.Condition.Stack

/-! A captured frame owns the slots allocated in the current boundary
    before its answer slot. Mutable cells outside it are shared. -/
namespace Fresh.Condition.Backup
variable {V : Type}
abbrev Cells (V : Type) := Nat → V
abbrev Saved (V : Type) := Nat → Option V

def restore (saved : Saved V) (now : Cells V) : Cells V :=
  fun i => (saved i).getD (now i)

def write (first limit : Nat) (now : Cells V) (saved : Saved V)
    (i : Nat) (value : V) : Cells V × Saved V :=
  (fun j => if j = i then value else now j,
   fun j => if j = i ∧ first ≤ i ∧ i < limit then some ((saved i).getD (now i)) else saved j)

def updates (first limit : Nat) (now : Cells V) (saved : Saved V) :
    List (Nat × V) → Cells V × Saved V
  | [] => (now,saved)
  | (i,v)::rest =>
    let (next,memo) := write first limit now saved i v
    updates first limit next memo rest

theorem invariant (first limit : Nat) (now : Cells V) (saved : Saved V)
    (writes : List (Nat × V)) (i : Nat) :
    let (after,old) := updates first limit now saved writes
    if first ≤ i ∧ i < limit then restore old after i = restore saved now i
    else old i = saved i := by
  induction writes generalizing now saved with
  | nil => simp [updates]
  | cons p rest ih =>
    obtain ⟨j,v⟩ := p
    simp only [updates]
    have step := ih (write first limit now saved j v).1 (write first limit now saved j v).2
    simp only at step
    split at step <;> rename_i h
    · rw [ite_eq_left h,step]
      by_cases hit : i = j
      · subst j; simp [write,restore,h]
      · simp [write,restore,hit]
    · rw [ite_eq_right h,step]
      by_cases hit : i = j
      · subst j; simp [write,h]
      · simp [write,hit]

theorem snapshot (first limit : Nat) (now : Cells V) (writes : List (Nat × V)) (i : Nat) :
    let (after,old) := updates first limit now (fun _ => none) writes
    restore old after i = if first ≤ i ∧ i < limit then now i else after i := by
  have h := invariant first limit now (fun _ => none) writes i
  simp only at h ⊢
  split at h <;> rename_i k
  · rw [ite_eq_left k,h]; rfl
  · rw [ite_eq_right k,restore,h]; rfl

end Fresh.Condition.Backup

namespace Fresh.Condition.Delimiters
variable {F : Type}

/-- Topmost first. An early exit can discard all delimiters introduced
    by the test. A false alternative must reinstall exactly this prefix
    above the caller at the point where the test is resumed. -/
theorem resume (inside : F → Bool) (localFrames caller resumed : List F)
    (within : ∀ f ∈ localFrames, inside f = true)
    (boundary : ∀ f ∈ caller.head?, inside f = false) :
    (localFrames ++ caller).takeWhile inside ++ resumed = localFrames ++ resumed := by
  induction localFrames with
  | nil =>
    cases caller with
    | nil => rfl
    | cons h t => simp [boundary h (by simp)]
  | cons h t ih =>
    simp [within h (by simp), ih (fun f m => within f (by simp [m]))]

end Fresh.Condition.Delimiters
