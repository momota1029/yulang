import Yulang.BoundarySelection
import Yulang.SignedCallback

/-!
Small Boolean decisions shared by the compiler, VM and §5.4 proofs.
Each input is an observation at one candidate (membership in the caller,
overlap of scope sets, etc.). Lazy inputs stand for pure terminating tests.
The printer generates the Rust module; the theorems concern the interpretation
of the very same expressions. See RunRustVisibility for the byte comparison.
Rust evaluation, the enclosing loops and the extraction of the observations
from source are outside this correspondence.
-/
namespace Yulang.RustVisibility
open ReturnedVisibility

inductive Guard (n : Nat) where
  | input (i : Fin n)
  | neg (a : Guard n)
  | both (a b : Guard n)
  | either (a b : Guard n)

def Guard.eval (v : Vector Bool n) : Guard n → Bool
  | .input i => v[i]
  | .neg a => !(a.eval v)
  | .both a b => a.eval v && b.eval v
  | .either a b => a.eval v || b.eval v

def bypass : Guard 2 := .either (.neg (.input 0)) (.neg (.input 1))

def active : Guard 2 := .both (.input 0) (.neg (.input 1))

def checkSelection (live : List Nat) (history : BoundarySelection.Windows) :=
  (history.filter (fun w => active.eval #v[live.contains w.1, w.2])).map Prod.fst

theorem checkSelection_eq (live : List Nat) (history : BoundarySelection.Windows) :
    checkSelection live history = BoundarySelection.select live history := by rfl

def keep : Guard 2 := .either (.neg (.input 0)) (.input 1)
def leave : Guard 2 := .either (.input 0) (.input 1)
def block : Guard 2 := .either (.input 0) (.input 1)
def skip : Guard 3 := .either (.input 0) (.both (.input 1) (.input 2))

/-- Apply the compiler's decision to every crossed window, newest first. -/
def checkWindow (origin : Option Bool) (offer : Bool) (caller installed : List Nat)
    (hs : History) : Bool :=
  origin.getD (hs.foldl (fun visible w =>
    if keep.eval #v[caller.contains w.1, installed.contains w.1] then visible && w.2
    else visible) offer)

theorem checkWindow_eq (origin : Option Bool) (offer : Bool) (caller installed : List Nat)
    (hs : History) :
    checkWindow origin offer caller installed hs = window origin offer caller installed hs := by
  rfl

theorem release_eq (before : Nat) (caller closure : List Nat) (hs : Masks Key) :
    hs.dropWhile (fun w =>
      leave.eval #v[decide (w.1 > before), (reentered caller closure).contains w.1]) =
    pop (fun i => decide (i > before) || (reentered caller closure).contains i) hs := by
  rfl

def checkBlock (installed ids : List Nat) :=
  block.eval #v[ids.isEmpty, ids.any (fun i => installed.contains i)]

def checkShot (prior owner fresh admit : Bool) (installed ids : List Nat) :=
  prior || (fresh && skip.eval #v[!admit, owner, checkBlock installed ids])

theorem checkShot_eq (prior owner fresh admit : Bool) (installed ids : List Nat) :
    checkShot prior owner fresh admit installed ids = route prior owner fresh admit installed ids := by
  rfl

theorem vm_eq_checkShot (prior owner fresh admit : Bool) (installed ids : List Nat) :
    (let bypass := if owner && fresh && checkBlock installed ids then true else prior
     if fresh && !admit then true else bypass) = checkShot prior owner fresh admit installed ids :=
  vm_eq_route prior owner fresh admit installed ids

open UnifiedInference.QualifiedExecution.RecursiveForwarding
open Directed OperationalTyping

variable {n : Nat} {Key Atom : Type} {s : Shape} [DecidableEq Key]

private theorem all_granted (hs : History) (b : Bool) :
    window none b [] [] hs = (b && hs.all Prod.snd) := by
  induction hs generalizing b with
  | nil => simp [window]
  | cons w hs ih =>
    change window none (b && w.2) [] [] hs = _
    rw [ih]
    simp [Bool.and_assoc]

omit [DecidableEq Key] in
/-- A raw request crossing any number of inward masks. Repeated
coordinates are allowed. This does not collapse signed paths that
can also contain releases to a conjunction. -/
theorem bypass_all (coord : Nat → Fin n) (i : Nat) (p : Permission Key)
    (hs : Masks Key) (k : Key) :
    bypass.eval #v[p k, (observe k hs).all Prod.snd] = false ↔
      Capturable [k] (UnifiedInference.SignedHandler.cross
        (inward coord ((i,p) :: hs)) (raw k)) := by
  have h := window_exact coord [] [] ((i,p) :: hs) k none true
  rw [return_cancel, all_granted] at h
  have keep : hs.filter (fun _ => true) = hs := List.filter_eq_self.mpr (by simp)
  simpa [keep, observe, bypass, Guard.eval] using h

omit [DecidableEq Key] in
/-- Graph::protected_exits tests the two grants on a resolved source
and callback input. For an ordinary direct parameter the second grant
is universal. This is the raw, doubly contravariant case. -/
theorem bypass_eq (coord : Nat → Fin n) (i j : Nat) (p q : Permission Key) (k : Key) :
    bypass.eval #v[p k, q k] = false ↔
      Capturable [k] (UnifiedInference.SignedHandler.cross
        (inward coord [(i,p), (j,q)]) (raw k)) := by
  have h := window_exact coord [] [] [(i,p), (j,q)] k none true
  rw [return_cancel] at h
  simpa [window, observe, bypass, Guard.eval] using h

omit [DecidableEq Key] in
/-- Instantiate the signed call theorem using the generated selection
predicate on every element of a resolved history. The unoptimized side
retains every live window. Even an inverse callback can carry debts. -/
theorem selected_call {a b : Shape} (coord : Nat → Fin n) (grant : Nat → Permission Key)
    {live : List Nat} {history : BoundarySelection.Windows}
    (faithful : BoundarySelection.Faithful grant live history) (credits : List Nat)
    (f : Value n Key Atom (.arrow a b)) (t : Tree n Key Atom a) :
    let ids := checkSelection live history
    let p := SignedCallback.path coord grant ids credits
    Transfer.denote coord grant ⟨BoundarySelection.active live history, credits⟩ f t =
      DirectedHigherOrder.mapBoth (UnifiedInference.SignedHandler.cross p)
        (Transfer.denote coord grant (SignedCallback.outgoing ids credits Transfer.empty))
        (f (DirectedHigherOrder.mapBoth (UnifiedInference.SignedHandler.back p)
          (Transfer.denote coord grant (SignedCallback.incoming ids credits Transfer.empty)) t)) := by
  have eq := (BoundarySelection.restrict faithful).values coord .guard f
  rw [checkSelection_eq]
  change Transfer.wrap coord grant .release credits
    (Transfer.wrap coord grant .guard (BoundarySelection.active live history) f) t = _
  rw [← eq]
  exact SignedCallback.call coord grant _ credits f t

def hit (c : Candidate n Key Atom s) (k : Key) :=
  decide (k = c.key) && match c.site with
    | .callback origin offer caller installed hs =>
      checkWindow origin offer caller installed (observe c.key hs)
    | .shot prior owner fresh admit installed gs =>
      !checkShot prior owner fresh admit installed (protection (observe c.key gs))

theorem hit_eq (c : Candidate n Key Atom s) (k : Key) : hit c k = c.hit k := by
  rcases c with ⟨key, site, arm⟩
  cases site <;> simp [hit, Candidate.hit, Site.visible, checkWindow_eq, checkShot_eq, vm_eq_route]

theorem passes_iff (coord : Nat → Fin n) (cs : List (Candidate n Key Atom s)) (k : Key) :
    passes (stack coord cs) (raw k) ↔ ∀ c ∈ cs, hit c k = false := by
  simp only [hit_eq, passes_exactly]

open UnifiedInference.PartialEvaluation (Result)
open UnifiedInference.SignedHandler (cross back)

/-- Scan the projected candidates nearest first. The skipped prefix is
reinstalled on resumption, never the matched delimiter itself. The stack
is the resolved identity-return stack for this operation, not a claim
that filtering other VM frames commutes with arbitrary future sends. -/
def dispatch (coord : Nat → Fin n) (cs : List (Candidate n Key Atom s)) (k : Key)
    (p : Atom) (next : Atom → Result n Key Atom s) : Result n Key Atom s :=
  let skip := fun c => !hit c k
  let inner := cs.takeWhile skip
  match cs.dropWhile skip with
  | [] => .request (raw k) p (fun a => through (stack coord inner) (next a))
  | c :: outer =>
    let path := (c.site.resolve coord c.key).getD []
    through (stack coord outer) ((c.arm p (fun a =>
      (through (stack coord inner) (next a)).mapRequests (cross path))).mapRequests (back path))

theorem dispatch_eq (coord : Nat → Fin n) (cs : List (Candidate n Key Atom s)) (k : Key)
    (p : Atom) (next : Atom → Result n Key Atom s) :
    dispatch coord cs k p next = through (stack coord cs) (.request (raw k) p next) := by
  let skip := fun c : Candidate n Key Atom s => !hit c k
  have skipped : ∀ c ∈ cs.takeWhile skip, c.hit k = false := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      by_cases h : skip c = true
      · rw [List.takeWhile_cons, ite_eq_left h]
        simp only [List.mem_cons]
        rintro x (rfl | hx)
        · simpa [skip, hit_eq] using h
        exact ih x hx
      · simp [h]
  have split : cs.takeWhile skip ++ cs.dropWhile skip = cs := List.takeWhile_append_dropWhile
  unfold dispatch
  change (match cs.dropWhile skip with | [] => _ | _ :: _ => _) = _
  cases eq : cs.dropWhile skip with
  | nil =>
    rw [eq, List.append_nil] at split
    rw [split] at skipped
    have e := (miss coord cs k p next skipped).symm
    simp only [skip] at split
    simpa only [split] using e
  | cons c outer =>
    have found := List.head_dropWhile_not (l := cs) skip (by simp [eq])
    have chosen : c.hit k = true := by
      simp only [eq, List.head_cons] at found
      simpa [skip, hit_eq] using found
    obtain ⟨path, ok, e⟩ := first coord (cs.takeWhile skip) outer c k p next skipped chosen
    rw [eq] at split
    rw [split] at e
    simpa only [ok, Option.getD_some] using e.symm

/-- Parenthesize all nested binary expressions. The root needs no parentheses. -/
private def Guard.rust (args : Vector (String × Bool) n) : Guard n → String
  | .input i => args[i].1 ++ if args[i].2 then "()" else ""
  | .neg a => "!" ++ a.rust args
  | .both a b => "(" ++ a.rust args ++ " && " ++ b.rust args ++ ")"
  | .either a b => "(" ++ a.rust args ++ " || " ++ b.rust args ++ ")"

private def function (name : String) (args : Vector (String × Bool) n) (expr : Guard n) :=
  let params := args.toList.map fun (k, delayed) =>
    k ++ if delayed then ": impl FnOnce() -> bool" else ": bool"
  let body := match expr with
    | .either a b => a.rust args ++ " || " ++ b.rust args
    | .both a b => a.rust args ++ " && " ++ b.rust args
    | e => e.rust args
  "pub(crate) fn " ++ name ++ "(" ++ String.intercalate ", " params ++ ") -> bool {\n    " ++
    body ++ "\n}\n"

def source : String :=
  "// Generated by lean/RunRustVisibility.lean from Yulang.RustVisibility.\n\n" ++
  String.intercalate "\n" [
    function "bypass" #v[("inner", false), ("outer", true)] bypass,
    function "active" #v[("live", false), ("glob", false)] active,
    function "keep" #v[("caller", false), ("installed", true)] keep,
    function "leave" #v[("fresh", false), ("reentered", true)] leave,
    function "block" #v[("empty", false), ("overlap", true)] block,
    function "skip" #v[("denied", false), ("owner", false), ("blocks", true)] skip]

end Yulang.RustVisibility
