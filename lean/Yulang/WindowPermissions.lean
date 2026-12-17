import Yulang.WindowInputs
import Yulang.RustVisibility

/-!
# Window::visible before projection to a single operation

The compiler folds whole grants in newest-first order. The specification
crosses every parameter and undoes those outside the installation.
Masks alone decide visibility at zero incoming weight. For signed input
one must keep the individual crossings or their coordinate counts.

Owner ids here name delimiters, including their kind and (for installations)
their slot. A scope id used in a weight is independent of a delimiter id.
Neither these ids nor the coordinates assigned to scopes must be unique.
-/

namespace Yulang.WindowPermissions

open Directed OperationalTyping
open UnifiedInference.SignedHandler (cross back Path)
open UnifiedInference.SequentialExecution.Windows.Origins (Source)

inductive Grant where
  | hidden
  | glob
  | only (ids : List Nat)
deriving DecidableEq

/-- Hidden and Only [] reject the same parents, but only Hidden is
dropped from the new frame vector. Keep them distinct for composition. -/
def Grant.mask : Grant → CallbackDenial.Grant
  | .hidden => some []
  | .glob => none
  | .only xs => some xs

def Grant.allows (g : Grant) (parent : Nat) := CallbackDenial.allows parent g.mask

def Grant.meet : Grant → Grant → Grant
  | .glob, b => b
  | a, .glob => a
  | .only xs, .only ys => .only (xs.filter ys.contains)
  | _, _ => .hidden

theorem Grant.meet_allows (a b : Grant) (p : Nat) :
    (a.meet b).allows p = (a.allows p && b.allows p) := by
  apply Bool.eq_iff_iff.mpr
  cases a <;> cases b <;>
    simp [meet, allows, mask, CallbackDenial.allows]

theorem Grant.meet_hidden (a b : Grant) :
    a.meet b = .hidden ↔ a = .hidden ∨ b = .hidden := by
  cases a <;> cases b <;> simp [meet]

abbrev Entry := Nat × Grant
abbrev History := List Entry

def permissions (hs : History) : ReturnedVisibility.Masks Nat :=
  hs.map fun w => (w.1, w.2.allows)

def kept (live installed : List Nat) (hs : History) :=
  hs.filter fun w => RustVisibility.keep.eval #v[live.contains w.1, installed.contains w.1]

/-- The loop acting on the full grant, without first choosing a parent. -/
def compose (live installed : List Nat) (hs : History) (offer : Grant) : Grant :=
  hs.foldl (fun g w =>
    if RustVisibility.keep.eval #v[live.contains w.1, installed.contains w.1]
    then g.meet w.2 else g) offer

theorem compose_fold (live installed : List Nat) (hs : History) (offer : Grant) :
    compose live installed hs offer = (kept live installed hs).foldl
      (fun g w => g.meet w.2) offer := by
  simp [compose, kept, List.foldl_filter]

theorem compose_allows (live installed : List Nat) (hs : History) (offer : Grant) (p : Nat) :
    (compose live installed hs offer).allows p =
    RustVisibility.checkWindow none (offer.allows p) live installed
      (ReturnedVisibility.observe p (permissions hs)) := by
  induction hs generalizing offer with
  | nil => rfl
  | cons w ws ih =>
    simp only [compose, RustVisibility.checkWindow, permissions, ReturnedVisibility.observe,
      List.map_cons, List.foldl_cons] at *
    split <;> simp only [ih, Grant.meet_allows]

theorem compose_hidden (live installed : List Nat) (hs : History) (offer : Grant) :
    compose live installed hs offer = .hidden ↔
      offer = .hidden ∨ ∃ w ∈ kept live installed hs, w.2 = .hidden := by
  rw [compose_fold]
  induction kept live installed hs generalizing offer with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons, ih, Grant.meet_hidden]
    simp [or_assoc]

variable {n : Nat} (coord : Nat → Fin n)

/-- All input crossings and the inverse transports for the scopes
outside the delimiter. -/
def path (live installed : List Nat) (hs : History) : Path n Nat :=
  ReturnedVisibility.travel coord live installed (permissions hs)

/-- Compiled positive crossings. Do not replace two denials by one. -/
def forward (hs : History) : Path n Nat :=
  ReturnedVisibility.inward coord (permissions hs)

theorem forward_exact (live installed : List Nat) (hs : History) (o : Occurrence n Nat) :
    cross (forward coord (kept live installed hs)) o =
      cross (path coord live installed hs) o := by
  rw [path, ReturnedVisibility.return_cancel]
  simp only [forward, permissions, List.filter_map]
  rfl

theorem backward_exact (live installed : List Nat) (hs : History) (o : Occurrence n Nat) :
    back (forward coord (kept live installed hs)) o =
      back (path coord live installed hs) o := by
  have h := forward_exact coord live installed hs
    (back (forward coord (kept live installed hs)) o)
  rw [UnifiedInference.SignedHandler.cross_back] at h
  exact (UnifiedInference.SignedHandler.back_cross _ _).symm.trans (congrArg _ h.symm)

/-- Per-candidate test with the original offer as a separate gate. -/
def eligible (live installed : List Nat) (hs : History) (offer : Grant)
    (o : Occurrence n Nat) : Prop :=
  offer.allows o.key ∧ Capturable [o.key] (cross (path coord live installed hs) o)

theorem fresh (live installed : List Nat) (hs : History) (offer : Grant) (p : Nat) :
    (compose live installed hs offer).allows p = true ↔
    eligible coord live installed hs offer (raw p) := by
  rw [compose_allows, RustVisibility.checkWindow_eq,
    ReturnedVisibility.window_exact coord]
  rfl

def denials (live installed : List Nat) (hs : History) (p : Nat) :=
  (kept live installed hs).filterMap (fun x => if x.2.allows p then none else some x.1)

/-- Keep negative input, repeated owners and unequal grants. -/
theorem signed (live installed : List Nat) (hs : History) (offer : Grant)
    (o : Occurrence n Nat) :
    eligible coord live installed hs offer o ↔
      offer.allows o.key ∧ ∀ i, o.weights i +
        (((denials live installed hs o.key).map coord).count i : Int) = 0 := by
  rw [eligible, path, ReturnedVisibility.balance]
  simp only [List.mem_singleton, true_and, ReturnedVisibility.pending,
    ReturnedVisibility.protection, ReturnedVisibility.observe, permissions,
    List.filter_map, List.filterMap_map]
  rfl

/-- The frame carries the scopes where its delimiter was installed. -/
structure Frame where
  owner : Nat
  grant : Grant
  installed : List Nat
deriving DecidableEq

def Frame.update (f : Frame) (live : List Nat) (hs : History) : Frame :=
  { f with grant := compose live f.installed hs f.grant }

def Frame.available (f : Frame) (live : List Nat) (hs : History) :=
  !(f.grant == .hidden || (kept live f.installed hs).any (fun w => w.2 == .hidden))

theorem Frame.available_iff (f : Frame) (live : List Nat) (hs : History) :
    f.available live hs = true ↔ (f.update live hs).grant ≠ .hidden := by
  simp [available, update, compose_hidden]
  intro _
  exact ⟨fun h i m => h i _ m rfl, fun h i _ m eq => h i (eq ▸ m)⟩

def insert (live : List Nat) (hs : History) (here : List Frame) (f : Frame) : List Frame :=
  if here.any (fun p => p.owner == f.owner) then here
  else
    let fresh := f.update live hs
    if fresh.grant == .hidden then here else here ++ [fresh]

def window (origin caller : List Frame) (live : List Nat) (hs : History) :=
  caller.foldl (insert live hs) origin

def owned (id : Nat) (fs : List Frame) := fs.filter fun f => f.owner == id

def first (id : Nat) (live : List Nat) (hs : History) (caller : List Frame) :=
  caller.find? (fun f => f.owner == id && f.available live hs)

theorem insert_eq (id : Nat) (live : List Nat) (hs : History)
    (here : List Frame) (f : Frame) :
    owned id (insert live hs here f) =
      if owned id here = [] ∧ f.owner = id ∧ f.available live hs then
        [f.update live hs] else owned id here := by
  have h : (here.any (fun p => p.owner == id)) = false ↔ owned id here = [] := by
    simp [owned, List.filter_eq_nil_iff]
  by_cases own : f.owner = id
  · subst id
    simp only [insert, Frame.available_iff, ← h]
    cases heq : here.any (fun p => p.owner == f.owner) with
    | true => simp
    | false =>
      have none := h.mp heq
      unfold owned at none
      by_cases ok : compose live f.installed hs f.grant = .hidden <;>
        simp [ok, owned, Frame.update, none]
  simp only [insert]
  split
  · simp [own]
  split
  · simp [own]
  simp [owned, own, Frame.update]

/-- Origin frames win, including those denying this particular parent.
Otherwise the first surviving frame wins. An Only [] entry survives
and shadows subsequent entries, whereas Hidden drops out. -/
theorem owner (id : Nat) (live : List Nat) (hs : History)
    (origin caller : List Frame) :
    owned id (window origin caller live hs) =
      if owned id origin = [] then
        ((first id live hs caller).map (fun f => f.update live hs)).toList
      else owned id origin := by
  induction caller generalizing origin with
  | nil => simp [window, first]
  | cons f fs ih =>
    change owned id (window (insert live hs origin f) fs live hs) = _
    rw [ih, insert_eq]
    by_cases here : owned id origin = []
    · by_cases choose : f.owner = id ∧ f.available live hs
      · simp [here, choose, first]
      · simp [here, choose, first]
    · simp [here]

def offers (fs : List Frame) : List (Nat × CallbackDenial.Grant) :=
  fs.map fun f => (f.owner, f.grant.mask)

def admitted (fs : List Frame) (id p : Nat) :=
  (owned id fs).any (fun f => f.grant.allows p)

theorem accepts (src : Source) (fs : List Frame) (id : Nat) :
    ({src with offers := offers fs} : Source).accepts id = admitted fs id src.parent := by
  apply Bool.eq_iff_iff.mpr
  simp [Source.accepts, offers, admitted, Grant.allows, owned, List.any_eq_true]

def reachable (id : Nat) (origin caller : List Frame) (live : List Nat) (hs : History)
    (o : Occurrence n Nat) : Prop :=
  if owned id origin = [] then
    ∃ f, first id live hs caller = some f ∧ eligible coord live f.installed hs f.grant o
  else admitted origin id o.key = true ∧ Capturable [o.key] o

theorem window_exact (id : Nat) (origin caller : List Frame) (live : List Nat)
    (hs : History) (p : Nat) :
    admitted (window origin caller live hs) id p = true ↔
      reachable coord id origin caller live hs (raw p) := by
  rw [admitted, owner, reachable]
  by_cases missing : owned id origin = []
  · cases pick : first id live hs caller with
    | none => simp [missing]
    | some f => simp [missing, Frame.update, fresh coord]
  simp [missing, admitted, Capturable, raw]

/-- Pass the handler projection of a compiled window to the VM source.
Repeated owners in either input are permitted. -/
theorem source (src : Source) (origin caller : List Frame) (live : List Nat)
    (hs : History) (id : Nat) :
    ({src with offers := offers (window origin caller live hs)} : Source).accepts id = true ↔
      reachable coord id origin caller live hs (raw src.parent) := by
  rw [accepts, window_exact coord]

/-- A negative coordinate makes the distinction between the first
and the second visit observable. A Boolean meet by itself can never
handle general incoming debt, even when it stores the complete grant. -/
theorem mask_insufficient (i key : Nat) :
    ¬ ∃ test : Grant → Occurrence n Nat → Prop, ∀ hs : History, ∀ o : Occurrence n Nat,
      o.key = key → (test (compose [] [] hs .glob) o ↔ eligible coord [] [] hs .glob o) := by
  let debt : Occurrence n Nat := release (coord i) allowNone (raw key)
  rintro ⟨test, exactness⟩
  have once := exactness [(i, .hidden)] debt rfl
  have twice := exactness [(i, .hidden),(i, .hidden)] debt rfl
  have valid : eligible coord [] [] [(i,.hidden)] .glob debt := by
    change true = true ∧ Capturable [key] (protect (coord i) allowNone debt)
    rw [show protect (coord i) allowNone debt = raw key by simp [debt]]
    exact ⟨rfl, List.mem_singleton_self _, fun _ => rfl⟩
  have bad := (twice.mp (once.mpr valid)).2.2 (coord i)
  change (protect (coord i) allowNone (protect (coord i) allowNone debt)).weights (coord i) = 0 at bad
  rw [show protect (coord i) allowNone debt = raw key by simp [debt]] at bad
  simp [protect, shift, allowNone, raw] at bad

end Yulang.WindowPermissions
