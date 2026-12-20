import Yulang.UpperHistory

/-!
# From ordered requirements to the negative slots of a published scheme

Walk the solved shape graph and the *published* type in preorder. Arrows
flip polarity on the input, list elements are positive, and each list
also exposes the upper bound of its invariant element port. A negative
leaf reads its own cap, even if its public name aliases another port.
No selected slot is inferred from the reported type.

This projection concerns the type spine, not effects, nominal names,
product key identity, dictionary evidence, or positive output unions.
The original shape links, names and exposed field order are inputs.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper.History

open Region (Lower)
open Structural.Core (Value output_inclusion)
open Structural.Core.Source.Replay (scalar subset subset_iff maximum maximum_iff entails)
open StructuralBase (Subtype)
open InfiniteRowHygiene (Included)

/-- Every allowed tag, including the no-demand marker, is determined by
the history. Normality also fixes the literal bytes of the cap. -/
def Explains (h : Log) (i : Nat) (c : Cap) :=
  Normal c ∧ ∀ tag, Allows c tag ↔ ∀ b, Origin h i b → Allows (some b) tag

variable {h : Log} {t : Array Cap} {i : Nat} {c : Cap} {n : Nat}

theorem Valid.explains (v : Valid h t) (i : Nat) (c : Cap) :
    Explains h i c ↔ c = get t i := by
  constructor
  · rintro ⟨norm,exact⟩
    apply same_cap norm (v.normal i)
    intro tag; rw [exact,v.exact]
  · rintro rfl
    exact ⟨v.normal i,v.exact i⟩

theorem Explains.ground (e : Explains h i c) (x : Lower) :
    Admits (scalar (n := n) x) c ↔ ∀ b, Origin h i b →
      Subtype Included (scalar (n := n) x) (scalar b) := by
  have ground : Admits (scalar (n := n) x) c ↔
      ∀ b, x.Has (Structural.Core.tag b) → Allows c (some (Structural.Core.tag b)) := by
    cases c <;> simp [Admits,Allows,scalar,output_inclusion]
  rw [ground]
  simp only [e.2,scalar,output_inclusion]
  exact ⟨fun f a m b t => f b t a m,fun f b t a m => f a m b t⟩

private def allUses : Log → List Lower
  | [] => []
  | .use _ a :: h => a :: allUses h
  | _ :: h => allUses h

private theorem used {a : Lower} (m : Origin h i a) : a ∈ allUses h := by
  induction h generalizing i with
  | nil => contradiction
  | cons event h ih =>
    cases event with
    | fresh => exact ih m
    | use j b =>
      rcases m with old|⟨_,rfl⟩
      · exact .tail _ (ih old)
      · exact .head _
    | copy j => exact m.elim ih fun x => ih x.2
    | sweep => obtain ⟨j,y,_⟩ := m; exact ih y

def Minimum (h : Log) (i : Nat) :=
  (∀ a, ¬ Origin h i a) ∨ ∃ a, Origin h i a ∧ ∀ b, Origin h i b → subset a b

/-- A meet of masks is exact on arbitrary structural types precisely
when there is no demand or one original use entails all the others.
This applies even after a final unswept requirement. -/
theorem Explains.structural (e : Explains h i c) :
    (∀ v : Value n, Admits v c ↔ ∀ b, Origin h i b → Subtype Included v (scalar b)) ↔
      Minimum h i := by
  classical
  let xs := ((allUses h).filter (fun a => decide (Origin h i a))).map (i,·)
  have mem (b : Lower) : (i,b) ∈ xs ↔ Origin h i b := by
    simp [xs]
    exact fun m => used m
  cases c with
  | none =>
    have empty (a : Lower) : ¬ Origin h i a := fun m => (e.2 none).mp trivial _ m
    exact ⟨fun _ => .inl empty,fun _ _ => ⟨fun _ a m => (empty a m).elim,by simp [Admits]⟩⟩
  | some cap =>
    constructor
    · intro all
      let best := (maximum (n := n) xs i).1
      have ok : Admits best (some cap) := (all best).mpr <| by
        simpa only [mem] using (maximum_iff xs i best).mp (.refl _)
      obtain ⟨a,m,sub⟩ := (entails xs i cap).mp (ok _ rfl)
      have yes : Admits (scalar (n := n) a) (some cap) := by
        simp only [Admits,Option.some.injEq,forall_eq',scalar,output_inclusion]
        exact (subset_iff _ _).mp sub
      exact .inr ⟨a,(mem a).mp m,fun b u => (subset_iff _ _).mpr
        ((output_inclusion _ _ _).mp ((e.ground a).mp yes b u))⟩
    · intro least v
      constructor
      · intro yes b m
        have self : Admits (scalar (n := n) cap) (some cap) := by simp [Admits,Subtype.refl]
        exact .trans (yes _ rfl) ((e.ground _).mp self b m)
      · intro all b eq
        rcases least with empty|⟨a,m,sub⟩
        · exact False.elim ((e.2 none).mpr (fun x p => (empty x p).elim))
        have yes : Admits (scalar (n := n) a) (some cap) := (e.ground _).mpr
          fun y u => (output_inclusion _ _ _).mpr ((subset_iff _ _).mp (sub y u))
        exact .trans (all a m) (yes b eq)

inductive Shape where
  | leaf (name : Nat)
  | arrow (input output : Nat)
  | list (center : Nat)
  | variant (item : Nat)
  | product (positive negative : List Nat)

inductive Label where
  | input (name : Nat)
  | output
  | arrow
  | list (center : Nat)
  | variant
  | product (arity : Nat)
  deriving DecidableEq

abbrev Token := Label × Cap
abbrev Key := Nat × Bool

structure Frame where
  label : Label
  slot : Option Nat
  children : List Key

def frame (i : Nat) (pos : Bool) : Shape → Frame
  | .leaf name =>
    if pos then ⟨.output,none,[]⟩ else ⟨.input name,some i,[]⟩
  | .arrow x y => ⟨.arrow,none,[(x,!pos),(y,pos)]⟩
  | .list j => ⟨.list j,some j,[(j,true)]⟩
  | .variant child => ⟨.variant,none,[(child,pos)]⟩
  | .product ps ns =>
    let fields := if pos then ps else ns
    ⟨.product fields.length,none,fields.map (·,pos)⟩

def Frame.matchesSlot (f : Frame) (h : Log) (cap : Cap) :=
  match f.slot with
  | none => cap = none
  | some j => Explains h j cap

/-- The only rule for a node consumes its own label and then all its
children. Finite published trees need no acyclicity premise here. -/
inductive Published (h : Log) (p : Array Shape) : List Key → List Token → Prop where
  | done : Published h p [] []
  | step {i : Nat} {pos : Bool} {s : Shape} {rest : List Key} {c : Cap} {tail : List Token} :
    p[i]? = some s →
    (frame i pos s).matchesSlot h c →
    Published h p ((frame i pos s).children ++ rest) tail →
    Published h p ((i,pos)::rest) (((frame i pos s).label,c)::tail)

def compare (t : Array Cap) (p : Array Shape) : List Key → List Token → Bool
  | [],[] => true
  | (j,pos)::rest, x::xs =>
    match p[j]? with
    | none => false
    | some s =>
      let f := frame j pos s
      decide (x = (f.label,f.slot.bind (get t))) && compare t p (f.children ++ rest) xs
  | _,_ => false

theorem compare_iff (v : Valid h t) (p : Array Shape) (todo : List Key) (xs : List Token) :
    compare t p todo xs ↔ Published h p todo xs := by
  have slot (f : Frame) (c : Cap) : f.matchesSlot h c ↔ c = f.slot.bind (get t) := by
    unfold Frame.matchesSlot
    cases f.slot with
    | none => exact Iff.rfl
    | some j => exact v.explains j _
  constructor
  · induction xs generalizing todo with
    | nil =>
      cases todo with
      | nil => exact fun _ => .done
      | cons => intro e; contradiction
    | cons x xs ih =>
      rcases todo with _|⟨⟨j,pos⟩,rest⟩
      · intro e; contradiction
      rw [compare]
      cases eq : p[j]? with
      | none => simp
      | some s =>
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        rintro ⟨rfl,tail⟩
        exact .step eq ((slot _ _).mpr rfl) (ih _ tail)
  · intro m
    induction m with
    | done => rfl
    | step e hit _ ih =>
      rw [compare,e]
      simp only [Bool.and_eq_true,decide_eq_true_eq,Prod.mk.injEq,true_and]
      exact ⟨(slot _ _).mp hit,ih⟩

def check (h : Log) (p : Array Shape) (root : Nat) (xs : List Token) :=
  match replay h with
  | none => false
  | some t => decide (t.size = p.size) && compare t p [(root,true)] xs

theorem check_iff (h : Log) (p : Array Shape) (root : Nat) (xs : List Token) :
    check h p root xs ↔
      (∃ t, replay h = some t ∧ t.size = p.size) ∧ Published h p [(root,true)] xs := by
  unfold check
  cases e : replay h with
  | none => simp
  | some a => simp [compare_iff (valid e)]

/-- Snapshots and ordered stores read at one actual sweep of the
publishing producer. The graph and visit order are in the event log. -/
structure SweepObservation where
  before : List Cap
  after : List Cap
  writes : List Replay.Write

/-- Consume the most recent observation at each sweep and none at other
events. A checkpoint always reconstructs its input from the preceding
events rather than trusting the recorded snapshots. -/
def checkSweeps : Log → List SweepObservation → Bool
  | [], observations => observations.isEmpty
  | .fresh :: h, observations | .copy _ :: h, observations
  | .use _ _ :: h, observations => checkSweeps h observations
  | .sweep g order :: h, o :: observations =>
    checkpointWithWrites h o.before g order o.after o.writes && checkSweeps h observations
  | .sweep _ _ :: _, [] => false

def ObservedSweeps : Log → List SweepObservation → Prop
  | [], observations => observations = []
  | .fresh :: h, observations | .copy _ :: h, observations
  | .use _ _ :: h, observations => ObservedSweeps h observations
  | .sweep g order :: h, o :: observations =>
      replay h = some o.before.toArray ∧
      replay (.sweep g order :: h) = some o.after.toArray ∧
      o.writes = Replay.expectedWrites g (initial g (get o.before.toArray)) order ∧
      Replay.applyWrites o.before.toArray o.writes = some o.after.toArray ∧
      ObservedSweeps h observations
  | .sweep _ _ :: _, [] => False

theorem checkSweeps_iff (h : Log) (observations : List SweepObservation) :
    checkSweeps h observations = true ↔ ObservedSweeps h observations := by
  induction h generalizing observations with
  | nil => cases observations <;> simp [checkSweeps, ObservedSweeps]
  | cons e h ih =>
    cases e with
    | fresh => exact ih observations
    | copy => exact ih observations
    | use => exact ih observations
    | sweep g order =>
      cases observations with
      | nil => simp [checkSweeps, ObservedSweeps]
      | cons o os =>
        simp only [checkSweeps, ObservedSweeps, Bool.and_eq_true, ih]
        constructor
        · rintro ⟨ok, tail⟩
          obtain ⟨entry, exit, exactWrites⟩ := (checkpointWithWrites_iff ..).mp ok
          exact ⟨entry, exit, exactWrites, checkpoint_stores ok, tail⟩
        · rintro ⟨entry, exit, exactWrites, _, tail⟩
          exact ⟨(checkpointWithWrites_iff ..).mpr ⟨entry, exit, exactWrites⟩, tail⟩

/-- The checked publication uses the same producer history for the
observed sweeps and for the negative slots of the published type. -/
def checkWithWrites (h : Log) (p : Array Shape) (root : Nat) (xs : List Token)
    (observations : List SweepObservation) :=
  check h p root xs && checkSweeps h observations

theorem checkWithWrites_iff (h : Log) (p : Array Shape) (root : Nat) (xs : List Token)
    (observations : List SweepObservation) :
    checkWithWrites h p root xs observations = true ↔
      (∃ t, replay h = some t ∧ t.size = p.size) ∧
      Published h p [(root,true)] xs ∧ ObservedSweeps h observations := by
  simp [checkWithWrites, check_iff, checkSweeps_iff, and_assoc]

end Yulang.UnifiedInference.SccProjection.Upper.History
