import Yulang.UpperReplay

/-!
# Histories of upper-bound calls

Histories keep the newest event at the head so that copies and graph
clones can share a prefix. The reference relation `Origin` follows
individual requirements in time. It neither reads a cap nor performs a
meet. A copy sees exactly the facts available at its creation. Each pass
closes the facts already present over paths in *that pass's graph*.

The executable replay starts from an empty table. It needs the actual
port allocations, requirements, copies, graphs and pop orders, not a
precomputed demand table or any intermediate upper bound. Requirements
must be canonical, but can use all u8 bits and both flags.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper.History

open Region (Lower)
open Rust (Loop)

inductive Event where
  | fresh
  | copy (src : Nat)
  | use (i : Nat) (a : Lower)
  | sweep (g : Graph) (order : List Nat)

abbrev Log := List Event

def ports : Log → Nat
  | [] => 0
  | .fresh :: h | .copy _ :: h => ports h + 1
  | _ :: h => ports h

/-- A use reaches a port by directed paths inside sweeps and by
point-in-time copies between sweeps. The empty path preserves old uses. -/
def Origin : Log → Nat → Lower → Prop
  | [], _, _ => False
  | .fresh :: h, j, a => Origin h j a
  | .copy i :: h, j, a => Origin h j a ∨ j = ports h ∧ Origin h i a
  | .use i b :: h, j, a => Origin h j a ∨ i = j ∧ b = a
  | .sweep g _ :: h, j, a => ∃ i, Origin h i a ∧ Path g i j

def get (a : Array Cap) (i : Nat) := a[i]?.getD none

def edges (g : Graph) :=
  (List.range g.size).all fun i => (next g i).all fun j => decide (j < g.size)

theorem edges_iff (g : Graph) : edges g ↔ Bounded g := by
  simp only [edges,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  exact ⟨fun h _ _ e => h _ (source_lt e) _ e,fun h _ _ _ e => h e⟩

def applyEvent (t : Array Cap) : Event → Option (Array Cap)
  | .fresh => some (t.push none)
  | .copy i => if i < t.size then some (t.push (get t i)) else none
  | .use i b =>
    if i < t.size ∧ Lower.canonical b.scalars = b.scalars then
      some (t.setIfInBounds i (meet (get t i) (some b)))
    else none
  | .sweep g order =>
    if g.size = t.size ∧ edges g then
      Replay.follow g (initial g (get t)) order
    else none

def replay : Log → Option (Array Cap)
  | [] => some #[]
  | e::h => (replay h).bind fun t => applyEvent t e

variable {h : Log} {t a : Array Cap} {i j : Nat} {g : Graph}
  {order : List Nat} {b : Lower}

def Normal (u : Cap) := ∀ x, u = some x → x.Normal

private theorem merged {u v : Cap} (hu : Normal u) (hv : Normal v) : Normal (meet u v) := by
  cases u <;> cases v
  · exact hu
  · exact hv
  · exact hu
  intro x e
  cases e
  exact normal_meet _ _

private def NormalState (s : State) := ∀ i, Normal (s.read i)

private theorem sent {s : State} {u : Cap} (hu : Normal u) (hs : NormalState s) (j : Nat) :
    NormalState (send u s j) := by
  intro i
  unfold send
  dsimp only
  split
  · exact hs i
  by_cases eq : j = i
  · subst j
    by_cases inRange : i < s.table.size
    · simpa only [State.read,Array.getElem?_setIfInBounds,inRange,↓reduceIte,Option.getD_some]
        using merged (hs i) hu
    simp [State.read,inRange,Normal]
  simpa only [State.read,Array.getElem?_setIfInBounds,eq,↓reduceIte] using hs i

private theorem scanned {s : State} {u : Cap} (hu : Normal u) (hs : NormalState s)
    (xs : List Nat) : NormalState (scan u s xs) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons j xs ih => exact ih (sent hu hs j)

private theorem finished {s r : State} (hs : NormalState s) (run : Loop g s order r) :
    NormalState r := by
  induction run with
  | done => exact hs
  | @step table i xs order r _ ih =>
    exact ih (scanned (s := ⟨table,xs⟩) (hs i) (fun j => hs j) (next g i))

structure Valid (h : Log) (t : Array Cap) : Prop where
  size : t.size = ports h
  normal : ∀ i, Normal (get t i)
  exact : ∀ i tag, Allows (get t i) tag ↔
    ∀ b, Origin h i b → Allows (some b) tag

theorem Valid.inside (v : Valid h t) (occurs : Origin h i b) : i < t.size := by
  apply Nat.lt_of_not_ge
  intro ge
  have none : Allows (get t i) none := by simp [get,ge,Allows]
  exact (v.exact i _).mp none b occurs

private theorem Valid.pass (v : Valid h t) (size : g.size = t.size) (ok : Bounded g)
    (run : Loop g (initial g (get t)) order ⟨a,[]⟩) : Valid (.sweep g order :: h) a := by
  obtain ⟨done,c,_⟩ := run.run.exact ok (start _ _)
  refine ⟨c.size.trans (size.trans v.size),?_,?_⟩
  · have init : NormalState (initial g (get t)) := by
      intro k
      by_cases hk : k < g.size
      · rw [initial_read hk]; exact v.normal k
      simp [State.read,initial,hk,Normal]
    exact finished init run
  · intro k tag
    refine (c.exact done k tag).trans ?_
    simp only [Required,v.exact,Origin]
    constructor
    · rintro accept x ⟨i,old,p⟩
      exact accept i (size.symm ▸ v.inside old) p x old
    · exact fun f i _ p x old => f x ⟨i,old,p⟩

private theorem Valid.step (v : Valid h t) {e : Event} (ok : applyEvent t e = some a) :
    Valid (e::h) a := by
  cases e with
  | fresh =>
    cases ok
    refine ⟨by simp [ports,v.size],?_,?_⟩
    · intro j
      by_cases eq : j = t.size
      · simp [get,eq,Normal]
      simpa [Array.getElem?_push,get,eq] using v.normal j
    · intro j tag
      by_cases eq : j = t.size
      · subst j
        simpa [Origin,get] using v.exact t.size tag
      simpa [Array.getElem?_push,Origin,get,eq] using v.exact j tag
  | copy i =>
    rw [applyEvent] at ok
    split at ok <;> try contradiction
    cases ok
    refine ⟨by simp [ports,v.size],?_,?_⟩
    · intro j
      by_cases eq : j = t.size
      · simpa [get,eq] using v.normal i
      simpa [Array.getElem?_push,get,eq] using v.normal j
    · intro j tag
      by_cases eq : j = t.size
      · subst j
        have old (x : Lower) : ¬ Origin h t.size x := fun m => Nat.lt_irrefl _ (v.inside m)
        simpa [Origin,get,old,v.size.symm] using v.exact i tag
      simpa [Array.getElem?_push,Origin,get,v.size.symm,eq] using v.exact j tag
  | use i b =>
    rw [applyEvent] at ok
    split at ok <;> try contradiction
    rename_i good
    cases ok
    have hm : Normal (some b) := by intro y h; cases h; exact good.2
    refine ⟨by simp [ports,v.size],?_,?_⟩
    · intro j
      by_cases eq : i = j
      · subst j
        simpa [get,good.1] using merged (v.normal i) hm
      simpa [get,eq] using v.normal j
    · intro j tag
      by_cases eq : i = j
      · subst j
        have r : get (t.setIfInBounds i (meet (get t i) (some b))) i =
            meet (get t i) (some b) := by simp [get,good.1]
        rw [r,allows_meet,v.exact]
        simp [Origin,or_imp,forall_and]
      simpa [get,Origin,eq] using v.exact j tag
  | sweep g order =>
    rw [applyEvent] at ok
    split at ok <;> try contradiction
    rename_i good
    exact v.pass good.1 ((edges_iff _).mp good.2) (Replay.follow_iff.mp ok)

theorem valid (checked : replay h = some t) : Valid h t := by
  induction h generalizing t with
  | nil =>
    cases checked
    exact ⟨rfl,by simp [get,Normal],by simp [Origin,get,Allows]⟩
  | cons e h ih =>
    obtain ⟨prev,prior,step⟩ := Option.bind_eq_some_iff.mp checked
    exact (ih prior).step step

/-- Only explicit requirements and snapshots introduce facts at new
ports. A sweep adds paths, not new sources of requirements. -/
def Seed : Log → Nat → Lower → Prop
  | [], _, _ => False
  | .fresh :: h, i, b | .sweep _ _ :: h, i, b => Seed h i b
  | .copy src :: h, i, b => Seed h i b ∨ i = ports h ∧ Origin h src b
  | .use j a :: h, i, b => Seed h i b ∨ j = i ∧ a = b

/-- Edge insertion is sufficient but not necessary. It is enough to
preserve reachability, for example after removing a redundant edge. -/
def Extends (g : Graph) (h : Log) :=
  ∀ f order, .sweep f order ∈ h → ∀ i j, Path f i j → Path g i j

theorem grows (g : Graph) (h : Log)
    (monotone : ∀ f order, .sweep f order ∈ h → ∀ i j, j ∈ next f i → j ∈ next g i) :
    Extends g h := by
  intro f order mem i j path
  induction path with
  | start => exact .start
  | step _ e ih => exact ih.step (monotone f order mem _ _ e)

theorem seed_survives (h : Log) (i : Nat) (b : Lower) : Seed h i b → Origin h i b := by
  induction h with
  | nil => exact id
  | cons e h ih =>
    cases e with
    | fresh => exact ih
    | copy | use => exact fun m => Or.imp_left ih m
    | sweep => exact fun m => ⟨i,ih m,.start⟩

theorem traced (ext : Extends g h) (m : Origin h j b) : ∃ i, Seed h i b ∧ Path g i j := by
  induction h generalizing j with
  | nil => contradiction
  | cons e h ih =>
    have tail : Extends g h := fun _ _ mem => ext _ _ (.tail _ mem)
    cases e with
    | fresh => exact ih tail m
    | use | copy =>
      rw [Origin] at m
      rcases m with old|new
      · obtain ⟨i,src,path⟩ := ih tail old
        exact ⟨i,.inl src,path⟩
      · exact ⟨j,.inr new,.start⟩
    | sweep f order =>
      obtain ⟨k,old,p⟩ := m
      obtain ⟨i,src,path⟩ := ih tail old
      exact ⟨i,src,path.trans (ext f order List.mem_cons_self _ _ p)⟩

/-- One final sweep on a grown graph sees precisely the demands from
the entire prefix. The earlier surveys need not have been scheduled in
any particular order. -/
theorem closing_iff (ext : Extends g h) (order : List Nat) (j : Nat) (b : Lower) :
    Origin (.sweep g order :: h) j b ↔ ∃ i, Seed h i b ∧ Path g i j := by
  constructor
  · rintro ⟨k,old,p⟩
    obtain ⟨i,src,path⟩ := traced ext old
    exact ⟨i,src,path.trans p⟩
  · rintro ⟨i,src,p⟩
    exact ⟨i,seed_survives _ _ _ src,p⟩

theorem same_cap {u v : Cap} (hu : Normal u) (hv : Normal v)
    (same : ∀ t, Allows u t ↔ Allows v t) : u = v := by
  cases u <;> cases v
  · rfl
  · exact False.elim ((same none).mp trivial)
  · exact False.elim ((same none).mpr trivial)
  exact congrArg some (Lower.equal (hu _ rfl) (hv _ rfl) fun tag => same (some tag))

theorem Valid.unique {h' : Log} (v : Valid h t) (w : Valid h' a)
    (same : ∀ i b, Origin h i b ↔ Origin h' i b) (i : Nat) :
    get t i = get a i := by
  apply same_cap (v.normal _) (w.normal _)
  intro tag
  rw [v.exact,w.exact]
  simp only [same]

/-- Full stored mask equality for any two runs with the same final
paths and seeds. A copy captures a snapshot, so reordering it across
a write need not preserve the seed premise. -/
theorem confluence {h' : Log} {g' : Graph} {order' : List Nat}
    (first : replay (.sweep g order :: h) = some t)
    (last : replay (.sweep g' order' :: h') = some a)
    (ext : Extends g h) (ext' : Extends g' h')
    (sizes : g.size = g'.size) (paths : ∀ i j, Path g i j ↔ Path g' i j)
    (seeds : ∀ i b, Seed h i b ↔ Seed h' i b) : t = a := by
  have length {f : Graph} {o : List Nat} {h : Log} {t : Array Cap}
      (r : replay (.sweep f o :: h) = some t) : t.size = f.size := by
    have v := valid r
    obtain ⟨old,prior,step⟩ := Option.bind_eq_some_iff.mp r
    rw [applyEvent] at step
    split at step <;> try contradiction
    rename_i good
    exact v.size.trans (((valid prior).size.symm).trans good.1.symm)
  have len : t.size = g.size := length first
  have right : a.size = g'.size := length last
  -- Size agreement cannot follow from paths alone: isolated vertices
  -- have the same reflexive paths even out of range.
  apply Array.ext
  · exact len.trans (sizes.trans right.symm)
  · intro i hi hi'
    have e := (valid first).unique (valid last) (by
      intro j b
      simp only [closing_iff ext,closing_iff ext',paths,seeds]) i
    simpa only [get,Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hi',
      Option.getD_some] using e

/-- A checkpoint compares this invocation to its actual entry and
return snapshots. Neither snapshot is used to compute later events. -/
def checkpoint (h : Log) (before : List Cap) (g : Graph) (order : List Nat) (after : List Cap) :=
  match replay h with
  | none => false
  | some t =>
    decide (t.toList = before) &&
    match applyEvent t (.sweep g order) with
    | none => false
    | some a => decide (a.toList = after)

theorem checkpoint_iff (h : Log) (before : List Cap) (g : Graph)
    (order : List Nat) (after : List Cap) :
    checkpoint h before g order after ↔
      replay h = some before.toArray ∧
      replay (.sweep g order :: h) = some after.toArray := by
  unfold checkpoint
  simp only [replay]
  cases replay h with
  | none => simp
  | some t =>
    cases t
    simp only [Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq,
      Option.bind_some]
    constructor
    · rintro ⟨rfl,rest⟩
      refine ⟨rfl,?_⟩
      split at rest
      · contradiction
      rename_i a eq
      rw [decide_eq_true_eq] at rest
      rw [eq,← rest]
    · rintro ⟨eq,e⟩
      rw [e]
      simp [← Array.toList_inj] at eq ⊢
      exact eq

theorem checkpoint_origin {before after : List Cap} (ok : checkpoint h before g order after)
    (j : Nat) (tag : Option Lower.Tag) :
    Allows (after[j]?.getD none) tag ↔
      ∀ i b, Origin h i b → Path g i j → Allows (some b) tag := by
  have v := valid ((checkpoint_iff ..).mp ok).2
  have facts := v.exact j tag
  simp only [get,List.getElem?_toArray,Origin] at facts
  exact facts.trans ⟨fun f i b m p => f b ⟨i,m,p⟩,fun f b ⟨i,m,p⟩ => f i b m p⟩

/-- Check the actual stores of this pass against the entry reconstructed
from its event history. Earlier sweeps justify that entry semantically;
their own store observations are not part of this checkpoint. -/
def checkpointWithWrites (h : Log) (before : List Cap) (g : Graph) (order : List Nat)
    (after : List Cap) (writes : List Replay.Write) : Bool :=
  checkpoint h before g order after &&
    decide (writes = Replay.expectedWrites g (initial g (get before.toArray)) order)

theorem checkpointWithWrites_iff (h : Log) (before : List Cap) (g : Graph)
    (order : List Nat) (after : List Cap) (writes : List Replay.Write) :
    checkpointWithWrites h before g order after writes ↔
      replay h = some before.toArray ∧
      replay (.sweep g order :: h) = some after.toArray ∧
      writes = Replay.expectedWrites g (initial g (get before.toArray)) order := by
  simp [checkpointWithWrites, checkpoint_iff, and_assoc]

theorem checkpoint_stores {before after : List Cap} {writes : List Replay.Write}
    (ok : checkpointWithWrites h before g order after writes) :
    Replay.applyWrites before.toArray writes = some after.toArray := by
  obtain ⟨entry, exit, observed⟩ := (checkpointWithWrites_iff ..).mp ok
  simp only [replay, entry, Option.bind_some, applyEvent] at exit
  split at exit
  · rename_i size
    have table : (initial g (get before.toArray)).table = before.toArray := by
      apply Array.ext
      · simpa [initial] using size.1
      · intro i hi hi'
        simp [initial, get, List.getElem?_eq_getElem (show i < before.length from hi')]
    rw [observed]
    simpa only [table] using Replay.applyWrites_loop (Replay.follow_iff.mp exit)
  · contradiction

/-- With no snapshots, the seed hypothesis in `confluence` is just
set equality of ordinary use events. Multiplicity and order disappear. -/
theorem no_copy (free : ∀ src, Event.copy src ∉ h) (i : Nat) (b : Lower) :
    Seed h i b ↔ Event.use i b ∈ h := by
  induction h with
  | nil => simp [Seed]
  | cons e h ih =>
    have tail : ∀ src, Event.copy src ∉ h := fun src m => free src (.tail _ m)
    cases e with
    | copy src => exact (free src List.mem_cons_self).elim
    | fresh | sweep => simp [Seed,ih tail]
    | use j a => simp only [Seed,ih tail,List.mem_cons,Event.use.injEq,or_comm,eq_comm]

section

-- A copied domain is not a permanent reverse edge. Both executions have
-- the same direct use and final graph. Only the time of the copy differs.
private def bit : Lower := ⟨2,false,false⟩
private def forced : Graph := #[[],[0]]
example : replay [.sweep forced [1,0],.copy 0,.use 0 bit,.fresh] =
    some #[some bit,some bit] := by decide +kernel
example : replay [.sweep forced [0],.use 0 bit,.copy 0,.fresh] =
    some #[some bit,none] := by decide +kernel

-- Removing the only edge after a pass does not undo a published cap.
example : replay [.sweep #[[],[]] [1,0],.sweep forced [1,0],.use 1 bit,.fresh,.fresh] =
    some #[some bit,some bit] := by decide +kernel

end

end Yulang.UnifiedInference.SccProjection.Upper.History
