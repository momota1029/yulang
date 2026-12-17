import Yulang.WindowScriptDebts

/-!
# Simultaneous owner updates with shared, compressed debt rows

Only the destination map changes during an instruction. In particular
`owner` may itself be the first destination. Capturing its prior row once
is necessary for every subsequent assignment.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights.Debt

open ArrowPackets.Windows.Bytecode.Physical.Routing (Mark)
open Directed (allowNone)
open Origins (Source Account)
open CallbackDenial (GrantSource)

variable {n : Nat} (coord : Nat → Fin n)

structure Cache (n : Nat) where
  start : Row n
  rows : Std.TreeMap Nat (Row n)

def Cache.atOwner (c : Cache n) (i : Nat) : Row n := c.rows[i]?.getD c.start

def Cache.write (c : Cache n) (i : Nat) (r : Row n) : Cache n :=
  { c with rows := c.rows.insert i r }

def Cache.assign (c : Cache n) (targets : List Nat) (rhs : Nat → Row n) : Cache n :=
  targets.foldl (fun t i => t.write i (rhs i)) c

def Cache.source (c : Cache n) (owner : Nat) : Effect → Row n
  | .reset => c.start
  | .copy => c.atOwner owner

def Cache.transfer (c : Cache n) (owner : Nat) (cmd : Change) : Cache n :=
  cmd.plan.foldl (fun t e =>
    t.assign (cmd.targets e.2) (fun _ => c.source owner e.1)) c

def impose (c : Cache n) (owner : Nat) (targets : List Nat) :=
  c.assign targets (fun i => (c.atOwner i).pay (coord owner))

def move (op : Nat) (state : Mask) (c : Cache n) (f : ScriptEdge) : Cache n :=
  match f.mode with
  | .shallow extra action =>
    impose coord (c.transfer f.owner (change state f.owner action))
      f.owner (RequestCrossing.conceal op extra)
  | _ => c

def compiled (m : Mark n Nat) (hidden : List Nat) : Cache n :=
  let initial := compress m
  Cache.assign ⟨initial,∅⟩ hidden (fun i => initial.pay (coord i))

def seed (m : Mark n Nat) (xs : Debits) : Cache n :=
  xs.foldr (fun p t => t.write p.1 ((t.atOwner p.1).pay (coord p.2))) ⟨compress m,∅⟩

structure Fits (s : Store n) (c : Cache n) : Prop where
  base : c.start = compress s.start
  row : ∀ i, c.atOwner i = compress (s.atOwner i)

variable {m : Mark n Nat} {s : Store n} {c : Cache n}

theorem blank (m : Mark n Nat) : Fits ⟨m,∅⟩ ⟨compress m,∅⟩ := by
  refine ⟨rfl,fun i => ?_⟩
  simp [Cache.atOwner,Store.atOwner]

theorem write_at (c : Cache n) (o i : Nat) (r : Row n) :
    (c.write o r).atOwner i = if i = o then r else c.atOwner i := by
  by_cases h : i = o
  · subst i; simp [Cache.write,Cache.atOwner]
  · simp [Cache.write,Cache.atOwner,Std.TreeMap.getElem?_insert,h,Ne.symm h]

theorem Fits.write (h : Fits s c) (owner : Nat) {r : Row n} {p : Mark n Nat}
    (ok : r = compress p) : Fits (s.write owner p) (c.write owner r) := by
  refine ⟨h.base,fun i => ?_⟩
  rw [write_at,Weights.write]
  split
  · exact ok
  · exact h.row i

theorem Fits.assign (h : Fits s c) (targets : List Nat)
    {rhs : Nat → Row n} {f : Nat → Mark n Nat} (ok : ∀ i, rhs i = compress (f i)) :
    Fits (s.assign targets f) (c.assign targets rhs) := by
  induction targets generalizing s c with
  | nil => exact h
  | cons i _ ih => exact ih (h.write i (ok i))

theorem Fits.source (h : Fits s c) (owner : Nat) (action : Effect) :
    c.source owner action = compress (s.source owner action) := by
  cases action with
  | reset => exact h.base
  | copy => exact h.row owner

theorem Fits.transfer (h : Fits s c) (owner : Nat) (cmd : Change) :
    Fits (Weights.transfer s owner cmd) (c.transfer owner cmd) := by
  suffices all : ∀ (edits : Plan) (s' : Store n) (c' : Cache n), Fits s' c' →
      Fits (edits.foldl (fun t (e : Effect × Targets) =>
        t.assign (cmd.targets e.2) (fun _ => s.source owner e.1)) s')
        (edits.foldl (fun t (e : Effect × Targets) =>
          t.assign (cmd.targets e.2) (fun _ => c.source owner e.1)) c') from
    all cmd.plan s c h
  intro edits
  induction edits with
  | nil => exact fun _ _ eq => eq
  | cons e _ ih =>
    intro s' c' eq
    exact ih _ _ (eq.assign _ fun _ => h.source owner e.1)

theorem Fits.impose (h : Fits s c) (live : ∀ i, (s.atOwner i).live)
    (owner : Nat) (targets : List Nat) :
    Fits (Weights.impose coord s owner targets) (impose coord c owner targets) := by
  apply h.assign
  intro i
  rw [h.row,pay_eq (live i)]

theorem Fits.move (h : Fits s c) {a : Account} {old : Mask} (live : m.live)
    (relation : Matches coord m a ⟨old,s⟩) (op : Nat) (f : ScriptEdge) :
    Fits (Weights.move coord op old s f) (move coord op old c f) := by
  obtain ⟨_,src,vm,rep⟩ := relation
  obtain ⟨owner,mode⟩ := f
  cases mode with
  | active _ | idle => exact h
  | shallow extra action =>
    apply Fits.impose coord (h.transfer _ _)
    intro i
    rw [inherit_at coord src vm rep]
    exact Script.arrive coord live _

theorem canonical (live : m.live) (hidden : List Nat) :
    Fits (Weights.canonical coord m hidden) (compiled coord m hidden) :=
  (blank m).assign hidden fun _ => pay_eq live _

theorem supplied (live : m.live) (xs : Debits) :
    Fits (Weights.seed coord m xs) (seed coord m xs) := by
  induction xs with
  | nil => exact blank m
  | cons p xs ih =>
    apply ih.write
    change ((seed coord m xs).atOwner p.1).pay (coord p.2) =
      compress (((Weights.seed coord m xs).atOwner p.1).move .protect (coord p.2) allowNone)
    rw [ih.row,Weights.seed_at,pay_eq (Script.arrive coord live _)]

theorem Fits.visible (ok : Fits s c) {a : Account} {old : Mask} (live : m.live)
    (relation : Matches coord m a ⟨old,s⟩) (i : Nat) :
    (c.atOwner i).visible = s.openAt i := by
  obtain ⟨_,_,_,rep⟩ := relation
  have row : s.atOwner i = _ := rep.2 i
  have key : s.start = _ := rep.1
  rw [ok.row,Store.openAt,key,row,visible_eq (Script.arrive coord live _)]
  have eq := congrArg Directed.Occurrence.key (Script.inwards coord m (a.causes i))
  exact congrArg (Script.advance coord m (a.causes i)).catches
    (eq.trans (SignedHandler.cross_key ..))

structure Probe (n : Nat) where
  mask : Mask
  cache : Cache n

def step (op : Nat) (p : Probe n) (f : ScriptEdge) : Probe n :=
  ⟨RequestCrossing.advance op p.mask f, move coord op p.mask p.cache f⟩

def trace (op : Nat) : Nat → Probe n → List ScriptEdge → List Sample
  | _, _, [] => []
  | cursor, p, f :: fs =>
    let y := step coord op p f
    let enabled := (y.cache.atOwner f.owner).visible
    (enabled, choose op cursor enabled f) :: trace op 0 y fs

structure Models (m : Mark n Nat) (a : Account) (x : Machine n) (p : Probe n) : Prop where
  exact : Matches coord m a x
  mask : p.mask = x.mask
  fits : Fits x.store p.cache

variable {a : Account} {x : Machine n} {p : Probe n}

theorem next (ok : Models coord m a x p) (live : m.live) (op : Nat) (f : ScriptEdge) :
    Models coord m (Origins.move op a f) (Weights.step coord op x f) (step coord op p f) := by
  refine ⟨Weights.next coord ok.exact _ _,?_,?_⟩
  · simp only [step,Weights.step,ok.mask]
  · simp only [step,Weights.step,ok.mask]
    exact Fits.move coord ok.fits live ok.exact op f

theorem history (ok : Models coord m a x p) (live : m.live)
    (op : Nat) (prior : List ScriptEdge) :
    Models coord m (prior.foldl (Origins.move op) a) (prior.foldl (Weights.step coord op) x)
      (prior.foldl (step coord op) p) := by
  induction prior generalizing a x p with
  | nil => exact ok
  | cons f _ ih => exact ih (next coord ok live op f)

theorem exact_trace (ok : Models coord m a x p) (live : m.live) (op cursor : Nat)
    (fs : List ScriptEdge) :
    trace coord op cursor p fs = transcript coord op cursor x fs := by
  induction fs generalizing a x p cursor with
  | nil => rfl
  | cons f fs ih =>
    have rel := next coord ok live op f
    rw [trace,transcript,Fits.visible coord rel.fits live rel.exact,ih rel]

def machine (m : Mark n Nat) (src : Source) (links : List GrantSource)
    (debits : Option Debits) : Probe n :=
  match debits with
  | some xs => ⟨Weights.supplied src links xs,seed coord m xs⟩
  | none => ⟨Origins.start src links,compiled coord m src.denied⟩

def source (src : Source) (links : List GrantSource) : Option Debits → Account
  | some xs => enriched src links xs
  | none => Origins.origin src links

def sparse (m : Mark n Nat) (src : Source) (links : List GrantSource) :
    Option Debits → Machine n
  | some xs => Weights.start coord m src links xs
  | none => Weights.compiled coord m src links

theorem initial (live : m.live) (src : Source) (links : List GrantSource)
    (debits : Option Debits) :
    Models coord m (source src links debits) (sparse coord m src links debits)
      (machine coord m src links debits) := by
  cases debits with
  | none => exact ⟨init_compiled coord _ _ _,rfl,canonical coord live _⟩
  | some xs => exact ⟨init coord _ _ _ _,rfl,supplied coord live _⟩

end Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights.Debt
