import Yulang.WindowScriptMove

/-!
# Signed Script search

A retry receives the heads traversed so far and the cursor of the current
active delimiter. Process those heads without selecting a clause. For the
remaining stack the transcript records one visibility bit and the proposed
choice at *each* head, including after the first matching clause. This
distinguishes recursive activations with identical owners and lets an
observer check more than just the finally chosen PC.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights

open Origins (Account Source Route Body)
open ArrowPackets.Windows.Bytecode.Physical.Routing (Mark pack pack_eq pack_live)
open Directed (Occurrence raw)
open RequestSearch (Choice)
open CallbackDenial (GrantSource)
open Bridge (Site)

variable {n : Nat} (coord : Nat → Fin n)

structure Machine (n : Nat) where
  mask : Mask
  store : Store n

def step (op : Nat) (x : Machine n) (f : ScriptEdge) : Machine n :=
  ⟨RequestCrossing.advance op x.mask f, move coord op x.mask x.store f⟩

def Matches (m : Mark n Nat) (a : Account) (x : Machine n) : Prop :=
  ∃ v, Origins.Agrees a v ∧ MeasuredRequest.Agrees x.mask v ∧
    Represents coord m a.causes x.store

def start (m : Mark n Nat) (src : Source) (links : List GrantSource) (xs : Debits) :
    Machine n := ⟨supplied src links xs, seed coord m xs⟩

def compiled (m : Mark n Nat) (src : Source) (links : List GrantSource) :
    Machine n := ⟨Origins.start src links, canonical coord m src.denied⟩

theorem init (m : Mark n Nat) (src : Source) (links : List GrantSource) (xs : Debits) :
    Matches coord m (enriched src links xs) (start coord m src links xs) := by
  obtain ⟨src',vm⟩ := opening src links xs
  exact ⟨_,src',vm,seeded coord m xs⟩

theorem init_compiled (m : Mark n Nat) (src : Source) (links : List GrantSource) :
    Matches coord m (Origins.origin src links) (compiled coord m src links) :=
  ⟨_,Origins.initial src links,Origins.start_exact src links,ordinary coord src links m⟩

variable {m : Mark n Nat} {a : Account} {x : Machine n}

theorem next (ok : Matches coord m a x) (op : Nat) (f : ScriptEdge) :
    Matches coord m (Origins.move op a f) (step coord op x f) := by
  obtain ⟨_,src,vm,rep⟩ := ok
  exact ⟨_,src.move op f,vm.step op f,represented coord src vm rep op f⟩

theorem history (ok : Matches coord m a x) (op : Nat) (prior : List ScriptEdge) :
    Matches coord m (prior.foldl (Origins.move op) a) (prior.foldl (step coord op) x) := by
  induction prior generalizing a x with
  | nil => exact ok
  | cons f _ ih => exact ih (next coord ok op f)

abbrev Sample := Bool × Option Choice

def choose (op cursor : Nat) (visible : Bool) (f : ScriptEdge) : Option Choice :=
  match f.mode with
  | .active cs => if visible then ClauseCursor.scan op f.owner cursor (cs.drop cursor)
                  else none
  | _ => none

def transcript (op : Nat) : Nat → Machine n → List ScriptEdge → List Sample
  | _, _, [] => []
  | cursor, x, f :: fs =>
    let y := step coord op x f
    let visible := y.store.openAt f.owner
    (visible, choose op cursor visible f) :: transcript op 0 y fs

/-- A dense specification. A real clause is selected by its absolute
index in the original table. Weights are counted at the post-crossing
owner rather than by reinterpreting the measured Boolean mask. -/
noncomputable def paid (o : Occurrence n Nat) (a : Account) (owner : Nat) : Bool :=
  decide (∀ i, o.weights i + (((a.causes owner).map coord).count i : Int) = 0)

def candidate (op cursor : Nat) (visible : Bool) (f : ScriptEdge) : Option Choice :=
  match f.mode with
  | .active cs =>
    if visible then
      ((cs.zipIdx.drop cursor).find? (fun p => p.1.1 == op)).map
        fun p => (f.owner,p.2,p.1.2)
    else none
  | _ => none

noncomputable def specification (o : Occurrence n Nat) (op : Nat) :
    Nat → Account → List ScriptEdge → List Sample
  | _, _, [] => []
  | cursor, a, f :: fs =>
    let b := Origins.move op a f
    let visible := paid coord o b f.owner
    (visible,candidate op cursor visible f) :: specification o op 0 b fs

theorem choose_eq (op cursor : Nat) (b : Bool) (f : ScriptEdge) :
    choose op cursor b f = candidate op cursor b f := by
  cases h : f.mode <;> simp [choose,candidate,h,ClauseCursor.scan_eq,ClauseCursor.number_suffix]

theorem paid_eq (ok : Matches coord m a x) (h : m.live) (owner : Nat) :
    x.store.openAt owner = paid coord m.read a owner := by
  obtain ⟨_,_,_,rep⟩ := ok
  apply Bool.eq_iff_iff.mpr
  rw [visible coord h rep,paid,decide_eq_true_iff]

theorem exact_trace (ok : Matches coord m a x) (h : m.live) (op cursor : Nat)
    (fs : List ScriptEdge) :
    transcript coord op cursor x fs = specification coord m.read op cursor a fs := by
  induction fs generalizing cursor x a with
  | nil => rfl
  | cons f fs ih =>
    have rel := next coord ok op f
    rw [transcript,specification,paid_eq coord rel h,choose_eq,ih rel]

/-- Every occurrence, regardless of sign and every pre-composition
history, can drive a search without materializing a route for each
candidate. In particular, repeated scopes in `xs` are significant. -/
theorem arbitrary (o : Occurrence n Nat) (src : Source) (links : List GrantSource)
    (xs : Debits) (prior : List ScriptEdge) (cursor : Nat) (fs : List ScriptEdge) :
    transcript coord o.key cursor
      (prior.foldl (step coord o.key) (start coord (pack o) src links xs)) fs =
    specification coord o o.key cursor
      (prior.foldl (Origins.move o.key) (enriched src links xs)) fs := by
  rw [exact_trace coord (history coord (init coord _ _ _ _) _ _) (pack_live o),pack_eq]

def project (op : Nat) : Nat → List ScriptEdge → List Sample → List Site
  | cursor, f :: fs, (b,_) :: samples =>
    let rest := project op 0 fs samples
    match f.mode with
    | .active cs =>
      (if (cs.zipIdx.drop cursor).any (fun p => p.1.1 == op) then .present b else .absent)
        :: rest
    | _ => rest
  | _, _, _ => []

theorem routes (ok : Matches coord m a x) (op cursor : Nat) (fs : List ScriptEdge) :
    project op cursor fs (transcript coord op cursor x fs) =
      (Origins.routes op cursor a fs).map (Script.site coord m) := by
  induction fs generalizing cursor x a with
  | nil => rfl
  | cons f fs ih =>
    specialize ih (next coord ok op f) 0
    obtain ⟨owner,mode⟩ := f
    cases mode with
    | idle | shallow => exact ih
    | active cs =>
      obtain ⟨_,_,_,rep⟩ := ok
      simp only [transcript,project,Origins.routes,List.map_cons,ih,Script.site]
      simp only [step,move,Store.openAt,rep.1,rep.2]

theorem comparison (ok : Matches coord m a x) (h : m.live) (op cursor : Nat)
    (fs : List ScriptEdge) (body : Route → Body n Atom s) :
    project op cursor fs (transcript coord op cursor x fs) =
      Bridge.signed m.read (Origins.assemble coord body m.read.key
        (Origins.routes op cursor a fs)) := by
  rw [routes coord ok,← Script.reusable coord h,Script.comparison coord body h]

/-- Stop at the first eligible clause. The trace of masks remains
unchanged up to that clause. No route for the unvisited suffix is
constructed by this runner. -/
def search (op : Nat) : Nat → Machine n → List ScriptEdge → RequestSearch.Answer
  | _, _, [] => ([],none)
  | cursor, x, f :: fs =>
    let y := step coord op x f
    let rest := match choose op cursor (y.store.openAt f.owner) f with
      | some c => ([],some c)
      | none => search op 0 y fs
    ((f.owner,y.mask) :: rest.1,rest.2)

theorem first (op cursor : Nat) (x : Machine n) (fs : List ScriptEdge) :
    (search coord op cursor x fs).2 = (transcript coord op cursor x fs).findSome? Prod.snd := by
  induction fs generalizing cursor x with
  | nil => rfl
  | cons f fs ih =>
    rw [search,transcript,List.findSome?_cons]
    cases choose op cursor ((step coord op x f).store.openAt f.owner) f with
    | none => exact ih 0 _
    | some c => rfl

theorem same_test {key : Nat} (ok : Matches coord (pack (raw key)) a x)
    (op cursor : Nat) (f : ScriptEdge) :
    choose op cursor (x.store.openAt f.owner) f = RequestSearch.hit op cursor x.mask f := by
  obtain ⟨_,src,vm,rep⟩ := ok
  have empty : x.store.openAt f.owner = !x.mask.hidden.contains f.owner := by
    apply Bool.eq_iff_iff.mpr
    rw [fresh coord rep]
    simp [vm.hidden,← src.causes]
  rw [empty,← ClauseCursor.probe_eq]
  cases h : f.mode <;> simp only [choose,ClauseCursor.probe,h] <;>
    cases x.mask.hidden.contains f.owner <;> rfl

/-- The ordinary zero-input path needs no auxiliary store. This holds
even for an enriched send with duplicate owners or repeated coordinates. -/
theorem zero {key : Nat} (ok : Matches coord (pack (raw key)) a x)
    (op cursor : Nat) (fs : List ScriptEdge) :
    search coord op cursor x fs = RequestSearch.search op cursor x.mask fs := by
  induction fs generalizing cursor x a with
  | nil => rfl
  | cons f fs ih =>
    have rel := next coord ok op f
    rw [search,RequestSearch.search,same_test coord rel,ih rel]
    rfl

end Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights
