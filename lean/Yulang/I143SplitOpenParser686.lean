import Yulang.I143SplitOpenPush686

/-! The independent split-layout continuation consumes only a certified
residual from the prior entry. A default at a required label promotes
the optional cell, rather than incorrectly ignoring the default node. -/
namespace Yulang.I143.C686.SplitOpenParser
open C684 C685
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (localEnv)
open C684.OpenPush (overwrite push_sub)
open SplitOpenPiece (Layout Source)
open UniversalPiece (Piece)

variable {n : Nat} {α : Type}

def push (s : Layout n α) (k : Nat) (p : Piece n α) : Layout n α where
  m := k :: s.m
  c := k :: s.c
  nested := push_sub _ _ _ s.nested
  required := overwrite k p s.required
  optional := overwrite k p s.optional
  ordered j hit e ls := by
    by_cases same : j = k
    · subst j
      simpa [overwrite] using Common.subtype_refl ((p.den e).value ls)
    · simpa [overwrite,same] using s.ordered j ((List.mem_cons.mp hit).resolve_left same) e ls

theorem pushed (s : Layout n α) (k : Nat) (p : Piece n α) (e : α → CommonEffectRequestGeneration.Computation)
    (ls : Fin n → Common.Ty) :
    Common.Equivalent (Common.record k ((p.den e).value ls) ((s.env e).value ls))
      (((push s k p).env e).value ls) := by
  let pv := fun j => ((s.required j).den e).value ls
  let qv := fun j => ((s.optional j).den e).value ls
  let cell := (p.den e).value ls
  have eq (f : Nat → Piece n α) :
      (fun j => (((overwrite k p f) j).den e).value ls) =
        overwrite k cell (fun j => ((f j).den e).value ls) := by
    funext j
    by_cases h : j = k <;> simp [overwrite,h,cell]
  change Common.Equivalent (Common.record k cell (SplitOpenMeet.concrete pv qv s.m s.c))
    (SplitOpenMeet.concrete (fun j => (((overwrite k p s.required) j).den e).value ls)
      (fun j => (((overwrite k p s.optional) j).den e).value ls) (k::s.m) (k::s.c))
  rw [eq,eq]
  exact SplitOpenPush.concrete_exact k pv qv cell s.m s.c s.nested (fun j hit => s.ordered j hit e ls)

def install (s : Source n α) (k : Nat) (p : Piece n α) : Source n α where
  code := .record k p.term s.code
  normal := push s.normal k p
  view e ls := by
    rw [TyTerm.eval,p.interp]
    exact Common.equivalent_trans
      ⟨Common.common_record_mono k (Common.subtype_refl ((p.den e).value ls)) (s.view e ls).1,
        Common.common_record_mono k (Common.subtype_refl ((p.den e).value ls)) (s.view e ls).2⟩
      (pushed s.normal k p e ls)

def promote (s : Source n α) (k : Nat) (f : TyTerm (α ⊕ Fin n)) (mandatory : k ∈ s.normal.m) : Source n α where
  code := .recordDefault k s.code f
  normal := push s.normal k (s.normal.optional k)
  view e ls := by
    let v := f.eval Common.model (localEnv e ls)
    have firstCompare := Common.common_default_congr k (s.view e ls) ⟨Common.subtype_refl v,Common.subtype_refl v⟩
    have selected := SplitDefault.exact_concrete s.normal.m s.normal.c k
      (fun j => ((s.normal.required j).den e).value ls) (fun j => ((s.normal.optional j).den e).value ls)
      v s.normal.nested mandatory (s.normal.ordered k mandatory e ls)
    exact Common.equivalent_trans firstCompare (Common.equivalent_trans selected
      (pushed s.normal k (s.normal.optional k) e ls))

def scan : (t : TyTerm (α ⊕ Fin n)) → Option {s : Source n α // s.code = t}
  | .inter a b => do
    let L ← (JoinParser.scan a).record?
    let R ← (JoinParser.scan b).record?
    let z ← SplitOpenPiece.merge L.val R.val
    some ⟨z.val,by rw [z.property,L.property,R.property]⟩
  | .record k p s => do
    let s' ← scan s
    let p' ← (JoinParser.scan p).payload?
    some ⟨install s'.val k p'.val,by
      change TyTerm.record k p'.val.term s'.val.code = _
      rw [p'.property,s'.property]⟩
  | .recordDefault k s f => do
    let s' ← scan s
    if kHit : k ∈ s'.val.normal.m then
      some ⟨promote s'.val k f kHit,by
        change TyTerm.recordDefault k s'.val.code f = _
        rw [s'.property]⟩
    else none
  | _ => none
termination_by structural t => t

def asWeak (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} :=
  (scan t).map fun s => ⟨s.val.asPiece,s.property⟩

def lower : ProbeContext.LowerDecoder n α := ProbeContext.lower SelfPiece.select fun t =>
  ((asWeak t).map fun p => ⟨DirectionalPiece.lowerBound p.val,p.property⟩).orElse
    fun _ => JoinParser.lower t

def upper : ProbeContext.UpperDecoder n α := ProbeContext.upper lower fun t =>
  ((asWeak t).map fun p => ⟨UpperContext.ofUniversal p.val,p.property⟩).orElse
    fun _ => JoinParser.upper t

def entry : C683.Pipeline.Entry := UpperResume.extendEntry JoinParser.entry upper

abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @UpperResume.check s JoinParser.entry upper
abbrev readback {s : Nat} := @UpperResume.readback s JoinParser.entry upper

theorem settled {s : Nat} (i : Yulang.I142.C677.Input s)
    (prior : ∀ f : C681.EnvelopeResume.F s, JoinParser.run i ≠ .deferred f) :
    run i = JoinParser.run i :=
  UpperResume.passthrough JoinParser.entry upper i prior

theorem pending_exact {s : Nat} (i : Yulang.I142.C677.Input s)
    (f : C681.EnvelopeResume.F s) (h : run i = .deferred f)
    (out : CommonEffectRequestGeneration.Computation) :
    f.Holds (Core.PresenceGeneration.extend Empty.elim out) ↔ Yulang.I142.C677.Declarative i out :=
  entry.pending i f h out

end Yulang.I143.C686.SplitOpenParser
