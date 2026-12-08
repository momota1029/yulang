import Yulang.I145ArmCertificateC696
import Yulang.I144ArmPolicyCoverageC694
import Yulang.I145FragmentControlsC696

namespace Yulang.I145.C696.Structural
open Yulang.I144
open Yulang.I144.C693.GenericFamily
open C690.Fragment (Program F)
open Yulang.I142.C677 (Input)
open Yulang.I141.C675 (Resolved)
open CommonEffectRequestGeneration (Declaration Declarations)
open C693.GroundSchema (declaration schema Root env)
open Operation (certifiedArm nativeArm)
open C694.Policy (compileWith supportedWith coversWith)

def asAuthor (r : Decl 0) : Option {d : Declaration Empty // declaration d = r} :=
  match r with
  | ⟨locals,key,extra,.authored a,.authored b⟩ => some ⟨⟨locals,key,extra,a,b⟩,rfl⟩
  | _ => none

def armPolicy {table : List (Decl 0)} (r : Decl 0) (c : Resolved s) :
    Option (ArmCertificate table r c) := do
  let d ← asAuthor r
  if good : certifiedArm d.val c = true then
    some (d.property ▸ nativeArm d.val c good)
  else none

theorem authored_available {table : List (Decl 0)} (d : Declaration Empty) (c : Resolved s)
    (good : certifiedArm d c = true) :
    (armPolicy (table := table) (declaration d) c).isSome = true := by
  cases d with
  | mk m k extra a b => simp [armPolicy,asAuthor,declaration,good,Option.isSome]

def scan (ds : Declarations Empty) : Resolved s → Bool
  | .var _ | .lit _ | .emptyRecord => true
  | .lam a | .fst a | .snd a | .field _ a | .variant _ a | .request _ a | .boundary _ a =>
    scan ds a
  | .app a b | .pair a b | .record _ a b | .letE a b => scan ds a && scan ds b
  | .branch a b c => scan ds a && scan ds b && scan ds c
  | .handler _ op a b c =>
    ((ds[op]?).any (fun d => certifiedArm d c)) && scan ds a && scan ds b && scan ds c

def boundary (i : Program s n) : Bool :=
  match i with
  | .ground x => C690.Fragment.ground x && scan x.declarations x.body
  | .family z => C690.Fragment.family z

def CandidateF (i : Program s n) : Prop := boundary i = true

instance (i : Program s n) : Decidable (CandidateF i) :=
  inferInstanceAs (Decidable (boundary i = true))

theorem static_support (ds : Declarations Empty) (c : Resolved s) (okay : scan ds c = true) :
    supportedWith (schema ds) armPolicy c = true := by
  induction c with
  | var _ | lit _ | emptyRecord => rfl
  | app a b ah bh | pair a b ah bh | record _ a b ah bh | letE a b ah bh =>
    obtain ⟨aYes,bYes⟩ := Bool.and_eq_true_iff.mp okay
    simp [supportedWith,ah aYes,bh bYes]
  | lam a h | fst a h | snd a h | field _ a h | variant _ a h | request _ a h | boundary _ a h =>
    exact h okay
  | branch a b c ah bh ch =>
    obtain ⟨ab,cYes⟩ := Bool.and_eq_true_iff.mp okay
    obtain ⟨aYes,bYes⟩ := Bool.and_eq_true_iff.mp ab
    simp [supportedWith,ah aYes,bh bYes,ch cYes]
  | handler perm op a b c ah bh ch =>
    have facts := Bool.and_eq_true_iff.mp okay
    obtain ⟨sa,cYes⟩ := facts
    obtain ⟨sb,bYes⟩ := Bool.and_eq_true_iff.mp sa
    obtain ⟨seen,aYes⟩ := Bool.and_eq_true_iff.mp sb
    cases hit : ds[op]? with
    | none => simp [hit] at seen
    | some d =>
      have good : certifiedArm d c = true := by simpa only [hit,Option.any_some] using seen
      have hit' : (schema ds)[op]? = some (declaration d) := by simp [schema,List.getElem?_map,hit]
      simp [supportedWith,hit',authored_available d c good,ah aYes,bh bYes,ch cYes]

def compileGround (i : Input s) : Option (Root i) :=
  compileWith armPolicy (env s (schema i.declarations) i.context) i.body

theorem ground_compiles (i : Input s) (h : CandidateF (Program.ground (n := n) i)) :
    ∃ p, compileGround i = some p := by
  obtain ⟨old,own⟩ := Bool.and_eq_true_iff.mp h
  have fr := (Bool.and_eq_true_iff.mp old).2
  have scope : C690.Fragment.expr (schema i.declarations).length
      (i.context.map (fun _ => .ordinary)) false i.body = true := by
    rw [C693.GroundSchema.schema_length]
    exact fr
  exact coversWith armPolicy i.body (env s (schema i.declarations) i.context)
    (i.context.map (fun _ => .ordinary)) false (by simp [env]) scope
    (static_support i.declarations i.body own)

theorem compiled_ground_internal_exact (i : Input s) (h : CandidateF (Program.ground (n := n) i)) :
    ∃ p, compileGround i = some p ∧
      ∀ v out, C690.Interface.Typed (Program.ground (n := n) i) v out ↔
        (C693.GroundSchema.scheme i p).Up v out := by
  obtain ⟨p,found⟩ := ground_compiles i h
  exact ⟨p,found,C693.GroundSchema.plan_exact i p⟩

end Yulang.I145.C696.Structural
