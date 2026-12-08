import Yulang.I144ShadowPolicyCoverageC695

namespace Yulang.I144.C695.Shadow
open C693.GenericFamily (Decl)
open C693.GroundSchema (Root schema env)
open C690.Fragment (Program F test expr)
open C690.Interface (Residual Valuation Typed)
open Yulang.I142.C677 (Input)
open Yulang.I141.C675 (Resolved)
open Core.PresenceGeneration (Comp)

def policy {table : List (Decl n)} (r : Decl n) (c : Resolved s) :
    Option (C694.FiniteCover.Cover table r c ⊕ Readout r c) :=
  ((C694.ArrowPilot.decideCover r c).map Sum.inl).orElse fun _ => (read r c).map Sum.inr

def supported (i : Input s) : Bool :=
  ShadowPolicy.supportedWith (schema i.declarations) policy i.body

def prepare (i : Input s) : Option (Root i) :=
  if test (Program.ground (n := 0) i) && supported i then
    ShadowPolicy.compileWith policy (env s (schema i.declarations) i.context) i.body
  else none

theorem prepare_covered (i : Input s) (inside : F (Program.ground (n := n) i))
    (ok : supported i = true) : ∃ p, prepare i = some p := by
  have shape : expr i.declarations.length (i.context.map (fun _ => .ordinary)) false i.body = true :=
    (Bool.and_eq_true_iff.mp inside).2
  obtain ⟨p,found⟩ := ShadowPolicy.coversWith policy i.body (env s (schema i.declarations) i.context)
    (i.context.map (fun _ => .ordinary)) false (by simp [env])
    (by rw [C693.GroundSchema.schema_length]; exact shape) ok
  change test (Program.ground (n := n) i) = true at inside
  rw [C694.ArrowPilot.ground_test_scope_insensitive] at inside
  exact ⟨p,by simp [prepare,inside,ok,found]⟩

structure Refined (i : Input s) (n : Nat) where
  before : Residual (Program.ground (n := n) i)
  packet : Root i
  models : ∀ v out, before.Holds v out ↔
    ∃ p, packet.check Fin.elim0 () p ∧ Comp.le Common.model (packet.read Fin.elim0 () p) out

def bundle (i : Input s) (r : Residual (Program.ground (n := n) i)) (p : Root i) : Refined i n :=
  ⟨r,p,fun v out =>
    (C690.Rejection.deferred_models r v out).trans (C693.GroundSchema.semantic_projection i p out)⟩

inductive PendingView (i : Input s) (n : Nat) where
  | unchanged (old : View (Program.ground (n := n) i))
  | clarified (pending : Refined i n)

def PendingView.view : PendingView i n → View (Program.ground (n := n) i)
  | .unchanged v => v
  | .clarified p => .kept (.deferred p.before)

def annotate (i : Input s) (old : View (Program.ground (n := n) i)) : PendingView i n :=
  match old with
  | .kept (.deferred r) =>
    match prepare i with
    | none => .unchanged old
    | some p => .clarified (bundle i r p)
  | _ => .unchanged old

theorem annotation_same_view (i : Input s) (old : View (Program.ground (n := n) i)) :
    (annotate i old).view = old := by
  cases old with
  | certificate _ | resumed _ => rfl
  | kept old =>
    cases old with
    | returned _ | rejected _ => rfl
    | deferred r => cases prep : prepare i <;> simp [annotate,PendingView.view,prep,bundle]

def explain (i : Input s) : PendingView i n :=
  annotate i (run (.ground i))

theorem explain_same_view (i : Input s) :
    (explain (n := n) i).view = run (.ground i) :=
  annotation_same_view i _

theorem pending_receipt_kept (i : Input s) (r : Refined i n)
    (found : explain i = .clarified r) :
    run (Program.ground (n := n) i) = .kept (.deferred r.before) := by
  rw [← explain_same_view i,found]
  rfl

theorem clarify_supported (i : Input s) (r : Residual (Program.ground (n := n) i))
    (actual : run (Program.ground (n := n) i) = .kept (.deferred r))
    (inside : F (Program.ground (n := n) i)) (ok : supported i = true) :
    ∃ x, explain i = .clarified x ∧ x.before = r := by
  obtain ⟨packet,prep⟩ := prepare_covered i inside ok
  exact ⟨bundle i r packet,by simp [explain,actual,annotate,prep],rfl⟩

end Yulang.I144.C695.Shadow
