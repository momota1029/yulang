import Yulang.I143EchoControls687

/-! A certified negative AST check for the nonfunction literal mutation.
It is deliberately incomplete, and it only changes an actual deferred
outcome when the independent typing proof rules out all results. -/
namespace Yulang.I143.C687.LiteralCallReject
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Outcome)
open CommonEffectRecursiveSource (Expr Typing Binding SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open C681.EnvelopeResume (F)
open Core.PresenceGeneration (extend)

def isLiteral : Expr s → Bool
  | .lit _ => true
  | _ => false

def impossible : Expr s → Bool
  | .lam a | .fst a | .snd a | .field _ a | .variant _ a | .request _ a | .boundary _ a =>
    impossible a
  | .app f a => isLiteral f || impossible f || impossible a
  | .letE a b | .pair a b | .record _ a b | .recordDefault _ a b =>
    impossible a || impossible b
  | .branch c a b | .handler _ _ c a b => impossible c || impossible a || impossible b
  | _ => false

theorem rejects_lit {S : List SemanticSignature} {Γ : List (Binding s)} {f x : Expr s} {a : Computation}
    (lit : isLiteral f = true) : ¬ Typing S Γ (.app f x) a := by
  cases f <;> try contradiction
  exact EchoControls.lit_not_app _

theorem sound {S : List SemanticSignature} (t : Expr s) (bad : impossible t = true)
    (Γ : List (Binding s)) (out : Computation) : ¬ Typing S Γ t out := by
  induction t generalizing Γ out with
  | lam body ih =>
    intro typed
    cases typed with
    | lam inside _ => exact ih bad _ _ inside
  | app f a ihF ihA =>
    intro typed
    have decisions := Bool.or_eq_true_iff.mp bad
    rcases decisions with asks | arg
    · rcases Bool.or_eq_true_iff.mp asks with literal | argument
      · exact rejects_lit literal typed
      · cases typed with
        | app hF hA _ => exact ihF argument _ _ hF
    · cases typed with
      | app hF hA _ => exact ihA arg _ _ hA
  | letE a b ia ib =>
    intro typed
    rcases Bool.or_eq_true_iff.mp bad with l | r
    · cases typed with
      | letValue _ v _ | letComputed v _ _ => exact ia l _ _ v
    · cases typed with
      | letValue _ _ v | letComputed _ v _ => exact ib r _ _ v
  | pair a b ia ib =>
    intro typed
    cases typed with
    | pair lt rt _ => exact (Bool.or_eq_true_iff.mp bad).elim (fun h => ia h _ _ lt) (fun h => ib h _ _ rt)
  | record l a b ia ib =>
    intro typed
    cases typed with
    | record lt rt _ _ => exact (Bool.or_eq_true_iff.mp bad).elim (fun h => ia h _ _ lt) (fun h => ib h _ _ rt)
  | recordDefault l a b ia ib =>
    intro typed
    cases typed with
    | recordDefault lt rt _ _ => exact (Bool.or_eq_true_iff.mp bad).elim (fun h => ia h _ _ lt) (fun h => ib h _ _ rt)
  | branch c a b ic ia ib =>
    intro typed
    cases typed with
    | branch test left right _ =>
      rcases Bool.or_eq_true_iff.mp bad with first | last
      · exact (Bool.or_eq_true_iff.mp first).elim (fun h => ic h _ _ test) (fun h => ia h _ _ left)
      · exact ib last _ _ right
  | fst a ih =>
    intro typed
    cases typed with
    | fst h _ => exact ih bad _ _ h
  | snd a ih =>
    intro typed
    cases typed with
    | snd h _ => exact ih bad _ _ h
  | field k a ih =>
    intro typed
    cases typed with
    | field h _ => exact ih bad _ _ h
  | variant k a ih =>
    intro typed
    cases typed with
    | variant h _ => exact ih bad _ _ h
  | request k a ih =>
    intro typed
    cases typed with
    | request _ h _ _ => exact ih bad _ _ h
  | boundary b a ih =>
    intro typed
    cases typed with
    | boundary h _ _ => exact ih bad _ _ h
  | handler permission k a b c ia ib ic =>
    intro typed
    obtain ⟨signature,_,_,_,_,handled,returned,each⟩ :=
      (Typing.handler_iff _ _ _ _ _ _ _ _).mp typed
    rcases Bool.or_eq_true_iff.mp bad with first | arm
    · exact (Bool.or_eq_true_iff.mp first).elim
        (fun h => ia h _ _ handled) (fun h => ib h _ _ returned)
    · obtain ⟨_,h,_,_⟩ := each (fun _ => .top)
      exact ic arm _ _ h
  | _ => all_goals contradiction

def check (i : Input s) : Bool := impossible i.body.embed

theorem check_exact_negative (i : Input s) (h : check i = true) : ¬ ∃ c, Declarative i c :=
  fun ⟨c,v⟩ => sound i.body.embed h _ c v

def resume (previous : C683.Pipeline.Entry) (i : Input s) : Outcome s :=
  match previous.base i with
  | .deferred f => if check i then .rejected else .deferred f
  | x => x

theorem deferred_only (previous : C683.Pipeline.Entry) (i : Input s)
    (prior : ∀ f : F s, previous.base i ≠ .deferred f) : resume previous i = previous.base i := by
  unfold resume
  split
  · rename_i h
    exact False.elim (prior _ h)
  · rfl

theorem sound_resume (p : C683.Pipeline.Entry) (i : Input s) (ok : i.Admissible)
    (a : Yulang.I141.C675.Alternative s) (mem : a ∈ (resume p i).alternatives)
    (rows : a.RParameters) (values : a.VParameters) : Declarative i (a.instantiate rows values) := by
  unfold resume at mem
  cases prior : p.base i with
  | malformedDeclarations | rejected => simp [prior,Outcome.alternatives] at mem
  | inferred _ => exact p.sound i ok a (by simpa only [prior] using mem) rows values
  | deferred _ => cases h : check i <;> simp [prior,h,Outcome.alternatives] at mem

theorem pending (p : C683.Pipeline.Entry) (i : Input s) (f : F s)
    (h : resume p i = .deferred f) (out : Computation) :
    f.Holds (extend Empty.elim out) ↔ Declarative i out := by
  unfold resume at h
  cases prior : p.base i with
  | malformedDeclarations | rejected | inferred _ => simp [prior] at h
  | deferred old =>
    cases decide : check i with
    | true => simp [prior,decide] at h
    | false =>
      simp [prior,decide] at h
      subst f
      exact p.pending i old prior out

theorem rejects (p : C683.Pipeline.Entry) (i : Input s) (h : resume p i = .rejected) :
    ¬ ∃ out, Declarative i out := by
  unfold resume at h
  cases prior : p.base i with
  | malformedDeclarations | inferred _ => simp [prior] at h
  | rejected => exact p.reject i prior
  | deferred old =>
    cases dec : check i with
    | true => exact check_exact_negative i dec
    | false => simp [prior,dec] at h

def entry : C683.Pipeline.Entry where
  base := resume SpineResume.entry
  sound := sound_resume SpineResume.entry
  pending := pending SpineResume.entry
  reject := rejects SpineResume.entry
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s

end Yulang.I143.C687.LiteralCallReject
