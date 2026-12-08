import Goal.ApplyPrincipal

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.CallableReplayChecksC710

abbrev callback : AnnotationTy (Fin 0) := .arrow .any .bool
abbrev onInt : Signature := ⟨0,.arrow (.arrow .int .bool) .unit⟩
abbrev onUnit : Signature := ⟨0,.arrow (.arrow .unit .bool) .int⟩
def env : Env := ⟨[onInt,onUnit],[]⟩

def idSyntax : Expr := .lam (.var 0)
def source : Expr := .app idSyntax (.lam (.lit (.bool true)))
def body (first second : Nat) : Expr :=
  .record [(0,.app (.var first) (.var 0)),(1,.app (.var second) (.var 0))]
def bare : Expr := .letE source (body 1 2)
def wrapped : Expr := .lam (.letE source (body 2 3))

abbrev cb : MonoTy := .arrow .any .bool
abbrev out : MonoTy := .record (.cons 0 .unit (.cons 1 .int .nil))

private theorem same_callback_observations (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (cb : MonoTy) ↔ q.holdsAt c k (.arrow .any .bool : Demand) := by
  exact (AnnotationViews.holds_eq c k (.arrow .any .bool) q).symm

private theorem stored_callback (ctx : List Binding) : LocalTyping env.enums ctx source cb := by
  apply LocalTyping.app (input := .arrow .any .bool)
  · exact LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter
      (fun c k q h => (same_callback_observations c k q).mp h)))
  · apply LocalTyping.check (LocalTyping.lam (LocalTyping.lit (value := .bool true)))
    exact fun k q h => (same_callback_observations CastTable.empty k q).mpr h

private theorem two_consumers (ctx : List Binding) (i j : Nat)
    (slot : ctx[0]? = some (.mono cb))
    (first : ctx[i]? = some (.signature onInt))
    (second : ctx[j]? = some (.signature onUnit)) :
    LocalTyping env.enums ctx (body i j) out := by
  have goodInt : LocalTyping env.enums ctx (.var i) (.arrow (.arrow .int .bool) .unit) :=
    LocalTyping.var first (BindingTyping.signature (ComputedLet.signature_instance _))
  have goodUnit : LocalTyping env.enums ctx (.var j) (.arrow (.arrow .unit .bool) .int) :=
    LocalTyping.var second (BindingTyping.signature (ComputedLet.signature_instance _))
  have chosen := LocalTyping.var (enums := env.enums) slot BindingTyping.mono
  exact LocalTyping.record (.cons
    (LocalTyping.app goodInt (LocalTyping.check chosen ((GroundCheck.accepts_iff _ _).mp rfl)))
    (.cons (LocalTyping.app goodUnit (LocalTyping.check chosen ((GroundCheck.accepts_iff _ _).mp rfl))) .nil))

theorem bare_is_well_typed : Typing env bare out :=
  LocalTyping.letMono (stored_callback _) (two_consumers _ 1 2 rfl rfl rfl)

theorem wrapped_is_well_typed : Typing env wrapped (.arrow .any out) :=
  LocalTyping.lam (LocalTyping.letMono (stored_callback _) (two_consumers _ 2 3 rfl rfl rfl))

def succeeds (e : Expr) : Bool :=
  match Impl.infer env e with | .ok _ => true | _ => false

theorem wrapped_returns_its_principal_scheme :
    ∃ s, Impl.infer env wrapped = .ok s ∧
      ∀ t, Typing env wrapped t → ∃ u, s.Instance u ∧ Subtype u t := by
  have found : ∃ s, Impl.infer env wrapped = .ok s := by
    rw [Impl.infer.eq_1]
    exact ⟨_,rfl⟩
  obtain ⟨s,seen⟩ := found
  exact ⟨s,seen,ApplyPrincipal.returned_is_principal _ _ _ seen⟩

abbrev identityScheme : Scheme := ⟨1,[],.arrow (.param 0) (.param 0)⟩
abbrev callbackScheme : Scheme := ⟨1,[],.arrow (.param 0) .bool⟩
abbrev sourceScheme : Scheme := Apply.packet identityScheme callbackScheme (.param 0) (.param 0)

theorem source_fast_path_keeps_the_call_argument_bound : Impl.infer env source = .ok sourceScheme := by
  rw [Impl.infer.eq_1]
  rfl

theorem bare_returns_its_principal_scheme :
    ∃ s, Impl.infer env bare = .ok s ∧
      ∀ t, Typing env bare t → ∃ u, s.Instance u ∧ Subtype u t := by
  have accepted : ∃ s, Impl.infer env bare = .ok s := by
    rw [bare,Impl.infer_computed_let _ _ _ rfl,source_fast_path_keeps_the_call_argument_bound]
    exact ⟨_,rfl⟩
  obtain ⟨s,found⟩ := accepted
  exact ⟨s,found,ApplyPrincipal.returned_is_principal _ _ _ found⟩

-- Keep the source-produced shape both in one whole lexical packet and
-- in the separate packets built by the public computed-let route.
#guard (MixedMono.runLexical env bare).isSome
#guard succeeds wrapped
#guard succeeds bare

#print axioms bare_is_well_typed
#print axioms wrapped_is_well_typed
#print axioms wrapped_returns_its_principal_scheme
#print axioms source_fast_path_keeps_the_call_argument_bound
#print axioms bare_returns_its_principal_scheme
end Yulang.Goal.CallableReplayChecksC710
