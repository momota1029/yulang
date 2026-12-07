import Yulang.I143StructuredProfile689

/-! A genuine pair AST may return multiple symbolic family closures
without selecting a valuation. A single valuation and a single key
interpretation are applied to every leaf; the constructor does not
allocate independent values for repeated source names. -/
namespace Yulang.I143.C689.FamilyBundle
open Yulang.I143.C687
open Yulang.I143.C688
open Common (Ty rowEmpty)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing SemanticSignature)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)

inductive Scheme (n : Nat) where
  | leaf : SymbolicEntry.Alternative n → Scheme n
  | pair : Scheme n → Scheme n → Scheme n

inductive Authenticated (table : List (SymbolicCenter.Ref n)) : Resolved 1 → Scheme n → Prop
  | leaf : SymbolicEntry.Evidence ⟨table,body⟩ a → Authenticated table body (.leaf a)
  | pair : Authenticated table l a → Authenticated table r b → Authenticated table (.pair l r) (.pair a b)

def compile (table : List (SymbolicCenter.Ref n)) :
    (t : Resolved 1) → Option {s : Scheme n // Authenticated table t s}
  | .pair l r => do
    let L ← compile table l
    let R ← compile table r
    some ⟨.pair L.val R.val,.pair L.property R.property⟩
  | t =>
    match h : SymbolicEntry.discover ⟨table,t⟩ with
    | some a => some ⟨.leaf a,.leaf ((SymbolicEntry.discover_exact ⟨table,t⟩ a).mp h)⟩
    | none => none
termination_by structural t => t

theorem compile_complete (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (a : Scheme n)
    (h : Authenticated table t a) :
    ∃ r, compile table t = some r ∧ r.val = a := by
  induction h with
  | @leaf body ref co =>
    have exact := (SymbolicEntry.discover_exact ⟨table,body⟩ ref).mpr co
    have form := co.1
    change body = SymbolicEntry.author ref.sites at form
    subst body
    unfold SymbolicEntry.author at exact
    have view : compile table (SymbolicEntry.author ref.sites) =
        some ⟨.leaf ref,Authenticated.leaf co⟩ := by
      simp only [SymbolicEntry.author,compile]
      split
      · rename_i other hit
        have equal := Option.some.inj (hit.symm.trans exact)
        subst other
        rfl
      · rename_i miss
        rw [exact] at miss
        contradiction
    exact ⟨_,view,rfl⟩
  | @pair l a r b _ _ ihL ihR =>
    obtain ⟨L,hl,eqL⟩ := ihL
    obtain ⟨R,hr,eqR⟩ := ihR
    refine ⟨⟨.pair L.val R.val,.pair L.property R.property⟩,?_,?_⟩
    · simp [compile,hl,hr]
    · simp only [eqL,eqR]

def semantics (table : List (SymbolicCenter.Ref n)) (v : Fin n → Ty)
    (key : SymbolicCenter.Ref n → Nat) : List SemanticSignature :=
  table.map fun a => FixedSend.sig (key a) (v a.center)

def denotation (v : Fin n → Ty) (key : SymbolicCenter.Ref n → Nat) : Scheme n → Ty
  | .leaf a => (FixedSend.minimum (key a.active) (v a.active.center)).1
  | .pair a b => Common.pair (denotation v key a) (denotation v key b)

def principal (v : Fin n → Ty) (key : SymbolicCenter.Ref n → Nat) (a : Scheme n) : Computation :=
  C679.LetEta.pure (denotation v key a)

theorem raw_model_exact (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (a : Scheme n)
    (receipt : Authenticated table t a) (v : Fin n → Ty) (key : SymbolicCenter.Ref n → Nat) (out : Computation) :
    Typing (semantics table v key) [] t.embed out ↔ Comp.le Common.model (principal v key a) out := by
  induction receipt generalizing out with
  | @leaf body alt e =>
    obtain ⟨form,_,rq,hd⟩ := e
    change body = SymbolicEntry.author alt.sites at form
    have aHit : (semantics table v key)[alt.sites.request]? =
      some (FixedSend.sig (key alt.active) (v alt.active.center)) := by
      simp only [semantics,List.getElem?_map,rq,Option.map_some]
    have bHit : (semantics table v key)[alt.sites.handler]? =
      some (FixedSend.sig (key alt.active) (v alt.active.center)) := by
      simp only [semantics,List.getElem?_map,hd,Option.map_some]
    rw [form]
    exact TwoIndexSend.lambda_exact _ _ _ _ _ aHit bHit _
  | @pair l a r b _ _ ihL ihR =>
    constructor
    · intro h
      cases h with
      | pair lhs rhs above =>
        have lower := (ihL _).mp lhs
        have upper := (ihR _).mp rhs
        have rows : Common.rowLe rowEmpty out.2 := Common.rowEmpty_le _
        exact ⟨Common.subtype_trans ((Common.common_pair_iff _ _ _ _).mpr ⟨lower.1,upper.1⟩) above.1,rows⟩
    · intro h
      refine .pair ((ihL _).mpr (C679.LetEta.comp_refl _)) ((ihR _).mpr (C679.LetEta.comp_refl _)) ?_
      exact ⟨h.1,fun o possibly => possibly.elim False.elim False.elim⟩

inductive Outcome (n : Nat) where
  | ready : Scheme n → Outcome n
  | pending : Resolved 1 → Outcome n

def infer (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) : Outcome n :=
  match compile table t with
  | some b => .ready b.val
  | none => .pending t

theorem infer_exact (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (a : Scheme n) :
    infer table t = .ready a ↔ Authenticated table t a := by
  constructor
  · intro h
    cases f : compile table t with
    | none => simp [infer,f] at h
    | some p =>
      have same : p.val = a := Outcome.ready.inj (by simpa only [infer,f] using h)
      rw [← same]
      exact p.property
  · intro h
    obtain ⟨r,lay,order⟩ := compile_complete table t a h
    simp only [infer,lay,order]

theorem actual_return_exact (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (a : Scheme n)
    (returned : infer table t = .ready a) (v : Fin n → Ty)
    (key : SymbolicCenter.Ref n → Nat) (out : Computation) :
    Typing (semantics table v key) [] t.embed out ↔ Comp.le Common.model (principal v key a) out :=
  raw_model_exact table t a ((infer_exact table t a).mp returned) v key out

end Yulang.I143.C689.FamilyBundle
