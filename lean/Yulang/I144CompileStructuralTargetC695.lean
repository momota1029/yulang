import Yulang.I144AlignedTargetGuardC695

namespace Yulang.I144.C695.StructuralTarget
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (localEnv)
open C694.ProductCover (evalAt)
open C694.Envelope (hull arrow_rows_are_empty local_rows)
open C694 (eval)

private theorem congr₂ (f : A → B → C) {a a' : A} {b b' : B}
    (x : a = a') (y : b = b') : f a b = f a' b' := by cases x; cases y; rfl

def Tree.Pure : Tree α p → Prop
  | .leaf _ => True
  | .pair a b => a.Pure ∧ b.Pure
  | .variant _ a => a.Pure
  | .arrow a b r s => a.Pure ∧ b.Pure ∧ r = Common.rowEmpty ∧ s = Common.rowEmpty

def localAxis (j : Fin n) (p : Bool) : Axis (Fin n → Common.Ty) p :=
  ⟨fun l => l j,fun _ => if p then .top else .bottom,
    fun l => by
      cases p
      · exact CommonEffectTypeNormalisation.bottom_subtype _
      · exact CommonEffectTypeNormalisation.subtype_top _⟩

def constantAxis (t : Common.Ty) (p : Bool) : Axis (Fin n → Common.Ty) p :=
  ⟨fun _ => t,fun _ => .top,fun _ => rel_refl _ _⟩

def topLocal : Fin n → Common.Ty := fun _ => .top
def bottomLocal : Fin n → Common.Ty := fun _ => .bottom

def Endpoints (tree : Tree (Fin n → Common.Ty) p) : Prop :=
  ∀ l ∈ tree.samples, l = topLocal ∨ l = bottomLocal

theorem append_endpoints {f g : List (Fin n → Common.Ty)}
    (a : ∀ l ∈ f, l = topLocal ∨ l = bottomLocal)
    (b : ∀ l ∈ g, l = topLocal ∨ l = bottomLocal) :
    ∀ l ∈ f ++ g, l = topLocal ∨ l = bottomLocal :=
  fun l hit => (List.mem_append.mp hit).elim (a l) (b l)

structure Compiled (t : TyTerm (Empty ⊕ Fin n)) (p : Bool) where
  tree : Tree (Fin n → Common.Ty) p
  meaning : ∀ l, tree.read l = evalAt t l
  pure : tree.Pure
  envelope : tree.envelope = eval (hull p t)
  endpoints : Endpoints tree

def constant (t : TyTerm (Empty ⊕ Fin n)) (p : Bool) (v : Common.Ty)
    (h : ∀ l, v = evalAt t l) (hullEq : v = eval (hull p t)) : Compiled t p :=
  ⟨.leaf (constantAxis v p),h,trivial,hullEq,
    fun _ h => Or.inl (List.mem_singleton.mp h)⟩

def compile : (t : TyTerm (Empty ⊕ Fin n)) → (p : Bool) → Option (Compiled t p)
  | .var (.inl e), _ => e.elim
  | .var (.inr j), p =>
    some ⟨.leaf (localAxis j p),fun _ => rfl,trivial,(by cases p <;> rfl),
      fun _ h => by
        have eq := List.mem_singleton.mp h
        cases p
        · exact Or.inr eq
        · exact Or.inl eq⟩
  | .top,p => some (constant .top p .top (fun _ => rfl) rfl)
  | .bottom,p => some (constant .bottom p .bottom (fun _ => rfl) rfl)
  | .base k,p => some (constant (.base k) p (.base k) (fun _ => rfl) rfl)
  | .emptyRecord,p => some (constant .emptyRecord p Common.emptyRecord (fun _ => rfl) rfl)
  | .exactEmpty,p => some (constant .exactEmpty p Common.exactEmpty (fun _ => rfl) rfl)
  | .pair a b,p => do
    let x ← compile a p
    let y ← compile b p
    return ⟨.pair x.tree y.tree,fun l => congr₂ Common.pair (x.meaning l) (y.meaning l),
      ⟨x.pure,y.pure⟩,congr₂ Common.pair x.envelope y.envelope,append_endpoints x.endpoints y.endpoints⟩
  | .variant tag a,p => do
    let x ← compile a p
    return ⟨.variant tag x.tree,fun l => congrArg (Common.variant tag) (x.meaning l),
      x.pure,congrArg (Common.variant tag) x.envelope,x.endpoints⟩
  | .arrow a ar b br,p => do
    let x ← compile a (!p)
    let y ← compile b p
    return ⟨.arrow x.tree y.tree Common.rowEmpty Common.rowEmpty,fun l => by
      change Common.arrow (x.tree.read l) Common.rowEmpty (y.tree.read l) Common.rowEmpty =
        Common.arrow (evalAt a l) (ar.eval Common.model (localEnv Empty.elim l))
          (evalAt b l) (br.eval Common.model (localEnv Empty.elim l))
      rw [x.meaning l,y.meaning l,arrow_rows_are_empty _ _ (local_rows l),arrow_rows_are_empty _ _ (local_rows l)]
      ,⟨x.pure,y.pure,rfl,rfl⟩,
      congr₂ (fun aa bb => Common.arrow aa Common.rowEmpty bb Common.rowEmpty) x.envelope y.envelope,append_endpoints x.endpoints y.endpoints⟩
  | .union ..,_ | .inter ..,_ | .record ..,_ | .recordDefault ..,_ | .required ..,_ => none

theorem compile_exact (t : TyTerm (Empty ⊕ Fin n)) (p : Bool) (c : Compiled t p)
    (target : c.tree.Target) :
    Rel p (eval (hull p t)) (c.tree.denote target) ↔
      ∀ l, Rel p (evalAt t l) (c.tree.denote target) := by
  rw [← c.envelope]
  exact (c.tree.exact_envelope target).trans
    ⟨fun h l => c.meaning l ▸ h l,fun h l => (c.meaning l).symm ▸ h l⟩

theorem two_worlds_exact (t : TyTerm (Empty ⊕ Fin n)) (c : Compiled t true)
    (target : Targets c.tree) :
    (Common.Subtype (evalAt t topLocal) target.denote ∧
     Common.Subtype (evalAt t bottomLocal) target.denote) ↔
      ∀ l, Common.Subtype (evalAt t l) target.denote := by
  constructor
  · intro extremes v
    have tests : ∀ l ∈ c.tree.samples, Common.Subtype (c.tree.read l) target.denote := by
      intro l hit
      rw [c.meaning l]
      rcases c.endpoints l hit with rfl | rfl
      · exact extremes.1
      · exact extremes.2
    exact c.meaning v ▸ target.exact_samples.mp tests v
  · intro all
    exact ⟨all topLocal,all bottomLocal⟩

end Yulang.I144.C695.StructuralTarget
