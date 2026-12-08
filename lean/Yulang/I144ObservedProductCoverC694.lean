import Yulang.I144ProductSampleCoverC694

namespace Yulang.I144.C694.ProductCover
open C693.GenericFamily
open C690.HandlerComposition (operation)
open C690.FamilySemantics (le_trans)
open C690.Interface
open Core.PresenceGeneration (TyTerm Comp)
open CommonEffectRecursiveSource (Binding Typing SemanticSignature Expr)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C679.LetEta (pure comp_refl)
open ProjectionPath (Least Rooted Walk)

def Locals (m : Nat) := Fin m → Common.Ty
def evalAt (t : TyTerm (Empty ⊕ Fin m)) (l : Locals m) : Common.Ty :=
  t.eval Common.model (localEnv Empty.elim l)

structure Quoted (t : TyTerm (Empty ⊕ Fin m)) where
  tree : Tree (Locals m)
  meaning : ∀ l, tree.read l = evalAt t l

def high (t : TyTerm (Empty ⊕ Fin m)) (j : Fin m) : Bool :=
  wantsHigh (Sum.elim Empty.elim fun i => decide (i = j)) true t

def quoteLeaf (t : TyTerm (Empty ⊕ Fin m)) : Option (Quoted t) :=
  if h : tests (extendFlags (high t)) true t = true then
    some ⟨.leaf (evalAt t) (extreme (high t)) (fun l =>
      from_variance t (extendFlags (high t)) (localEnv Empty.elim l)
        (localEnv Empty.elim (extreme (high t))) (extremal_types (high t) l)
        (locals_rows_equal _ _) true h),fun _ => rfl⟩
  else none

def quoteProduct (t : TyTerm (Empty ⊕ Fin m)) : Option (Quoted t) :=
  match t with
  | .pair a b => do
    let x ← quoteProduct a
    let y ← quoteProduct b
    return ⟨.pair x.tree y.tree,fun l => by
      change Common.pair (x.tree.read l) (y.tree.read l) = Common.pair (evalAt a l) (evalAt b l)
      rw [x.meaning l,y.meaning l]⟩
  | t => quoteLeaf t

theorem quoted_cover (t : TyTerm (Empty ⊕ Fin m)) (q : Quoted t) (target : Common.Ty) :
    (∀ l ∈ q.tree.samples, Common.Subtype (evalAt t l) target) ↔
      ∀ l, Common.Subtype (evalAt t l) target := by
  simpa only [q.meaning] using q.tree.finite_cover target

inductive OutputView (t : TyTerm (Empty ⊕ Fin m)) (s : Nat) :
    Resolved s → TyTerm (Empty ⊕ Fin m) → Type where
  | path {a : Resolved s} (r : Rooted 0 a) (w : Walk r.val t u) : OutputView t s a u
  | pair : OutputView t s a u → OutputView t s b v → OutputView t s (.pair a b) (.pair u v)

def asPath (t : TyTerm (Empty ⊕ Fin m)) (e : Resolved s) :
    Option (Σ a : TyTerm (Empty ⊕ Fin m), OutputView t s e a) := do
  let path ← ProjectionPath.see 0 e
  let type ← ProjectionPath.get path.val t
  return ⟨type.1,.path path type.2⟩

def read (t : TyTerm (Empty ⊕ Fin m)) :
    (arm : Resolved s) → Option (Σ a : TyTerm (Empty ⊕ Fin m), OutputView t s arm a)
  | .pair a b => do
    let p ← read t a
    let q ← read t b
    return ⟨.pair p.1 q.1,.pair p.2 q.2⟩
  | arm => asPath t arm

theorem least_pair (S : List SemanticSignature) (Γ : List (Binding s)) (a b : Expr s) (x y : Common.Ty)
    (l : Least S Γ a (pure x)) (r : Least S Γ b (pure y)) :
    Least S Γ (.pair a b) (pure (Common.pair x y)) := by
  intro out
  constructor
  · intro typed
    obtain ⟨u,v,hu,hv,wide⟩ := (Typing.pair_iff _ _ _ _ _).mp typed
    have lu := (l u).mp hu
    have rv := (r v).mp hv
    exact le_trans _ (Common.model.pair u.1 v.1,Common.rowJoin u.2 v.2) _
      ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨lu.1,rv.1⟩,Common.rowEmpty_le _⟩ wide
  · intro above
    exact .pair ((l _).mpr (comp_refl _)) ((r _).mpr (comp_refl _))
      ⟨above.1,fun _ h => h.elim False.elim False.elim⟩

theorem OutputView.meaning {t u : TyTerm (Empty ⊕ Fin m)} {e : Resolved s}
    (q : OutputView t s e u) (S : List SemanticSignature) (Γ : List (Binding s)) (l : Locals m)
    (payload : Γ[0]? = some (.mono (pure (evalAt t l)))) :
    Least S Γ e.embed (pure (evalAt u l)) := by
  induction q with
  | path p w => exact ProjectionPath.rooted_least p w (localEnv Empty.elim l) S Γ payload
  | pair a b ia ib => exact least_pair S Γ _ _ _ _ ia ib

def makeCover {table : List (Decl n)} (r : Decl n) (t u : TyTerm (Empty ⊕ Fin r.locals))
    (arm : Resolved s) (observed : OutputView t s arm u) (payload : r.arg = .authored t)
    (quoted : Quoted u) : FiniteCover.Cover table r arm :=
  match h : quoted.tree.samples with
  | [] => False.elim (quoted.tree.samples_nonempty h)
  | x::xs =>
    ⟨xs.length,fun j => (x::xs).get j,
      fun v Γ input out => by
        have exact (l : Locals r.locals) :
            Least (semantics table v) (operation Γ (r.interpret v) l input) arm.embed (pure (evalAt u l)) :=
          observed.meaning _ _ l (by simp [operation,Decl.interpret,payload,Centre.eval,evalAt])
        constructor
        · intro checks l
          apply (exact l out).mpr
          have each (l : Locals r.locals) (mem : l ∈ quoted.tree.samples) :
              Common.Subtype (evalAt u l) out.1 := by
            rw [h] at mem
            obtain ⟨i,eq⟩ := List.mem_iff_get.mp mem
            exact eq ▸ ((exact ((x::xs).get i) out).mp (checks i)).1
          exact ⟨(quoted_cover u quoted out.1).mp each l,Common.rowEmpty_le _⟩
        · intro all j
          exact all ((x::xs).get j)⟩

def discover {table : List (Decl n)} (r : Decl n) (arm : Resolved s) :
    Option (FiniteCover.Cover table r arm) :=
  match p : r.arg with
  | .authored t => do
    let v ← read t arm
    let out ← quoteProduct v.1
    return makeCover r t v.1 arm v.2 p out
  | _ => none

end Yulang.I144.C694.ProductCover
