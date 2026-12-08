import Yulang.I144PositiveShapeC694
import Yulang.CommonEffectOutputWeakening

namespace Yulang.I144.C694
open Core.PresenceGeneration (Comp)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectOutputWeakening (typing_weaken)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I141.C675 (Resolved)
open C693.GenericFamily (Decl)

variable {table : List (Decl 0)} {env : List Output} {a b c : Resolved s}

def literal (env : List Output) (b : Inference.Base) : SourceCert table env (Resolved.lit (scopes := s) b) :=
  ⟨.asPure (.code (.base b)),.lit (comp_refl _)⟩

def empty (env : List Output) : SourceCert table env (Resolved.emptyRecord (scopes := s)) :=
  ⟨.asPure (.code .exactEmpty),.emptyRecord (comp_refl _)⟩

def lookupVar (env : List Output) (j : Nat) :
    (choice : Option Output) → env[j]? = choice → Option (SourceCert table env (Resolved.var (scopes := s) j))
  | none,_ => none
  | some a,h =>
    some ⟨a,Typing.var (by simp [bindings,List.getElem?_map,h]) (.mono (comp_refl _))⟩

def variableAt (env : List Output) (j : Nat) : Option (SourceCert table env (Resolved.var (scopes := s) j)) :=
  lookupVar env j _ rfl

def letOne (x : SourceCert table env a)
    (y : SourceCert table (Output.asPure x.val.value :: env) b) :
    SourceCert table env (.letE a b) :=
  ⟨⟨y.val.value,x.val.row.join y.val.row⟩,.letComputed x.property y.property (comp_refl _)⟩

def lambdaOne (d : Closed)
    (y : SourceCert table (Output.asPure (.code d) :: env) b) : SourceCert table env (.lam b) :=
  ⟨.asPure (.arrow d .empty y.val.value y.val.row),.lam y.property (comp_refl _)⟩

def AppView (a : Output) :=
  {v : Closed × RowCode × Output //
    a.model.1 = Comp.arrow Common.model (eval v.1,v.2.1.model) v.2.2.model}

def readArrow (a : Output) : Option (AppView a) :=
  match a with
  | ⟨.arrow ts tr bs br,_⟩ => some ⟨(ts,tr,⟨bs,br⟩),rfl⟩
  | ⟨.code t,_⟩ =>
    match t with
    | .arrow ts tr bs br =>
      some ⟨(ts,.written tr,⟨.reflect bs,.written br⟩),by
        simp only [Output.model,Shape.model,eval,Core.PresenceGeneration.TyTerm.eval,
          RowCode.written_exact,Shape.reflect_exact]; rfl⟩
    | _ => none

def applyOne (f : SourceCert table env a) (x : SourceCert table env b) : Option (SourceCert table env (.app a b)) := do
  let arrow ← readArrow f.val
  let arg ← x.val.code
  let fits ← sub arg.val arrow.val.1
  if ok : x.val.row.isPure = true then
    let result := arrow.val.2.2
    let fType := f.property
    let toArg := typing_weaken x.property (eval arrow.val.1,arrow.val.2.1.model)
      ⟨by rw [← arg.property]; exact fits.property,
       Common.rowLe_trans (x.val.row.sound ok) (Common.rowEmpty_le _)⟩
    let readFn : Typing _ _ a.embed
        (Comp.arrow Common.model (eval arrow.val.1,arrow.val.2.1.model) result.model,f.val.row.model) := by
      change Typing _ _ a.embed (f.val.model.1,f.val.row.model) at fType
      rwa [arrow.property] at fType
    return ⟨⟨result.value,f.val.row.join result.row⟩,.app readFn toArg (comp_refl _)⟩
  else none

def pairOne (x : SourceCert table env a) (y : SourceCert table env b) : Option (SourceCert table env (.pair a b)) := do
  let l ← x.val.code
  let r ← y.val.code
  return ⟨⟨.code (.pair l.val r.val),x.val.row.join y.val.row⟩,
    .pair x.property y.property ⟨by
      change Common.Subtype (Common.model.pair x.val.model.1 y.val.model.1)
        (Common.model.pair (eval l.val) (eval r.val))
      rw [l.property,r.property]; exact Common.subtype_refl _,Common.rowLe_refl _⟩⟩

def recordOne (tag : Nat) (x : SourceCert table env a) (y : SourceCert table env b) :
    Option (SourceCert table env (.record tag a b)) := do
  let l ← x.val.code
  let r ← y.val.code
  let tail ← sub r.val .emptyRecord
  return ⟨⟨.code (.record tag l.val r.val),x.val.row.join y.val.row⟩,
    .record x.property y.property (by rw [← r.property]; exact tail.property) ⟨by
      change Common.Subtype (Common.model.record tag x.val.model.1 y.val.model.1)
        (Common.model.record tag (eval l.val) (eval r.val))
      rw [l.property,r.property]; exact Common.subtype_refl _,Common.rowLe_refl _⟩⟩

def variantOne (tag : Nat) (x : SourceCert table env a) : Option (SourceCert table env (.variant tag a)) := do
  let v ← x.val.code
  return ⟨⟨.code (.variant tag v.val),x.val.row⟩,
    .variant x.property ⟨by
      change Common.Subtype (Common.model.variant tag x.val.model.1) (Common.model.variant tag (eval v.val))
      rw [v.property]; exact Common.subtype_refl _,Common.rowLe_refl _⟩⟩

def branchOne (g : SourceCert table env a) (x : SourceCert table env b) (y : SourceCert table env c) :
    Option (SourceCert table env (.branch a b c)) := do
  let guard ← g.val.code
  let l ← x.val.code
  let r ← y.val.code
  let ok ← sub guard.val (.base .bool)
  let typedGuard := typing_weaken g.property (Common.model.base .bool,g.val.row.model)
    ⟨by rw [← guard.property]; exact ok.property,Common.rowLe_refl _⟩
  return ⟨⟨.code (.union l.val r.val),g.val.row.join (x.val.row.join y.val.row)⟩,
    .branch typedGuard x.property y.property ⟨by
      change Common.Subtype (Common.model.union x.val.model.1 y.val.model.1)
        (Common.model.union (eval l.val) (eval r.val))
      rw [l.property,r.property]; exact Common.subtype_refl _,Common.rowLe_refl _⟩⟩

end Yulang.I144.C694
