import Yulang.I144ActualResumeControlsC695

namespace Yulang.I144.C695.Concrete
open C694 (Shape RowCode Output Closed eval SourceCert)
open C693.GenericFamily (Decl)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)

theorem empty_of_pure (r : RowCode) (ok : r.isPure = true) : r.model = Common.rowEmpty := by
  funext k
  apply propext
  exact ⟨r.sound ok k,False.elim⟩

def Shape.Quote (s : Shape) := {t : Closed // eval t = s.model}

def quote : (s : Shape) → Option (Shape.Quote s)
  | .code a => some ⟨a,rfl⟩
  | .arrow a ar b br => do
    let out ← quote b
    if p : ar.isPure = true then
      if q : br.isPure = true then
        some ⟨.arrow a .empty out.val .empty,by
          change Common.arrow (eval a) Common.rowEmpty (eval out.val) Common.rowEmpty =
            Common.arrow (eval a) ar.model b.model br.model
          rw [empty_of_pure ar p,empty_of_pure br q,out.property]⟩
      else none
    else none

theorem no_unproved_latent_erasure (a : Closed) (ar : RowCode) (b : Shape) (br : RowCode)
    (unknown : br.isPure = false) : quote (.arrow a ar b br) = none := by
  cases e : quote b with
  | none => simp [quote,e]
  | some u => simp [quote,e,unknown]

def asCode {ds : List (Decl 0)} {env : List Output} {a : Resolved s}
    (x : SourceCert ds env a) : SourceCert ds env a :=
  match quote x.val.value with
  | none => x
  | some code =>
    ⟨⟨.code code.val,x.val.row⟩,
      Eq.mpr (congrArg (Typing _ _ a.embed)
        (congrArg (fun y : Common.Ty => (y,x.val.row.model)) code.property)) x.property⟩

theorem exact_model {ds : List (Decl 0)} {env : List Output} {a : Resolved s}
    (x : SourceCert ds env a) : (asCode x).val.model = x.val.model := by
  cases h : quote x.val.value with
  | none => simp [asCode,h]
  | some code =>
    simp only [asCode,h]
    change (eval code.val,x.val.row.model) = (x.val.value.model,x.val.row.model)
    exact congrArg (fun y : Common.Ty => (y,x.val.row.model)) code.property

end Yulang.I144.C695.Concrete
