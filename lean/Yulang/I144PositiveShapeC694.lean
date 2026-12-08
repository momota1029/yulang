import Yulang.I144PositivePoolC694

namespace Yulang.I144.C694
open C693.GenericFamily (Decl semantics checkUniform uniform_sound)
open Core.PresenceGeneration (TyTerm RowTerm Comp)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C679.LetEta (pure)

structure RowCode where
  model : Common.Row
  isPure : Bool
  sound : isPure = true → Common.rowLe model Common.rowEmpty

namespace RowCode

def empty : RowCode := ⟨Common.rowEmpty,true,fun _ => Common.rowLe_refl _⟩

def opaqueRow (r : Common.Row) : RowCode := ⟨r,false,by intro no; contradiction⟩

def join (r q : RowCode) : RowCode :=
  ⟨Common.rowJoin r.model q.model,r.isPure && q.isPure,
    fun yes i h => h.elim (r.sound (Bool.and_eq_true_iff.mp yes).1 i)
                          (q.sound (Bool.and_eq_true_iff.mp yes).2 i)⟩

def written : RowTerm Empty → RowCode
  | .var impossible => impossible.elim
  | .empty => empty
  | .join a b => join (written a) (written b)

theorem written_exact (r : RowTerm Empty) : (written r).model = r.eval Common.model Empty.elim := by
  induction r with
  | var x => exact x.elim
  | empty => rfl
  | join a b ha hb => simp only [written,join,RowTerm.eval,ha,hb]; rfl

end RowCode

inductive Shape where
  | code (value : Closed)
  | arrow (arg : Closed) (argRow : RowCode) (ret : Shape) (retRow : RowCode)

def Shape.model : Shape → Common.Ty
  | .code v => eval v
  | .arrow a ar b br => Comp.arrow Common.model (eval a,ar.model) (b.model,br.model)

def Shape.reflect : Closed → Shape
  | .arrow a ar b br => .arrow a (.written ar) (reflect b) (.written br)
  | a => .code a

theorem Shape.reflect_exact (a : Closed) : (reflect a).model = eval a := by
  induction a with
  | arrow a ar b br ihA ihB =>
    simp only [reflect,model,RowCode.written_exact,ihB]
    rfl
  | var x => exact x.elim
  | _ => rfl

structure Output where
  value : Shape
  row : RowCode

def Output.model (out : Output) : Computation := (out.value.model,out.row.model)
def Output.asPure (a : Shape) : Output := ⟨a,.empty⟩

def bindings (env : List Output) : List (Binding s) := env.map fun v => .mono v.model

abbrev SourceCert (table : List (Decl 0)) (env : List Output)
    (term : Yulang.I141.C675.Resolved s) :=
  {out : Output // Typing (semantics table Fin.elim0) (bindings env) term.embed out.model}

def SubCert (a b : Closed) := {_token : Unit // Common.Subtype (eval a) (eval b)}

def sub (a b : Closed) : Option (SubCert a b) :=
  (checkUniform a b).map fun h => ⟨(),uniform_sound a b h Empty.elim⟩

def Output.Code (a : Output) := {t : Closed // eval t = a.model.1}

def Output.code (a : Output) : Option a.Code :=
  match a with
  | ⟨.code t,_⟩ => some ⟨t,rfl⟩
  | ⟨.arrow _ _ _ _,_⟩ => none

end Yulang.I144.C694
