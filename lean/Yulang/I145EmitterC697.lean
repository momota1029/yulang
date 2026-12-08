import Yulang.I145EmitterDataC697
import Yulang.I144SyntacticPurityC693

/-! Constructor-directed symbolic preview on authored AST. It does not
call the old send/record/escaping recognizers. A failure preserves the
obligation for the actual internal compiler; it is not a type error.
C697's pointwise comparisons are for specified actual controls only. -/
namespace Yulang.I145.C697.Emitter

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation Permission)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I144.C693.GenericFamily (pureValue)

abbrev Table n := List (SymbolicCenter.Ref n)

def lookup (table : Table n) (op : Nat) : Option (Nat × Ty n × Ty n) := do
  let d ← table[op]?
  return (d.declaration,.base .unit,.var (centerName d.center))

def pairPart (right : Bool) (p : Step n) : Option (Step n) :=
  match p.code.ty with
  | .pair a b => some ⟨⟨if right then b else a,p.code.row⟩,p.needs,none⟩
  | _ => none

def recordField (tag : Nat) : Ty n → Option (Ty n)
  | .record found value tail => if found = tag then some value else recordField tag tail
  | _ => none

def request (table : Table n) (op : Nat) (arg : Step n) : Option (Step n) := do
  let (declaration,send,receive) ← lookup table op
  return ⟨⟨receive,join arg.code.row (.var (.operation declaration))⟩,
    arg.needs ++ [.val arg.code.ty send],none⟩

def handler (table : Table n) (permission : Permission) (op : Nat) (x : Step n) :
    Option (List (Saved n) × Row n) := do
  let (decl,arg,out) ← lookup table op
  if permission.allows decl then
    let remaining ← Named.minus [decl] x.code.row
    let cont := TyTerm.arrow out .empty x.code.ty x.code.row
    return ([.mono (.pure arg),.mono (.pure cont)],remaining)
  else none

def visit (table : Table n) (env : List (Saved n)) : Resolved s → Nat → Option (Step n × Nat)
  | .var j,next => do return use (← env[j]?) next
  | .lit b,next => some (Step.pure (.base b),next)
  | .emptyRecord,next => some (Step.pure .exactEmpty,next)
  | .lam body,next => do
    let name := localName next
    let (b,free) ← visit table (.mono (.var name) :: env) body (next+1)
    return ((← makeLambda name b),free)
  | .app a b,next => do
    let (f,i) ← visit table env a next
    let (x,j) ← visit table env b i
    return ((← apply f x),j)
  | .letE rhs body,next => do
    let (x,i) ← visit table env rhs next
    if pureValue rhs then
      let (b,j) ← visit table (.poly x next i :: env) body i
      -- An unevaluated but ill-typed RHS is not silently dropped.
      let needs := (x.needs.filter (!·.trivial)) ++ b.needs
      return ({b with needs := needs},j)
    else if rhs.embed.isValue then none else
      let (b,j) ← visit table (.mono (.pure x.code.ty) :: env) body i
      return (⟨⟨b.code.ty,join x.code.row b.code.row⟩,x.needs ++ b.needs,none⟩,j)
  | .pair a b,next => do
    let (x,i) ← visit table env a next
    let (y,j) ← visit table env b i
    return (Step.combine .pair x y,j)
  | .fst a,next => do
    let (x,i) ← visit table env a next
    return ((← pairPart false x),i)
  | .snd a,next => do
    let (x,i) ← visit table env a next
    return ((← pairPart true x),i)
  | .record tag a b,next => do
    let (x,i) ← visit table env a next
    let (y,j) ← visit table env b i
    let p := Step.combine (.record tag) x y
    -- The constructor's demand on the tail is still internal.
    let needs := p.needs ++ [.val y.code.ty .emptyRecord]
    return ({p with needs := needs},j)
  | .field tag a,next => do
    let (x,i) ← visit table env a next
    let value ← recordField tag x.code.ty
    return (⟨⟨value,x.code.row⟩,x.needs,none⟩,i)
  | .variant tag a,next => do
    let (x,i) ← visit table env a next
    return (⟨⟨.variant tag x.code.ty,x.code.row⟩,x.needs,none⟩,i)
  | .branch condition yes no,next => do
    let (c,i) ← visit table env condition next
    let (l,j) ← visit table env yes i
    let (r,k) ← visit table env no j
    let arms := Step.combine merge l r
    return (⟨⟨arms.code.ty,join c.code.row arms.code.row⟩,
      c.needs ++ [.val c.code.ty (.base .bool)] ++ arms.needs,none⟩,k)
  | .boundary _ _,_ => none
  | .request op t,next => do
    let (x,i) ← visit table env t next
    return ((← request table op x),i)
  | .handler scope op a r o,next => do
    let (x,i) ← visit table env a next
    let (bindings,rest) ← handler table scope op x
    let (ret,j) ← visit table (.mono (.pure x.code.ty) :: env) r i
    let (arm,k) ← visit table (bindings ++ env) o j
    return (⟨⟨merge ret.code.ty arm.code.ty,join rest (join ret.code.row arm.code.row)⟩,
      x.needs ++ ret.needs ++ arm.needs,none⟩,k)
termination_by structural t _ => t

def preview (table : Table n) (t : Resolved s) : Option (Code n) := do
  let (found,_) ← visit table [] t 0
  if found.needs.all Need.trivial then some (Yulang.I145.C696.Readback.cleanCode found.code) else none

def checkedPreview (table : Table n) (t : Resolved s) : Option Surface.Checked :=
  (preview table t).bind Surface.checked

def decode (v : Fin n → Common.Ty) (q : Nat → Computation) : Name n → Computation :=
  Named.decode 1 fun
    | .center j => (v j,Common.rowEmpty)
    | .localSlot id => q id

end Yulang.I145.C697.Emitter
