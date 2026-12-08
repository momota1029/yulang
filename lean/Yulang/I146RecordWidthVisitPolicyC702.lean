import Yulang.I146RecordWidthRenamingC702

/-! The ordinary symbolic family traversal has one lambda close hook.
Existing call/field/let/row actions and allocation are unchanged.
Using the old hook recovers the old traversal on every AST. -/
namespace Yulang.I146.C702.Records.Policy

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation Permission)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I144.C693.GenericFamily (pureValue)
open Yulang.I145.C697
open Yulang.I145.C697.Emitter
open Yulang.I145.C698.Relation (DataPlus)

abbrev Close (n : Nat) := Name n → Step n → Option (Step n)

def visitWith (close : Close n) (table : Table n) (env : List (Saved n)) : Resolved s → Nat → Option (Step n × Nat)
  | .var j,next => do return use (← env[j]?) next
  | .lit b,next => some (Step.pure (.base b),next)
  | .emptyRecord,next => some (Step.pure .exactEmpty,next)
  | .lam body,next => do
    let name := localName next
    let (b,free) ← visitWith close table (.mono (.var name) :: env) body (next+1)
    return ((← close name b),free)
  | .app a b,next => do
    let (f,i) ← visitWith close table env a next
    let (x,j) ← visitWith close table env b i
    return ((← apply f x),j)
  | .letE rhs body,next => do
    let (x,i) ← visitWith close table env rhs next
    if pureValue rhs then
      let (b,j) ← visitWith close table (.poly x next i :: env) body i
      -- An unevaluated but ill-typed RHS is not silently dropped.
      let needs := (x.needs.filter (!·.trivial)) ++ b.needs
      return ({b with needs := needs},j)
    else if rhs.embed.isValue then none else
      let (b,j) ← visitWith close table (.mono (.pure x.code.ty) :: env) body i
      return (⟨⟨b.code.ty,join x.code.row b.code.row⟩,x.needs ++ b.needs,none⟩,j)
  | .pair a b,next => do
    let (x,i) ← visitWith close table env a next
    let (y,j) ← visitWith close table env b i
    return (Step.combine .pair x y,j)
  | .fst a,next => do
    let (x,i) ← visitWith close table env a next
    return ((← pairPart false x),i)
  | .snd a,next => do
    let (x,i) ← visitWith close table env a next
    return ((← pairPart true x),i)
  | .record tag a b,next => do
    let (x,i) ← visitWith close table env a next
    let (y,j) ← visitWith close table env b i
    let p := Step.combine (.record tag) x y
    -- The constructor's demand on the tail is still internal.
    let needs := p.needs ++ [.val y.code.ty .emptyRecord]
    return ({p with needs := needs},j)
  | .field tag a,next => do
    let (x,i) ← visitWith close table env a next
    let value ← recordField tag x.code.ty
    return (⟨⟨value,x.code.row⟩,x.needs,none⟩,i)
  | .variant tag a,next => do
    let (x,i) ← visitWith close table env a next
    return (⟨⟨.variant tag x.code.ty,x.code.row⟩,x.needs,none⟩,i)
  | .branch condition yes no,next => do
    let (c,i) ← visitWith close table env condition next
    let (l,j) ← visitWith close table env yes i
    let (r,k) ← visitWith close table env no j
    let arms := Step.combine merge l r
    return (⟨⟨arms.code.ty,join c.code.row arms.code.row⟩,
      c.needs ++ [.val c.code.ty (.base .bool)] ++ arms.needs,none⟩,k)
  | .boundary _ _,_ => none
  | .request op t,next => do
    let (x,i) ← visitWith close table env t next
    return ((← request table op x),i)
  | .handler scope op a r o,next => do
    let (x,i) ← visitWith close table env a next
    let (bindings,rest) ← handler table scope op x
    let (ret,j) ← visitWith close table (.mono (.pure x.code.ty) :: env) r i
    let (arm,k) ← visitWith close table (bindings ++ env) o j
    return (⟨⟨merge ret.code.ty arm.code.ty,join rest (join ret.code.row arm.code.row)⟩,
      x.needs ++ ret.needs ++ arm.needs,none⟩,k)
termination_by structural t _ => t

theorem choosing_the_ordinary_close_recovers_every_original_visit
    (table : Table n) (ast : Resolved s) (env : List (Saved n)) (next : Nat) :
    visitWith makeLambda table env ast next = visit table env ast next := by
  induction ast generalizing env next <;> simp_all only [visitWith,visit]

theorem body_grammar_without_lambdas_is_independent_of_close
    (close : Close n) (table : Table n) (ast : Resolved 1) (grammar : DataPlus ast)
    (env : List (Saved n)) (next : Nat) :
    visitWith close table env ast next = visit table env ast next := by
  induction grammar generalizing env next <;> simp_all only [visitWith,visit]

end Yulang.I146.C702.Records.Policy
