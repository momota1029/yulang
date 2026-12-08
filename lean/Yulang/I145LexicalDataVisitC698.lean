import Yulang.I145ExactLexicalLetC698

/-! Structural readback when an arbitrary lexical context already has
per-variable exact readback. In contrast to Data, non-allocating value-let
is admitted, for any number of clients and any nesting depth. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (SemanticSignature)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter
open Yulang.I144.C693.GenericFamily (semantics fromFamily pureValue pureValue_has_value_shape pureValue_purifies)
inductive DataPlus : Resolved 1 → Prop
  | var (k) : DataPlus (.var k)
  | lit (b) : DataPlus (.lit b)
  | empty : DataPlus .emptyRecord
  | pair : DataPlus a → DataPlus b → DataPlus (.pair a b)
  | fst : DataPlus a → DataPlus (.fst a)
  | snd : DataPlus a → DataPlus (.snd a)
  | record (tag) : DataPlus a → DataPlus b → DataPlus (.record tag a b)
  | field (tag) : DataPlus a → DataPlus (.field tag a)
  | variant (tag) : DataPlus a → DataPlus (.variant tag a)
  | branch : DataPlus c → DataPlus a → DataPlus b → DataPlus (.branch c a b)
  | app : DataPlus f → DataPlus x → DataPlus (.app f x)
  | computed : pureValue a = false → a.embed.isValue = false →
      DataPlus a → DataPlus b → DataPlus (.letE a b)
  | valueLet : pureValue a = true → DataPlus a → DataPlus b → DataPlus (.letE a b)
  | request (op) : DataPlus a → DataPlus (.request op a)
  | handler (perm op) : DataPlus a → DataPlus b → DataPlus c → DataPlus (.handler perm op a b c)

theorem lexical_visit_exact (table : Table n) (v : Fin n → Common.Ty) (slots : Nat → Computation)
    (t : Resolved 1) (data : DataPlus t) (env : List (Saved n))
    (Γ : List (CommonEffectRecursiveSource.Binding 1))
    (sound : EnvExact (semantics (fromFamily table) v) (decode v slots) env Γ) (first last : Nat) (q : Step n)
    (ran : visit table env t first = some (q,last)) :
    q.frame = none ∧ last = first ∧
      ExactAt (semantics (fromFamily table) v) Γ t.embed (decode v slots) q := by
  induction data generalizing env Γ first last q with
  | var k =>
    cases found : env[k]? with
    | none => simp [visit,found] at ran
    | some saved =>
      have pairEq : use saved first = (q,last) := by simpa [visit,found] using ran
      obtain ⟨binding,existsIn,valid⟩ := sound k saved found
      obtain ⟨ff,nn,_⟩ := valid first
      simpa only [pairEq,Resolved.embed] using And.intro ff (And.intro nn (lookup_slot k first existsIn valid))
  | lit b =>
    simp [visit] at ran
    obtain ⟨rfl,rfl⟩ := ran
    exact ⟨rfl,rfl,literal_at _ _ _ b⟩
  | empty =>
    simp [visit] at ran
    obtain ⟨rfl,rfl⟩ := ran
    exact ⟨rfl,rfl,empty_at _ _ _⟩
  | @pair a b _ _ ha hb =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,y,j,yr,rfl,rfl⟩ := ran
    have ex := ha _ _ sound _ _ _ xr
    have ey := hb _ _ sound _ _ _ yr
    exact ⟨rfl,ey.2.1.trans ex.2.1,pair_at ex.2.2 ey.2.2⟩
  | @fst a _ ha =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,u,part,rfl,rfl⟩ := ran
    obtain ⟨l,r,head,rfl⟩ := code_proj false part
    have ex := ha _ _ sound _ _ _ xr
    exact ⟨rfl,ex.2.1,proj_at false l r head ex.2.2⟩
  | @snd a _ ha =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,u,part,rfl,rfl⟩ := ran
    obtain ⟨l,r,head,rfl⟩ := code_proj true part
    have ex := ha _ _ sound _ _ _ xr
    exact ⟨rfl,ex.2.1,proj_at true l r head ex.2.2⟩
  | @record a b tag _ _ ha hb =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,y,j,yr,rfl,rfl⟩ := ran
    have ex := ha _ _ sound _ _ _ xr
    have ey := hb _ _ sound _ _ _ yr
    exact ⟨rfl,ey.2.1.trans ex.2.1,record_at tag ex.2.2 ey.2.2⟩
  | @field a tag _ ha =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,u,field,rfl,rfl⟩ := ran
    have ex := ha _ _ sound _ _ _ xr
    exact ⟨rfl,ex.2.1,field_at tag u field ex.2.2⟩
  | @variant a tag _ ha =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,rfl,rfl⟩ := ran
    have ex := ha _ _ sound _ _ _ xr
    exact ⟨rfl,ex.2.1,variant_at tag ex.2.2⟩
  | @branch c a b _ _ _ hc ha hb =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨g,i,gr,x,j,xr,y,k,yr,rfl,rfl⟩ := ran
    have eg := hc _ _ sound _ _ _ gr
    have ex := ha _ _ sound _ _ _ xr
    have ey := hb _ _ sound _ _ _ yr
    exact ⟨rfl,ey.2.1.trans (ex.2.1.trans eg.2.1),branch_at eg.2.2 ex.2.2 ey.2.2⟩
  | @app f x _ _ hf hx =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨a,i,ar,b,j,br,c,cr,rfl,rfl⟩ := ran
    have ea := hf _ _ sound _ _ _ ar
    have eb := hx _ _ sound _ _ _ br
    obtain ⟨d,p,t,r,head,rfl⟩ := code_fixed ea.1 cr
    exact ⟨rfl,eb.2.1.trans ea.2.1,fixed_at d t p r head ea.2.2 eb.2.2⟩
  | @computed a b pu cmp _ _ ha hb =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq,
      pu,cmp,Bool.false_eq_true,ite_false] at ran
    obtain ⟨x,i,xr,y,j,yr,rfl,rfl⟩ := ran
    have ex := ha _ _ sound _ _ _ xr
    have ey := hb _ _ (env_cons (mono_slot _ _ (.pure x.code.ty)) sound) _ _ _ yr
    exact ⟨rfl,ey.2.1.trans ex.2.1,computed_let_at cmp ex.2.2 ey.2.2⟩
  | @valueLet a b pu _ _ ha hb =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq,
      pu,ite_true] at ran
    obtain ⟨x,i,xr,y,j,yr,rfl,rfl⟩ := ran
    have ex := ha _ _ sound _ _ _ xr
    have same : i = first := ex.2.1
    subst i
    have can := pureValue_purifies a pu (semantics (fromFamily table) v) Γ
    have ey := hb _ _ (env_cons (pure_slot first ex.1 ex.2.2 can) sound) _ _ _ yr
    exact ⟨ey.1,ey.2.1,pure_let_at (pureValue_has_value_shape a pu) can ex.2.2 ey.2.2⟩
  | @request a op _ ha =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,y,req,rfl,rfl⟩ := ran
    have ex := ha _ _ sound _ _ _ xr
    obtain ⟨d,found,rfl⟩ := code_request req
    exact ⟨rfl,ex.2.1,request_at op d found ex.2.2⟩
  | @handler a b c p op _ _ _ ha hb hc =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,bindings,rest,h,y,j,yr,z,k,zr,rfl,rfl⟩ := ran
    obtain ⟨d,found,allowed,cut,rfl⟩ := code_handler h
    have ex := ha _ _ sound _ _ _ xr
    have ey := hb _ _ (env_cons (mono_slot _ _ (.pure x.code.ty)) sound) _ _ _ yr
    have ez := hc _ _ (env_cons (mono_slot _ _ (.pure (.base .unit)))
      (env_cons (mono_slot _ _ (.pure (.arrow (.var (centerName d.center)) .empty x.code.ty x.code.row)))
        sound)) _ _ _ zr
    exact ⟨rfl,ez.2.1.trans (ey.2.1.trans ex.2.1),
      handler_at p op d rest found allowed cut ex.2.2 ey.2.2 ez.2.2⟩

end Yulang.I145.C698.Relation
