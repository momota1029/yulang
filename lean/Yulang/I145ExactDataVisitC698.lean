import Yulang.I145ExactHandlerC698

/-! Independent syntax for the comparison subfragment: no abstraction or
value-let. The structural theorem follows the C697 visitor, rather than
asking the caller for child minima, ledger validity, or desired answers.
Success is hypothetical; failed head operations are not type rejections. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter
open Yulang.I144.C693.GenericFamily (semantics fromFamily pureValue)

inductive Data : Resolved 1 → Prop
  | var (k) : Data (.var k)
  | lit (b) : Data (.lit b)
  | empty : Data .emptyRecord
  | pair : Data a → Data b → Data (.pair a b)
  | fst : Data a → Data (.fst a)
  | snd : Data a → Data (.snd a)
  | record (tag) : Data a → Data b → Data (.record tag a b)
  | field (tag) : Data a → Data (.field tag a)
  | variant (tag) : Data a → Data (.variant tag a)
  | branch : Data c → Data a → Data b → Data (.branch c a b)
  | app : Data f → Data x → Data (.app f x)
  | computed : pureValue a = false → a.embed.isValue = false →
      Data a → Data b → Data (.letE a b)
  | request (op) : Data a → Data (.request op a)
  | handler (perm op) : Data a → Data b → Data c → Data (.handler perm op a b c)

def synthEnv (cs : List (Code n)) : List (Saved n) := cs.map Saved.mono

def semEnv (γ : Name n → Computation) (cs : List (Code n)) :
    List (CommonEffectRecursiveSource.Binding 1) := cs.map (fun x => .mono (x.eval Common.model γ))

theorem code_proj {a b : Step n} (right : Bool) (got : pairPart right a = some b) :
    ∃ x y, a.code.ty = .pair x y ∧
      b = ⟨⟨if right then y else x,a.code.row⟩,a.needs,none⟩ := by
  unfold pairPart at got
  split at got
  · exact ⟨_,_,‹_›,(Option.some.inj got).symm⟩
  · cases got

theorem code_fixed {a b c : Step n} (plain : a.frame = none) (got : apply a b = some c) :
    ∃ d p t r, a.code.ty = .arrow d p t r ∧
      c = ⟨⟨t,join a.code.row r⟩,a.needs ++ b.needs ++ [.val b.code.ty d,.eff b.code.row p],none⟩ := by
  simp only [apply,plain] at got
  split at got
  · exact ⟨_,_,_,_,‹_›,(Option.some.inj got).symm⟩
  · cases got

theorem code_request {table : Table n} {op : Nat} {a b : Step n} (ran : request table op a = some b) :
    ∃ d, table[op]? = some d ∧
      b = ⟨⟨.var (centerName d.center),join a.code.row (.var (.operation d.declaration))⟩,
        a.needs ++ [.val a.code.ty (.base .unit)],none⟩ := by
  cases entry : table[op]? with
  | none => simp [request,lookup,entry] at ran
  | some d =>
    refine ⟨d,rfl,?_⟩
    simpa [request,lookup,entry] using ran.symm

theorem code_handler {table : Table n} {op : Nat} {p} {a : Step n}
    {bindings : List (Saved n)} {rest : Row n}
    (ran : handler table p op a = some (bindings,rest)) :
    ∃ d, table[op]? = some d ∧ p.allows d.declaration = true ∧
      Yulang.I145.C697.Named.minus [d.declaration] a.code.row = some rest ∧
      bindings = synthEnv [.pure (.base .unit),
        .pure (.arrow (.var (centerName d.center)) .empty a.code.ty a.code.row)] := by
  cases entry : table[op]? with
  | none => simp [handler,lookup,entry] at ran
  | some d =>
    by_cases allowed : p.allows d.declaration = true
    · cases cut : Yulang.I145.C697.Named.minus [d.declaration] a.code.row with
      | none => simp [handler,lookup,entry,allowed,cut] at ran
      | some residue =>
        simp [handler,lookup,entry,allowed,cut] at ran
        obtain ⟨rfl,rfl⟩ := ran
        exact ⟨d,rfl,allowed,cut,rfl⟩
    · simp [handler,lookup,entry,allowed] at ran

theorem data_visit_exact (table : Table n) (v : Fin n → Common.Ty) (slots : Nat → Computation)
    (t : Resolved 1) (data : Data t) (cs : List (Code n)) (first last : Nat) (q : Step n)
    (ran : visit table (synthEnv cs) t first = some (q,last)) :
    q.frame = none ∧ last = first ∧
      ExactAt (semantics (fromFamily table) v) (semEnv (decode v slots) cs) t.embed (decode v slots) q := by
  induction data generalizing cs first last q with
  | var k =>
    cases found : cs[k]? with
    | none => simp [visit,synthEnv,List.getElem?_map,found] at ran
    | some c =>
      simp [visit,synthEnv,List.getElem?_map,found,use] at ran
      obtain ⟨rfl,rfl⟩ := ran
      exact ⟨rfl,rfl,mono_at _ _ _ k c (by simp [semEnv,List.getElem?_map,found])⟩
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
    have ex := ha _ _ _ _ xr
    have ey := hb _ _ _ _ yr
    exact ⟨rfl,ey.2.1.trans ex.2.1,pair_at ex.2.2 ey.2.2⟩
  | @fst a _ ha =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,u,part,rfl,rfl⟩ := ran
    obtain ⟨l,r,head,rfl⟩ := code_proj false part
    have ex := ha _ _ _ _ xr
    exact ⟨rfl,ex.2.1,proj_at false l r head ex.2.2⟩
  | @snd a _ ha =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,u,part,rfl,rfl⟩ := ran
    obtain ⟨l,r,head,rfl⟩ := code_proj true part
    have ex := ha _ _ _ _ xr
    exact ⟨rfl,ex.2.1,proj_at true l r head ex.2.2⟩
  | @record a b tag _ _ ha hb =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,y,j,yr,rfl,rfl⟩ := ran
    have ex := ha _ _ _ _ xr
    have ey := hb _ _ _ _ yr
    exact ⟨rfl,ey.2.1.trans ex.2.1,record_at tag ex.2.2 ey.2.2⟩
  | @field a tag _ ha =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,u,field,rfl,rfl⟩ := ran
    have ex := ha _ _ _ _ xr
    exact ⟨rfl,ex.2.1,field_at tag u field ex.2.2⟩
  | @variant a tag _ ha =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,rfl,rfl⟩ := ran
    have ex := ha _ _ _ _ xr
    exact ⟨rfl,ex.2.1,variant_at tag ex.2.2⟩
  | @branch c a b _ _ _ hc ha hb =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨g,i,gr,x,j,xr,y,k,yr,rfl,rfl⟩ := ran
    have eg := hc _ _ _ _ gr
    have ex := ha _ _ _ _ xr
    have ey := hb _ _ _ _ yr
    exact ⟨rfl,ey.2.1.trans (ex.2.1.trans eg.2.1),branch_at eg.2.2 ex.2.2 ey.2.2⟩
  | @app f x _ _ hf hx =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨a,i,ar,b,j,br,c,cr,rfl,rfl⟩ := ran
    have ea := hf _ _ _ _ ar
    have eb := hx _ _ _ _ br
    obtain ⟨d,p,t,r,head,rfl⟩ := code_fixed ea.1 cr
    exact ⟨rfl,eb.2.1.trans ea.2.1,fixed_at d t p r head ea.2.2 eb.2.2⟩
  | @computed a b pu cmp _ _ ha hb =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq,
      pu,cmp,Bool.false_eq_true,ite_false] at ran
    obtain ⟨x,i,xr,y,j,yr,rfl,rfl⟩ := ran
    have ex := ha _ _ _ _ xr
    have ey := hb (.pure x.code.ty :: cs) _ _ _ yr
    exact ⟨rfl,ey.2.1.trans ex.2.1,computed_let_at cmp ex.2.2 ey.2.2⟩
  | @request a op _ ha =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,y,req,rfl,rfl⟩ := ran
    have ex := ha _ _ _ _ xr
    obtain ⟨d,found,rfl⟩ := code_request req
    exact ⟨rfl,ex.2.1,request_at op d found ex.2.2⟩
  | @handler a b c p op _ _ _ ha hb hc =>
    simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,bindings,rest,h,y,j,yr,z,k,zr,rfl,rfl⟩ := ran
    obtain ⟨d,found,allowed,cut,rfl⟩ := code_handler h
    have ex := ha _ _ _ _ xr
    have ey := hb (.pure x.code.ty :: cs) _ _ _ yr
    have ez := hc (.pure (.base .unit) ::
      .pure (.arrow (.var (centerName d.center)) .empty x.code.ty x.code.row) :: cs) _ _ _ zr
    exact ⟨rfl,ez.2.1.trans (ey.2.1.trans ex.2.1),
      handler_at p op d rest found allowed cut ex.2.2 ey.2.2 ez.2.2⟩

end Yulang.I145.C698.Relation
