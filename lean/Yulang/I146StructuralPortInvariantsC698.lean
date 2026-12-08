import Yulang.I146ClosePortSoundC698

/-! The inferred ports really satisfy closure's structural hypotheses.
These facts are about a successful run, not additional inputs to it. -/
namespace Yulang.I146.C698.Shared.Assembly

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter (Table)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.IR (render)
open Yulang.I144.C693.GenericFamily (semantics fromFamily)
open Yulang.I143.C687.Subsumption (typing)

abbrev FirstEnv (env : List (Option (Node n))) := ∀ a, some a ∈ env → FirstOrder a.value

theorem first_cons {env : List (Option (Node n))} {x : Node n}
    (a : FirstOrder x.value) (b : FirstEnv env) : FirstEnv (some x::env) := by
  intro value mem
  rcases List.mem_cons.mp mem with here|old
  · exact Option.some.inj here ▸ a
  · exact b value old

theorem first_skip {env : List (Option (Node n))} (b : FirstEnv env) : FirstEnv (none::env) := by
  intro value mem
  rcases List.mem_cons.mp mem with impossible|old
  · cases impossible
  · exact b value old

theorem literal_field_order {t v : Value n} (o : FirstOrder t) (tag : Nat)
    (h : findField tag t = some v) : FirstOrder v := by
  induction o with
  | record k x r hx hr =>
    by_cases same : tag = k
    · simp [findField,same] at h
      subst v
      exact x
    · apply hr
      simpa [findField,same] using h
  | _ => cases h

theorem added_call_checked {a b q : Node n} {before after : Build n} (old : Domains before)
    (ran : bindCall a b before = some (q,after)) :
    FirstOrder q.value ∧ Domains after := by
  unfold bindCall at ran
  split at ran
  · cases r : render b.effects with
    | none => simp [r] at ran
    | some row =>
      simp only [bind,Option.bind_some,r] at ran
      split at ran
      · rename_i fits
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        refine ⟨.var _,fun c m => ?_⟩
        rcases List.mem_append.mp m with prior|extra
        · exact old c prior
        · obtain rfl := List.mem_singleton.mp extra
          exact fits
      · cases ran
  · cases ran

set_option maxHeartbeats 6000000

theorem compiler_supplies_structural_invariants (table : Table n) (t : Resolved s) (env : List (Option (Node n)))
    (mono : FirstEnv env) (before after : Build n) (q : Node n)
    (ready : Domains before) (ran : compile table env t before = some (q,after)) :
    FirstOrder q.value ∧ Domains after := by
  induction t generalizing env before after q with
  | var k =>
    simp only [compile,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨item,seen,a,r,rfl,rfl⟩ := ran
    subst item
    exact ⟨mono a (List.mem_of_getElem? seen),ready⟩
  | lit b =>
    simp [compile] at ran
    obtain ⟨rfl,rfl⟩ := ran
    exact ⟨.base _,ready⟩
  | emptyRecord =>
    simp [compile] at ran
    obtain ⟨rfl,rfl⟩ := ran
    exact ⟨.empty,ready⟩
  | lam _ _ | boundary _ _ _ => cases ran
  | app a b ha hb =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,xr,y,j,yr,app⟩ := ran
    exact added_call_checked (hb _ mono _ _ _ (ha _ mono _ _ _ ready xr).2 yr).2 app
  | pair a b ha hb =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,y,j,yr,rfl,rfl⟩ := ran
    have A := ha _ mono _ _ _ ready xr
    have B := hb _ mono _ _ _ A.2 yr
    exact ⟨.pair A.1 B.1,B.2⟩
  | fst a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,h,ran⟩ := ran
    have A := ha _ mono _ _ _ ready h
    split at ran
    · rename_i l r shape
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      have v := A.1
      rw [shape] at v
      cases v with
      | pair hl _ => exact ⟨hl,A.2⟩
    · cases ran
  | snd a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,h,ran⟩ := ran
    have A := ha _ mono _ _ _ ready h
    split at ran
    · rename_i l r shape
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      have v := A.1
      rw [shape] at v
      cases v with
      | pair _ hr => exact ⟨hr,A.2⟩
    · cases ran
  | record tag a b ha hb =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,xr,y,j,yr,ran⟩ := ran
    split at ran
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      have A := ha _ mono _ _ _ ready xr
      have B := hb _ mono _ _ _ A.2 yr
      exact ⟨.record tag A.1 B.1,B.2⟩
    · cases ran
  | field tag a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,value,f,rfl,rfl⟩ := ran
    have A := ha _ mono _ _ _ ready xr
    exact ⟨literal_field_order A.1 tag f,A.2⟩
  | variant tag a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,xr,rfl,rfl⟩ := ran
    have A := ha _ mono _ _ _ ready xr
    exact ⟨.variant tag A.1,A.2⟩
  | branch c a b hc ha hb =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨guard,i,gr,ran⟩ := ran
    split at ran
    · simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
      obtain ⟨x,j,xr,y,k,yr,rfl,rfl⟩ := ran
      have G := hc _ mono _ _ _ ready gr
      have A := ha _ mono _ _ _ G.2 xr
      have B := hb _ mono _ _ _ A.2 yr
      exact ⟨.union A.1 B.1,B.2⟩
    · cases ran
  | letE a b ha hb =>
    simp only [compile] at ran
    split at ran
    · cases ran
    · simp only [bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
      obtain ⟨x,i,xr,y,j,yr,rfl,rfl⟩ := ran
      have A := ha _ mono _ _ _ ready xr
      have B := hb _ (first_cons (x := Node.pure x.value) A.1 mono) _ _ _ A.2 yr
      exact ⟨B.1,B.2⟩
  | request op a ha =>
    simp only [compile,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,xr,decl,found,ran⟩ := ran
    split at ran
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      exact ⟨.var _,(ha _ mono _ _ _ ready xr).2⟩
    · cases ran
  | handler perm op a b c ha hb hc =>
    simp only [compile,bind,Option.bind_eq_some_iff] at ran
    obtain ⟨d,found,ran⟩ := ran
    split at ran
    · simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
      obtain ⟨x,i,xr,y,j,yr,z,k,zr,rfl,rfl⟩ := ran
      have A := ha _ mono _ _ _ ready xr
      have B := hb _ (first_cons (x := Node.pure x.value) A.1 mono) _ _ _ A.2 yr
      have C := hc _ (first_cons (.base .unit) (first_skip mono)) _ _ _ B.2 zr
      exact ⟨.union B.1 C.1,C.2⟩
    · cases ran

theorem port_draft_sound (table : Table n) (t : Resolved s) (d : Draft n)
    (made : portDraft table t = some d) (v : Fin n → Common.Ty) (p : Port n → Computation) (fixed : Centers v p) :
    Typing (semantics (fromFamily table) v) [] t.embed (d.code.eval Common.model (Shared.decode s p)) := by
  cases t with
  | lam body =>
    simp only [portDraft,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq] at made
    obtain ⟨q,bs,built,c,cs,rfl⟩ := made
    have data := compiler_supplies_structural_invariants table body [some rootInput]
      (first_cons (.var _) (fun _ no => by cases no)) base bs q (fun _ no => by cases no) built
    exact sound_closed_port_code table body v p fixed q bs built data.1 data.2 c cs
  | _ => cases made

theorem checked_port_branch_sound (table : Table n) (ast : Resolved s) (d : Draft n) (rd : Readback (Port n))
    (made : portDraft table ast = some d) (accept : checked d.allowed d.code = some rd)
    (v : Fin n → Common.Ty) (env : Port n → Computation) (fixed : Centers v env) (out : Computation)
    (inhabits : rd.Up s env out) : Typing (semantics (fromFamily table) v) [] ast.embed out :=
  typing (port_draft_sound table ast d made v env fixed)
    (((checked_contract d.allowed d.code rd accept).2.2 s env out).mp inhabits)

end Yulang.I146.C698.Shared.Assembly
