import Yulang.I146SourceOnlyScalarProfileC700

/-! The syntax profile supplies compiled coverage, rather than
requiring compiler success as a membership premise. No operation
or scope-counter success is assumed for this part of the source. -/
namespace Yulang.I146.C700.Profile

open Core.PresenceGeneration (CompTerm)
open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Value findField)
open Yulang.I146.C698.Shared.Assembly.Ground (Code data)
open Yulang.I145.C696.Readback (typeSlots rowSlots)
open Yulang.I146.C700.BoolLedger (Plan branchCode)
open Yulang.I146.C700.ReadbackTotal
open Yulang.I146.C700.Wide (Gate walk)

def Entries (p : Shape) (c : Code n) : Prop := Matches n p c.ty ∧ CodeClear c

inductive Environments (n : Nat) : List Shape → List (Code n) → Prop
  | nil : Environments n [] []
  | cons : Entries tag val → Environments n env bound →
      Environments n (tag::env) (val::bound)

theorem environment_lookup {env : List Shape} {cs : List (Code n)} (well : Environments n env cs)
    (i : Nat) (view : Shape) (found : env[i]? = some view) :
    ∃ got, cs[i]? = some got ∧ Entries view got := by
  induction well generalizing i with
  | nil => cases i <;> cases found
  | cons h t rec =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj found
      exact ⟨_,rfl,h⟩
    | succ k =>
      obtain ⟨got,r,f⟩ := rec k found
      exact ⟨got,r,f⟩

theorem pair_matches {p q : Shape} {v : Value n} (h : Matches n (.pair p q) v) :
    ∃ x y, v = .pair x y ∧ Matches n p x ∧ Matches n q y := by
  cases h with
  | pair l r => exact ⟨_,_,rfl,l,r⟩

theorem find_field_clear (t : Value n) (field : Nat) (f : Value n) (clear : NamesClear (typeSlots t))
    (ran : findField field t = some f) : NamesClear (typeSlots f) := by
  induction t with
  | record tag l r hl hr =>
    by_cases same : field = tag
    · simp [findField,same] at ran
      subst f
      exact clear_left clear
    · simp [findField,same] at ran
      exact hr (clear_right clear) ran
  | _ => cases ran

theorem layout_gives_walk (gate : Gate n) (table : Declarations Empty) (t : Resolved s)
    (env : List Shape) (Γ : List (Code n)) (k : Nat) (sketch : Sketch)
    (lexical : Environments n env Γ) (lays : layout env t = some sketch) :
    ∃ ran : Plan n, walk gate table Γ t k = some (ran,k) ∧
      Entries sketch.shape ran.code ∧ ran.bool = sketch.requiresBool := by
  induction t generalizing env Γ sketch with
  | var j =>
    obtain ⟨view,found,rfl⟩ := Option.map_eq_some_iff.mp lays
    obtain ⟨got,r,matched⟩ := environment_lookup lexical j view found
    exact ⟨⟨got,false⟩,by simp [walk,Yulang.I146.C698.Shared.Assembly.Ground.compile,r],matched,rfl⟩
  | lit b =>
    obtain rfl := Option.some.inj lays.symm
    exact ⟨_,rfl,⟨.literal b,clear_pure clear_nil⟩,rfl⟩
  | emptyRecord =>
    obtain rfl := Option.some.inj lays.symm
    exact ⟨_,rfl,⟨.empty,clear_pure clear_nil⟩,rfl⟩
  | pair a b ha hb =>
    simp only [layout,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at lays
    obtain ⟨l,A,r,B,rfl⟩ := lays
    obtain ⟨x,L,xOK,xb⟩ := ha _ _ _ lexical A
    obtain ⟨y,R,yOK,yb⟩ := hb _ _ _ lexical B
    exact ⟨x.both y (data .pair x.code y.code),by simp [walk,L,R],
      ⟨.pair xOK.1 yOK.1,clear_append xOK.2.1 yOK.2.1,clear_joined xOK.2.2 yOK.2.2⟩,by simp [Plan.both,xb,yb]⟩
  | fst a ha =>
    simp only [layout,bind,Option.bind_eq_some_iff] at lays
    obtain ⟨l,A,rest⟩ := lays
    split at rest
    · rename_i left right pair
      obtain rfl := Option.some.inj rest.symm
      obtain ⟨x,L,xOK,xb⟩ := ha _ _ _ lexical A
      have M := xOK.1
      rw [pair] at M
      obtain ⟨p,q,ty,hp,hq⟩ := pair_matches M
      have base := xOK.2.1
      rw [ty] at base
      exact ⟨x.withCode ⟨p,x.code.row⟩,by simp [walk,L,ty],
        ⟨hp,clear_left base,xOK.2.2⟩,xb⟩
    · cases rest
  | snd a ha =>
    simp only [layout,bind,Option.bind_eq_some_iff] at lays
    obtain ⟨l,A,rest⟩ := lays
    split at rest
    · rename_i left right pair
      obtain rfl := Option.some.inj rest.symm
      obtain ⟨x,L,xOK,xb⟩ := ha _ _ _ lexical A
      have M := xOK.1
      rw [pair] at M
      obtain ⟨p,q,ty,hp,hq⟩ := pair_matches M
      have base := xOK.2.1
      rw [ty] at base
      exact ⟨x.withCode ⟨q,x.code.row⟩,by simp [walk,L,ty],
        ⟨hq,clear_right base,xOK.2.2⟩,xb⟩
    · cases rest
  | record tag a b ha hb =>
    simp only [layout,bind,Option.bind_eq_some_iff] at lays
    obtain ⟨l,A,r,B,rest⟩ := lays
    split at rest
    · rename_i width
      obtain rfl := Option.some.inj rest.symm
      obtain ⟨x,L,xOK,xb⟩ := ha _ _ _ lexical A
      obtain ⟨y,R,yOK,yb⟩ := hb _ _ _ lexical B
      have W := width_matches yOK.1 width
      exact ⟨x.both y (data (.record tag) x.code y.code),by simp [walk,L,R,W],
        ⟨.record tag xOK.1 yOK.1,clear_append xOK.2.1 yOK.2.1,clear_joined xOK.2.2 yOK.2.2⟩,
        by simp [Plan.both,xb,yb]⟩
    · cases rest
  | field tag a ha =>
    simp only [layout,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at lays
    obtain ⟨v,A,field,F,rfl⟩ := lays
    obtain ⟨x,L,xOK,xb⟩ := ha _ _ _ lexical A
    obtain ⟨ty,act,h⟩ := field_matches xOK.1 tag F
    exact ⟨x.withCode ⟨ty,x.code.row⟩,by simp [walk,L,act],
      ⟨h,find_field_clear _ _ _ xOK.2.1 act,xOK.2.2⟩,xb⟩
  | variant tag a ha =>
    simp only [layout,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at lays
    obtain ⟨v,A,rfl⟩ := lays
    obtain ⟨x,L,xOK,xb⟩ := ha _ _ _ lexical A
    exact ⟨x.withCode ⟨.variant tag x.code.ty,x.code.row⟩,by simp [walk,L],
      ⟨.variant tag xOK.1,xOK.2.1,xOK.2.2⟩,xb⟩
  | branch g a b hg ha hb =>
    simp only [layout,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at lays
    obtain ⟨t,G,needed,T,l,A,r,B,rfl⟩ := lays
    obtain ⟨c,C,cOK,cb⟩ := hg _ _ _ lexical G
    obtain ⟨x,L,xOK,xb⟩ := ha _ _ _ lexical A
    obtain ⟨y,R,yOK,yb⟩ := hb _ _ _ lexical B
    have test := test_matches cOK.1 needed T
    refine ⟨⟨branchCode c.code x.code y.code,((c.bool || needed) || x.bool) || y.bool⟩,
      by simp [walk,C,L,R,test],?_,by simp [cb,xb,yb]⟩
    exact ⟨.hidden (existing_merged (matches_existing xOK.1) (matches_existing yOK.1)),
      clear_merged xOK.2.1 yOK.2.1,clear_joined cOK.2.2 (clear_joined xOK.2.2 yOK.2.2)⟩
  | letE a b ha hb =>
    simp only [layout] at lays
    split at lays
    · cases lays
    · rename_i notValue
      simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at lays
      obtain ⟨l,A,r,B,rfl⟩ := lays
      obtain ⟨x,L,xOK,xb⟩ := ha _ _ _ lexical A
      have bound : Entries l.shape (.pure x.code.ty) := ⟨xOK.1,clear_pure xOK.2.1⟩
      obtain ⟨y,R,yOK,yb⟩ := hb _ _ _ (.cons bound lexical) B
      exact ⟨x.both y ⟨y.code.ty,Yulang.I146.C698.Shared.Assembly.Ground.joined x.code.row y.code.row⟩,
        by simp [walk,notValue,L,R],⟨yOK.1,yOK.2.1,clear_joined xOK.2.2 yOK.2.2⟩,
        by simp [Plan.both,xb,yb]⟩
  | _ => cases lays

end Yulang.I146.C700.Profile
