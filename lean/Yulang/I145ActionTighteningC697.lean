import Yulang.I145ActionScopeGateC697

/-! Soundness of the compositional immediate-arity check. Every typing of a
checked action can be tightened to the *same value type* with a subrow
entirely from the source scope. This does not claim the wider typing is
absent or that effect scopes apply to arbitrary abstract callback rows. -/
namespace Yulang.I145.C697.ActionScope

open Yulang.I141.C675 (Resolved)
open CommonEffectRecursiveSource (Binding BindingTyping Typing SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Common CommonSignedRows
open Tail (fixedArity)
open Yulang.I143.C679.LetEta (pure)
open Yulang.I144.C690

def covered (s : Nat) : Binding t → Prop
  | .mono c => fixedArity s c.2
  | .poly _ _ => True
  | .signature _ instantiate => ∀ v, fixedArity s (instantiate v).2

def envOK (s : Nat) (flags : List Bool) (Γ : List (Binding t)) : Prop :=
  ∀ (j : Nat) (b : Binding t), flags[j]?.getD false = true → Γ[j]? = some b → covered s b

theorem fixedEmpty (s : Nat) : fixedArity s rowEmpty := fun _ impossible => impossible.elim

theorem fixedJoin {s : Nat} {r q : Row} (hr : fixedArity s r) (hq : fixedArity s q) :
    fixedArity s (rowJoin r q) := fun i h => h.elim (hr i) (hq i)

theorem fixedHead (s d : Nat) : fixedArity s ((commonAlgebra s).head d) :=
  embedRow_coordinate_length _

theorem fixedHeads (s : Nat) (ids : List Nat) :
    fixedArity s (RowInference.keysRow (commonAlgebra s) ids) := by
  induction ids with
  | nil => exact fixedEmpty s
  | cons a as ih => exact fixedJoin (fixedHead s a) ih

theorem extendOK {s : Nat} {Γ : List (Binding t)} {flags : List Bool} (h : envOK s flags Γ)
    (b : Binding t) (scope : covered s b) : envOK s (true :: flags) (b :: Γ) := by
  intro j d seen found
  cases j with
  | zero => exact (Option.some.inj found) ▸ scope
  | succ j => exact h j d seen found

def Narrow (S : List SemanticSignature) (Γ : List (Binding s)) (e : CommonEffectRecursiveSource.Expr s)
    (out : Computation) : Prop :=
  ∃ r, fixedArity s r ∧ rowLe r out.2 ∧ Typing S Γ e (out.1,r)

theorem narrow_var {S : List SemanticSignature} {Γ : List (Binding s)}
    {b : Binding s} {out : Computation} (j : Nat)
    (found : Γ[j]? = some b) (shape : covered s b) (h : BindingTyping S b out) :
    Narrow S Γ (.var j) out := by
  cases h with
  | mono bound => exact ⟨_,shape,bound.2,.var found (.mono ⟨bound.1,rowLe_refl _⟩)⟩
  | poly v w => exact ⟨rowEmpty,fixedEmpty s,w,.var found (.poly v (rowLe_refl _))⟩
  | signature bound =>
    exact ⟨_,shape _,bound.2,.var found (.signature ⟨bound.1,rowLe_refl _⟩)⟩

theorem join_down {a b r q : Row} (ha : rowLe a r) (hb : rowLe b q) :
    rowLe (rowJoin a b) (rowJoin r q) :=
  fun i h => h.imp (ha i) (hb i)

theorem tighten (S : List SemanticSignature) (t : Resolved s)
    (flags : List Bool) (Γ : List (Binding s)) (out : Computation)
    (env : envOK s flags Γ) (bound : bounded flags t = true)
    (typed : Typing S Γ t.embed out) :
    Narrow S Γ t.embed out := by
  induction t generalizing flags Γ out with
  | var j =>
    cases typed with
    | var hit typing => exact narrow_var j hit (env j _ bound hit) typing
  | lit b =>
    cases typed with
    | lit h => exact ⟨rowEmpty,fixedEmpty s,h.2,.lit ⟨h.1,rowLe_refl _⟩⟩
  | emptyRecord =>
    cases typed with
    | emptyRecord h => exact ⟨rowEmpty,fixedEmpty s,h.2,.emptyRecord ⟨h.1,rowLe_refl _⟩⟩
  | lam a ih =>
    cases typed with
    | lam body next => exact ⟨rowEmpty,fixedEmpty s,next.2,.lam body ⟨next.1,rowLe_refl _⟩⟩
  | app | boundary => cases bound
  | handler perm op a ret arm ha hr ho =>
    classical
    have aAndParts := Bool.and_eq_true_iff.mp bound
    have ar := Bool.and_eq_true_iff.mp aAndParts.1
    obtain ⟨sig,found,permits,x,y,action,returned,arms⟩ :=
      (Typing.handler_iff S Γ perm op a.embed ret.embed arm.embed out).mp typed
    obtain ⟨r,rk,rl,rt⟩ := ha flags Γ x env ar.1 action
    let x' : Computation := (x.1,r)
    have compare : Comp.le Common.model x' x := ⟨Common.subtype_refl _,rl⟩
    have ext := extendOK env (.mono (pure x.1)) (fixedEmpty s)
    obtain ⟨q,qk,ql,qt⟩ := hr _ _ y ext ar.2 returned
    have witness (locals : Fin sig.locals → Common.Ty) :
        ∃ z : Computation, (Typing S (HandlerComposition.operation Γ sig locals x') arm.embed z) ∧
          fixedArity s z.2 ∧ Common.Subtype (.union y.1 z.1) out.1 ∧
          rowLe (rowJoin (commonResidual [sig.key] r) (rowJoin q z.2)) out.2 := by
      obtain ⟨aOut,original,value,rows⟩ := arms locals
      have envA := extendOK env (.mono (pure (Comp.arrow Common.model (pure (sig.output locals)) x')))
        (fixedEmpty s)
      have envB := extendOK envA (.mono (pure (sig.input locals))) (fixedEmpty s)
      have next := CaptureTransport.typing_refines original
        (HandlerComposition.operation_transport Γ sig locals x' x compare)
      obtain ⟨e,ek,el,et⟩ := ho _ _ aOut envB aAndParts.2 next
      refine ⟨(aOut.1,e),et,ek,value,?_⟩
      exact rowLe_trans (join_down (HandlerComposition.residual_mono _ _ _ rl) (join_down ql el)) rows
    let picked := fun l => Classical.choose (witness l)
    have spec (l : Fin sig.locals → Common.Ty) := Classical.choose_spec (witness l)
    let rArm : Row := fun p => ∃ l, (picked l).2 p
    let combo := rowJoin (commonResidual [sig.key] r) (rowJoin q rArm)
    have chosenArity : fixedArity s rArm := by
      rintro p ⟨locals,seen⟩
      exact (spec locals).2.1 p seen
    have fixedCombo : fixedArity s combo :=
      fixedJoin (fun p h => rk p h.1) (fixedJoin qk chosenArity)
    have below : rowLe combo out.2 := by
      intro p seen
      let l := fun (_ : Fin sig.locals) => (.bottom : Common.Ty)
      rcases seen with residual | retRow | ⟨locals,actRow⟩
      · exact (spec l).2.2.2 p (.inl residual)
      · exact (spec l).2.2.2 p (.inr (.inl retRow))
      · exact (spec locals).2.2.2 p (.inr (.inr actRow))
    refine ⟨combo,fixedCombo,below,?_⟩
    apply (Typing.handler_iff S Γ perm op a.embed ret.embed arm.embed _).mpr
    refine ⟨sig,found,permits,x',(y.1,q),rt,qt,?_⟩
    intro locals
    refine ⟨picked locals,(spec locals).1,(spec locals).2.2.1,?_⟩
    intro p effect
    exact effect.imp id (fun rest => rest.imp id (fun h => ⟨locals,h⟩))

  | fst a ih =>
    cases typed with
    | fst before next =>
      obtain ⟨r,rank,below,first⟩ := ih flags Γ _ env bound before
      exact ⟨r,rank,rowLe_trans below next.2,.fst first ⟨next.1,rowLe_refl _⟩⟩
  | snd a ih =>
    cases typed with
    | snd before next =>
      obtain ⟨r,rank,below,first⟩ := ih flags Γ _ env bound before
      exact ⟨r,rank,rowLe_trans below next.2,.snd first ⟨next.1,rowLe_refl _⟩⟩
  | field tag a ih =>
    cases typed with
    | field before next =>
      obtain ⟨r,rank,below,first⟩ := ih flags Γ _ env bound before
      exact ⟨r,rank,rowLe_trans below next.2,.field first ⟨next.1,rowLe_refl _⟩⟩
  | variant tag a ih =>
    cases typed with
    | variant before next =>
      obtain ⟨r,rank,below,first⟩ := ih flags Γ _ env bound before
      exact ⟨r,rank,rowLe_trans below next.2,.variant first ⟨next.1,rowLe_refl _⟩⟩
  | pair a b ha hb =>
    have h := Bool.and_eq_true_iff.mp bound
    cases typed with
    | pair left right wider =>
      obtain ⟨r,rk,rl,re⟩ := ha flags Γ _ env h.1 left
      obtain ⟨q,qk,ql,qe⟩ := hb flags Γ _ env h.2 right
      exact ⟨rowJoin r q,fixedJoin rk qk,rowLe_trans (join_down rl ql) wider.2,
        .pair re qe ⟨wider.1,rowLe_refl _⟩⟩
  | record tag a b ha hb =>
    have h := Bool.and_eq_true_iff.mp bound
    cases typed with
    | record left right width wider =>
      obtain ⟨r,rk,rl,re⟩ := ha flags Γ _ env h.1 left
      obtain ⟨q,qk,ql,qe⟩ := hb flags Γ _ env h.2 right
      exact ⟨rowJoin r q,fixedJoin rk qk,rowLe_trans (join_down rl ql) wider.2,
        .record re qe width ⟨wider.1,rowLe_refl _⟩⟩
  | branch condition yes no hc hy hn =>
    have h := Bool.and_eq_true_iff.mp bound
    have g := Bool.and_eq_true_iff.mp h.1
    cases typed with
    | branch guard left right wider =>
      obtain ⟨a,ka,la,ta⟩ := hc flags Γ _ env g.1 guard
      obtain ⟨b,kb,lb,tb⟩ := hy flags Γ _ env g.2 left
      obtain ⟨c,kc,lc,tc⟩ := hn flags Γ _ env h.2 right
      exact ⟨rowJoin a (rowJoin b c),fixedJoin ka (fixedJoin kb kc),
        rowLe_trans (join_down la (join_down lb lc)) wider.2,
        .branch ta tb tc ⟨wider.1,rowLe_refl _⟩⟩
  | letE rhs body hR hB =>
    have h := Bool.and_eq_true_iff.mp bound
    cases typed with
    | letValue value before rest =>
      have e := extendOK env (.poly rhs.embed Γ) trivial
      obtain ⟨q,qk,ql,qe⟩ := hB _ _ _ e h.2 rest
      exact ⟨q,qk,ql,.letValue value before qe⟩
    | letComputed before rest wider =>
      rename_i aa bb
      obtain ⟨r,rk,rl,re⟩ := hR flags Γ _ env h.1 before
      have e := extendOK env (.mono (pure aa.1)) (fixedEmpty s)
      obtain ⟨q,qk,ql,qe⟩ := hB _ _ _ e h.2 rest
      exact ⟨rowJoin r q,fixedJoin rk qk,rowLe_trans (join_down rl ql) wider.2,
        .letComputed re qe ⟨wider.1,rowLe_refl _⟩⟩
  | request op a ih =>
    cases typed with
    | request hit before val upper =>
      rename_i oldEff d theta
      obtain ⟨r,rk,rl,re⟩ := ih flags Γ _ env bound before
      let dRow := rowJoin ((commonAlgebra s).head d.key) (RowInference.keysRow (commonAlgebra s) d.extra)
      exact ⟨rowJoin r dRow,fixedJoin rk (fixedJoin (fixedHead _ _) (fixedHeads _ _)),
        rowLe_trans (join_down rl (rowLe_refl _)) upper,.request (locals := theta) hit re val (rowLe_refl _)⟩

theorem context_ok (i : Yulang.I142.C677.Input s) :
    envOK s (i.context.map (fun _ => true)) (Yulang.I142.C677.declaredContext i) := by
  intro j b _ hit
  unfold Yulang.I142.C677.declaredContext at hit
  rw [List.getElem?_map] at hit
  obtain ⟨x,_,same⟩ := Option.map_eq_some_iff.mp hit
  obtain rfl := same
  exact fixedHeads s x.immediate

end Yulang.I145.C697.ActionScope
