import Yulang.I143LetEta679

/-! Substitution through a checked pair/projection spine, for a bound
value known to have a pure least type. The source check only accepts
a pair of the handler's two monomorphic binders. It never inlines an
effectful bound action or a polymorphic bound use. Other references retain
their original lexical binding, including a captured effectful computation. -/
namespace Yulang.I143.C679.PurePairLet

open CommonEffectRecursiveSource (Expr Binding Typing BindingTyping SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (pure comp_trans comp_refl widen)

variable {s : Nat}

inductive Uses where
  | bound
  | captured (index : Nat)
  | pair (a b : Uses)
  | fst (a : Uses)
  | snd (a : Uses)

def Uses.fill (x : Expr s) (index : Nat → Nat) : Uses → Expr s
  | .bound => x
  | .captured n => .var (index n)
  | .pair a b => .pair (a.fill x index) (b.fill x index)
  | .fst a => .fst (a.fill x index)
  | .snd a => .snd (a.fill x index)

theorem Uses.mapTyping (u : Uses) (sig : List SemanticSignature) (Γ Δ : List (Binding s))
    (x y : Expr s) (a b : Nat → Nat)
    (convert : ∀ c : Computation, Typing sig Γ x c → Typing sig Δ y c)
    (captures : ∀ n c, Typing sig Γ (.var (a n)) c → Typing sig Δ (.var (b n)) c)
    (out : Computation) :
    Typing sig Γ (u.fill x a) out → Typing sig Δ (u.fill y b) out := by
  induction u generalizing out with
  | bound => exact convert out
  | captured n => exact captures n out
  | pair a b ha hb =>
    intro h
    obtain ⟨c,d,hc,hd,up⟩ := (Typing.pair_iff _ _ _ _ _).mp h
    exact .pair (ha _ hc) (hb _ hd) up
  | fst a ha =>
    intro h
    obtain ⟨c,d,r,hc,up⟩ := (Typing.fst_iff _ _ _ _).mp h
    exact .fst (ha (Common.pair c d,r) hc) up
  | snd a ha =>
    intro h
    obtain ⟨c,d,r,hc,up⟩ := (Typing.snd_iff _ _ _ _).mp h
    exact .snd (ha (Common.pair c d,r) hc) up

theorem mono_var {sig : List SemanticSignature} {Γ : List (Binding s)} {i : Nat}
    {v out : Computation} (located : Γ[i]? = some (.mono v)) :
    Typing sig Γ (.var i) out ↔ Comp.le Common.model v out := by
  rw [Typing.var_iff]
  constructor
  · rintro ⟨b,h,t⟩
    rw [located] at h
    obtain rfl := Option.some.inj h
    exact (BindingTyping.mono_iff _ _ _).mp t
  · intro le
    exact ⟨.mono v,located,.mono le⟩

theorem pure_pair_least (sig : List SemanticSignature) (Γ : List (Binding s))
    (i j : Nat) (t u : Common.Ty)
    (left : Γ[i]? = some (.mono (pure t))) (right : Γ[j]? = some (.mono (pure u))) (out : Computation) :
    Typing sig Γ (.pair (.var i) (.var j)) out ↔
      Comp.le Common.model (pure (Common.pair t u)) out := by
  constructor
  · intro h
    obtain ⟨a,b,ha,hb,up⟩ := (Typing.pair_iff _ _ _ _ _).mp h
    refine ⟨Common.subtype_trans ((Common.common_pair_iff _ _ _ _).mpr
      ⟨((mono_var left).mp ha).1,((mono_var right).mp hb).1⟩) up.1,Common.rowEmpty_le _⟩
  · intro up
    exact .pair (.var left (.mono (comp_refl _))) (.var right (.mono (comp_refl _)))
      ⟨up.1,fun o ho => False.elim (ho.elim id id)⟩

theorem captured_var (sig : List SemanticSignature) (Γ : List (Binding s))
    (new : Binding s) (idx : Nat) (out : Computation) :
    Typing sig (new :: Γ) (.var idx.succ) out ↔ Typing sig Γ (.var idx) out := by
  simp only [Typing.var_iff]
  rfl

/-- The polymorphic branch does not gain any typings when every use has
the same pure least computation. The monomorphic branch may have chosen
larger rows; we only weaken after the actual pure substitutions. -/
theorem inline_exact (sig : List SemanticSignature) (Γ : List (Binding s))
    (v : Expr s) (t : Common.Ty)
    (least : ∀ out, Typing sig Γ v out ↔ Comp.le Common.model (pure t) out)
    (uses : Uses) (out : Computation) :
    Typing sig Γ (.letE v (uses.fill (.var 0) Nat.succ)) out ↔ Typing sig Γ (uses.fill v id) out := by
  constructor
  · intro h
    cases h with
    | letValue _ _ body =>
      apply uses.mapTyping _ _ _ _ _ _ _ ?_ (fun n c => (captured_var _ _ _ n c).mp) _ body
      intro c hv
      obtain ⟨b,found,typed⟩ := (Typing.var_iff _ _ _ _).mp hv
      have same : b = .poly v Γ := (Option.some.inj found).symm
      subst b
      exact widen ((BindingTyping.poly_iff _ _ _ _).mp typed).1
        ⟨Common.subtype_refl _,Common.rowEmpty_le _⟩
    | letComputed hv body upper =>
      apply widen (uses.mapTyping _ _ _ _ _ _ _ ?_ (fun n c => (captured_var _ _ _ n c).mp) _ body) ⟨upper.1,?_⟩
      · intro c ht
        have below := (mono_var rfl).mp ht
        exact (least c).mpr
          ⟨Common.subtype_trans ((least _).mp hv).1 below.1,Common.rowEmpty_le _⟩
      · intro o ho
        exact upper.2 o (Or.inr ho)
  · intro h
    refine .letComputed (a := pure t) (b := out) ((least _).mpr (comp_refl _))
      (uses.mapTyping _ _ _ _ _ _ _ ?_ (fun n c => (captured_var _ _ _ n c).mpr) _ h) ?_
    · intro c ht
      exact .var rfl (.mono ((least c).mp ht))
    · exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim id⟩

open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)

def decode : Resolved s → Option Uses
  | .var 0 => some .bound
  | .var (n + 1) => some (.captured n)
  | .pair a b => (decode a).bind fun u => (decode b).map (.pair u)
  | .fst a => (decode a).map Uses.fst
  | .snd a => (decode a).map Uses.snd
  | _ => none

def Uses.rebuild (v : Resolved s) (index : Nat → Nat) : Uses → Resolved s
  | .bound => v
  | .captured n => .var (index n)
  | .pair a b => .pair (a.rebuild v index) (b.rebuild v index)
  | .fst a => .fst (a.rebuild v index)
  | .snd a => .snd (a.rebuild v index)

theorem decode_exact (body : Resolved s) (u : Uses) (h : decode body = some u) :
    u.rebuild (.var 0) Nat.succ = body := by
  induction body generalizing u
  case var n => cases n <;> cases h <;> rfl
  case pair a b ha hb =>
    simp only [decode,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    simp only [Uses.rebuild,ha _ hx,hb _ hy]
  case fst a ha =>
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Uses.rebuild,ha _ hu]
  case snd a ha =>
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Uses.rebuild,ha _ hu]
  all_goals contradiction

theorem Uses.embed_rebuild (u : Uses) (x : Resolved s) (index : Nat → Nat) :
    (u.rebuild x index).embed = u.fill x.embed index := by
  induction u <;> simp_all [Uses.rebuild,Uses.fill,Resolved.embed]

def arm : Resolved s → Option (Resolved s)
  | .letE (.pair (.var 0) (.var 1)) body =>
    (decode body).map (fun u => u.rebuild (.pair (.var 0) (.var 1)) id)
  | _ => none

theorem arm_exact (body result : Resolved s) (h : arm body = some result)
    (sig : List SemanticSignature) (Γ : List (Binding s)) (t u : Common.Ty)
    (out : Computation) :
    Typing sig (.mono (pure t) :: .mono (pure u) :: Γ) result.embed out ↔
      Typing sig (.mono (pure t) :: .mono (pure u) :: Γ) body.embed out := by
  unfold arm at h
  split at h
  next use =>
    obtain ⟨u',hu,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [← decode_exact use u' hu]; simp only [Resolved.embed,Uses.embed_rebuild]
    exact (inline_exact sig _ _ (Common.pair t u)
      (fun c => pure_pair_least sig _ 0 1 t u rfl rfl c) u' out).symm
  next => contradiction

def input (i : Input s) : Input s :=
  match i with
  | ⟨d,e,.handler allowed op action ret body⟩ =>
    match arm body with
    | none => i
    | some candidate => ⟨d,e,.handler allowed op action ret candidate⟩
  | _ => i

def eligible (i : Input s) : Bool :=
  match i.body with
  | .handler _ _ _ _ body => (arm body).isSome
  | _ => false

theorem input_admissible (i : Input s) : (input i).Admissible ↔ i.Admissible := by
  unfold input
  split
  · split <;> rfl
  · rfl

theorem input_exact (i : Input s) (out : Computation) : Declarative (input i) out ↔ Declarative i out := by
  unfold input
  split
  next d e allowed op action ret body =>
    split
    · rfl
    · rename_i candidate h
      simp only [Declarative,Resolved.embed,Typing.handler_iff]
      constructor <;>
        rintro ⟨signature,found,permitted,actual,returned,ht,hr,arms⟩ <;>
        refine ⟨signature,found,permitted,actual,returned,ht,hr,?_⟩
      · intro ls
        obtain ⟨val,step,sub,row⟩ := arms ls
        exact ⟨val,(arm_exact body candidate h _ _ _ _ _).mp step,sub,row⟩
      · intro ls
        obtain ⟨val,step,sub,row⟩ := arms ls
        exact ⟨val,(arm_exact body candidate h _ _ _ _ _).mpr step,sub,row⟩
  next => rfl

end Yulang.I143.C679.PurePairLet
