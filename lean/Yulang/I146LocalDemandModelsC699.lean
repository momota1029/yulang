import Yulang.I146LocalDemandSyntaxC699

/-! The executable local-arrow closure preserves all its models, not
only satisfiability. The closed code may continue to read the old formal
in any row position, including inside nested arrows. -/
namespace Yulang.I146.C699.Local

open Core.PresenceGeneration (Comp CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Value Call CallArrows conjunction finite_local_call_saturation)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C698.Shared.Assembly.Higher (demand)
open Yulang.I145.C696.Readback (codeSlots code_eval_agrees)
open Yulang.I145.C697.Arrow (fnValue)
open Yulang.I145.C697.Clamp (row_agrees)

theorem eval_ignores_value [DecidableEq α] (x : α) (t : TyTerm α)
    (no : absentFromValue x t = true) (a b : α → Computation)
    (values : ∀ j, j ≠ x → (a j).1 = (b j).1)
    (rows : ∀ j, (a j).2 = (b j).2) :
    t.eval Common.model a = t.eval Common.model b := by
  induction t with
  | var j =>
    have m : j ≠ x := by simpa [absentFromValue] using no
    exact values j m
  | base _ | bottom | top | emptyRecord | exactEmpty => rfl
  | union l r il ir | inter l r il ir | pair l r il ir =>
    obtain ⟨nl,nr⟩ := Bool.and_eq_true_iff.mp no
    simp only [TyTerm.eval,il nl,ir nr]
  | record k l r il ir | recordDefault k l r il ir =>
    obtain ⟨nl,nr⟩ := Bool.and_eq_true_iff.mp no
    simp only [TyTerm.eval,il nl,ir nr]
  | variant l t it | required l t it =>
    exact congrArg _ (it no)
  | arrow l e r f il ir =>
    obtain ⟨nl,nr⟩ := Bool.and_eq_true_iff.mp no
    simp only [TyTerm.eval,il nl,ir nr,row_agrees a b rows e,row_agrees a b rows f]

def plug (ρ : Port n → Computation) (j : Nat) (c : Computation) : Port n → Computation
  | .site k => if k = j then c else ρ (.site k)
  | z => ρ z

@[simp] theorem plug_at (ρ : Port n → Computation) (j : Nat) (c : Computation) :
    plug ρ j c (.site j) = c := by simp [plug]

theorem plug_else (ρ : Port n → Computation) (j : Nat) (c : Computation) (k : Port n) (h : k ≠ .site j) :
    plug ρ j c k = ρ k := by
  cases k <;> simp_all [plug]

theorem plug_name_else (s : Nat) (ρ : Port n → Computation) (j : Nat) (c : Computation)
    (k : Name (Port n)) (h : k ≠ .param (.site j)) :
    decode s (plug ρ j c) k = decode s ρ k := by
  cases k with
  | operation _ | visible _ => rfl
  | param p =>
    exact plug_else ρ j c p (fun e => h (congrArg Name.param e))

theorem independent_input (s : Nat) (ρ : Port n → Computation) (j : Nat) (c : Computation)
    (x : Code n) (no : Name.param (Port.site j) ∉ codeSlots x) :
    x.eval Common.model (decode s (plug ρ j c)) = x.eval Common.model (decode s ρ) :=
  code_eval_agrees x _ _ fun k mem => plug_name_else s ρ j c k (fun eq => no (eq ▸ mem))

theorem stable_output (s : Nat) (ρ : Port n → Computation) (j : Nat) (x y : Computation)
    (body : Code n) (no : absentFromValue (.param (.site j)) body.ty = true)
    (row : x.2 = y.2) :
    body.eval Common.model (decode s (plug ρ j x)) =
      body.eval Common.model (decode s (plug ρ j y)) := by
  have values k (diff : k ≠ .param (.site j)) :
      (decode s (plug ρ j x) k).1 = (decode s (plug ρ j y) k).1 := by
    rw [plug_name_else s ρ j x k diff,plug_name_else s ρ j y k diff]
  have rows k : (decode s (plug ρ j x) k).2 = (decode s (plug ρ j y) k).2 := by
    by_cases eq : k = .param (.site j)
    · subst k
      change (plug ρ j x (.site j)).2 = (plug ρ j y (.site j)).2
      rw [plug_at,plug_at,row]
    · rw [plug_name_else s ρ j x k eq,plug_name_else s ρ j y k eq]
  exact Prod.ext (eval_ignores_value _ _ no _ _ values rows) (row_agrees _ _ rows _)

def callPair (s : Nat) (ρ : Port n → Computation) (call : Call n) : Computation × Computation :=
  (call.input.eval Common.model (decode s ρ),ρ (.site call.site))

theorem stable_call_pair (s : Nat) (ρ : Port n → Computation) (j : Nat) (x : Computation)
    (call : Call n) (valid : Name.param (Port.site j) ∉ codeSlots call.input ∧ call.site ≠ j) :
    callPair s (plug ρ j x) call = callPair s ρ call := by
  unfold callPair
  rw [independent_input s ρ j x call.input valid.1,plug_else ρ j x _
    (fun same => valid.2 (Port.site.inj same))]

theorem demand_eval (s : Nat) (ρ : Port n → Computation) (ls : List (Call n)) :
    (finMeet ls).eval Common.model (decode s ρ) = conjunction (CallArrows (ls.map (callPair s ρ))) := by
  induction ls with
  | nil => rfl
  | cons t ts ih =>
    change CommonSyntax.Layer.inter (Comp.arrow Common.model (callPair s ρ t).1 (callPair s ρ t).2)
      ((finMeet ts).eval Common.model (decode s ρ)) =
      CommonSyntax.Layer.inter (Comp.arrow Common.model (callPair s ρ t).1 (callPair s ρ t).2)
      (conjunction (CallArrows (ts.map (callPair s ρ))))
    exact congrArg _ ih

open Common (rowEmpty)

def Fits (s : Nat) (ρ : Port n → Computation) (x : Computation) (cs : List (Call n)) : Prop :=
  ∀ call ∈ cs, Common.Subtype x.1 (Comp.arrow Common.model (callPair s ρ call).1 (callPair s ρ call).2)

theorem fits_map (s : Nat) (ρ : Port n → Computation) (x : Computation) (cs : List (Call n)) :
    Fits s ρ x cs ↔ ∀ t ∈ CallArrows (cs.map (callPair s ρ)), Common.Subtype x.1 t := by
  constructor
  · intro h t m
    change t ∈ (cs.map (callPair s ρ)).map (fun c => Comp.arrow Common.model c.1 c.2) at m
    obtain ⟨c,hc,e⟩ := List.mem_map.mp m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
    rw [← e]
    exact h q hq
  · intro h q m
    exact h _ (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨q,m,rfl⟩,rfl⟩)

theorem fits_local_independent (s : Nat) (ρ : Port n → Computation) (j : Nat) (x : Computation)
    (cs : List (Call n)) (valid : noDemandMentions j cs = true) :
    Fits s (plug ρ j x) x cs ↔ Fits s ρ x cs := by
  unfold Fits
  exact forall_congr' fun c => forall_congr' fun mem => by
    rw [stable_call_pair s ρ j x c ((noDemandMentions_iff j cs).mp valid c mem)]

def BeforeLocal (s : Nat) (ρ : Port n → Computation) (j : Nat)
    (cs : List (Call n)) (body : Code n) (out : Computation) : Prop :=
  ∃ x, Fits s (plug ρ j x) x cs ∧ Comp.le Common.model
    (fnValue x (body.eval Common.model (decode s (plug ρ j x))) rowEmpty) out

def AfterLocal (s : Nat) (ρ : Port n → Computation) (j : Nat)
    (code : Code n) (out : Computation) : Prop :=
  ∃ x, Comp.le Common.model (code.eval Common.model (decode s (plug ρ j x))) out

theorem local_arrow_exact (s : Nat) (ρ : Port n → Computation) (j : Nat)
    (cs : List (Call n)) (body code : Code n) (ready : localArrow j cs body = some code)
    (out : Computation) :
    BeforeLocal s ρ j cs body out ↔ AfterLocal s ρ j code out := by
  cases cs with
  | nil =>
    obtain rfl := Option.some.inj ready.symm
    constructor
    · rintro ⟨x,_,result⟩
      refine ⟨x,?_⟩
      change Comp.le Common.model
        (fnValue (plug ρ j x (.site j)) (body.eval Common.model (decode s (plug ρ j x))) rowEmpty) out
      rwa [plug_at]
    · rintro ⟨x,result⟩
      refine ⟨x,(fun _ no => by cases no),?_⟩
      change Comp.le Common.model
        (fnValue (plug ρ j x (.site j)) (body.eval Common.model (decode s (plug ρ j x))) rowEmpty) out at result
      rwa [plug_at] at result
  | cons first rest =>
    let cs := first::rest
    have actual : localArrow j cs body = some code := ready
    unfold localArrow at actual
    simp only [cs,List.isEmpty_cons,Bool.false_eq_true,ite_false] at actual
    split at actual
    · rename_i guardPass
      obtain rfl := Option.some.inj actual.symm
      have pass := Bool.and_eq_true_iff.mp guardPass
      let B : Unit → Common.Row → Computation :=
        fun _ r => body.eval Common.model (decode s (plug ρ j (.bottom,r)))
      let D : Unit → List (Computation × Computation) :=
        fun _ => cs.map (callPair s ρ)
      refine Iff.trans (b := (∃ (_ : Unit) (x : Computation),
          (∀ ar ∈ CallArrows (D ()), Common.Subtype x.1 ar) ∧
            Comp.le Common.model (fnValue x (B () x.2) rowEmpty) out)) ?_ ?_
      · constructor
        · rintro ⟨x,called,known⟩
          refine ⟨(),x,(fits_map s ρ x cs).mp ((fits_local_independent s ρ j x cs pass.1).mp called),?_⟩
          dsimp [B]
          rw [← stable_output s ρ j x (.bottom,x.2) body pass.2 rfl]
          exact known
        · rintro ⟨_,x,called,known⟩
          refine ⟨x,(fits_local_independent s ρ j x cs pass.1).mpr ((fits_map s ρ x cs).mpr called),?_⟩
          dsimp [B] at known
          rw [stable_output s ρ j x (.bottom,x.2) body pass.2 rfl]
          exact known
      · refine Iff.trans (finite_local_call_saturation D B out) ?_
        have publicValue x : (finMeet cs).eval Common.model (decode s (plug ρ j x)) =
            conjunction (CallArrows (D ())) := by
          rw [demand_eval]
          congr 2
          apply List.map_congr_left
          intro c mem
          exact stable_call_pair s ρ j x c ((noDemandMentions_iff j cs).mp pass.1 c mem)
        constructor
        · rintro ⟨_,r,proof⟩
          refine ⟨(.bottom,r),?_⟩
          change Comp.le Common.model
            (fnValue ((finMeet cs).eval Common.model (decode s (plug ρ j (.bottom,r))),
              (plug ρ j (.bottom,r) (.site j)).2) (B () r) rowEmpty) out
          rwa [plug_at,publicValue]
        · rintro ⟨x,result⟩
          refine ⟨(),x.2,?_⟩
          change Comp.le Common.model
            (fnValue ((finMeet cs).eval Common.model (decode s (plug ρ j x)),(plug ρ j x (.site j)).2)
              (body.eval Common.model (decode s (plug ρ j x))) rowEmpty) out at result
          rw [plug_at,publicValue,stable_output s ρ j x (.bottom,x.2) body pass.2 rfl] at result
          exact result
    · cases actual

end Yulang.I146.C699.Local
