import Yulang.I146StructuralAssemblySoundC698

/-! Sound reconstruction at a structural close. The remaining compiler
invariants appear explicitly: first-order output and visible-safe
payload domains. No solved assignment is a premise. -/
namespace Yulang.I146.C698.Shared.Assembly

open Core.PresenceGeneration (Comp CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter (Table)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I145.C696.Readback (codeSlots typeSlots code_eval_agrees)
open Yulang.I145.C697.Clamp (upper_left upper_right)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.IR
open Yulang.I144.C693.GenericFamily (semantics fromFamily)
open Yulang.I143.C679.LetEta (comp_refl)
open Common (rowJoin rowLe rowEmpty subtype_trans subtype_refl rowLe_refl)

inductive FirstOrder : TyTerm α → Prop where
  | var (a) : FirstOrder (.var a)
  | base (b) : FirstOrder (.base b)
  | empty : FirstOrder .exactEmpty
  | pair : FirstOrder a → FirstOrder b → FirstOrder (.pair a b)
  | record (k) : FirstOrder a → FirstOrder b → FirstOrder (.record k a b)
  | variant (k) : FirstOrder a → FirstOrder (.variant k a)
  | union : FirstOrder a → FirstOrder b → FirstOrder (.union a b)

def Domains (st : Build n) : Prop :=
  ∀ c ∈ st.calls, (codeSlots c.input).all allowedInDomain = true

theorem first_order_eval {t : TyTerm α} (good : FirstOrder t) (a b : α → Computation)
    (same : ∀ x ∈ typeSlots t, (a x).1 = (b x).1) :
    t.eval Common.model a = t.eval Common.model b := by
  induction good with
  | var i => exact same i List.mem_cons_self
  | base _ | empty => rfl
  | pair l r il ir =>
    simp only [TyTerm.eval,il (fun x m => same x (List.mem_append_left _ m)),
      ir (fun x m => same x (List.mem_append_right _ m))]
  | record k l r il ir =>
    simp only [TyTerm.eval,il (fun x m => same x (List.mem_append_left _ m)),
      ir (fun x m => same x (List.mem_append_right _ m))]
  | variant k st ih =>
    exact congrArg (Common.variant k) (ih same)
  | union l r il ir =>
    simp only [TyTerm.eval,il (fun x m => same x (List.mem_append_left _ m)),
      ir (fun x m => same x (List.mem_append_right _ m))]

theorem folded_arrow_below (s : Nat) (p : Port n → Computation)
    (r : RowTerm (Name (Port n))) (calls : List (Call n)) (a : Value n) :
    let inter := calls.foldl (fun old c => .inter old (callRequirement r c)) a
    Common.Subtype (inter.eval Common.model (Shared.decode s p)) (a.eval Common.model (Shared.decode s p)) ∧
    ∀ c ∈ calls, Common.Subtype (inter.eval Common.model (Shared.decode s p))
      ((callRequirement r c).eval Common.model (Shared.decode s p)) := by
  induction calls generalizing a with
  | nil => exact ⟨subtype_refl _,fun _ impossible => by cases impossible⟩
  | cons c cs ih =>
    have ret := ih (.inter a (callRequirement r c))
    exact ⟨subtype_trans ret.1 (upper_left _ _),fun call found =>
      (List.mem_cons.mp found).elim
        (fun q => q.symm ▸ subtype_trans ret.1 (upper_right _ _)) (ret.2 call)⟩

theorem same_ports_members {a b : List (Port n)} (yes : samePorts a b = true) :
    ∀ p ∈ a, p ∈ b := by
  unfold samePorts at yes
  intro q mem
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).1 q mem)

def plug (env : Port n → Computation) (domain : Common.Ty) (r : Common.Row) : Port n → Computation
  | .argument => (domain,r)
  | .site k => ((env (.site k)).1,r)
  | k => env k

theorem domain_unchanged (c : CompTerm (Name (Port n))) (valid : (codeSlots c).all allowedInDomain = true)
    (arity : Nat) (p : Port n → Computation) (a : Common.Ty) (r : Common.Row) :
    c.eval Common.model (Shared.decode arity (plug p a r)) = c.eval Common.model (Shared.decode arity p) := by
  apply code_eval_agrees
  intro nm has
  have allowed := List.all_eq_true.mp valid nm has
  cases nm with
  | operation _ => rfl
  | visible _ => cases allowed
  | param nm =>
    cases nm <;> first | rfl | cases allowed

theorem output_value_unchanged (t : Value n) (first : FirstOrder t)
    (valid : (typeSlots t).all allowedInResult = true) (arity : Nat)
    (p : Port n → Computation) (a : Common.Ty) (r : Common.Row) :
    t.eval Common.model (Shared.decode arity (plug p a r)) = t.eval Common.model (Shared.decode arity p) := by
  apply first_order_eval first
  intro nm has
  have ok := List.all_eq_true.mp valid nm has
  cases nm with
  | operation _ | visible _ => rfl
  | param nm => cases nm <;> first | rfl | cases ok

theorem sound_closed_port_code (table : Table n) (t : Resolved s) (v : Fin n → Common.Ty)
    (p : Port n → Computation) (centers : Centers v p) (q : Node n) (b : Build n)
    (built : compile table [some rootInput] t base = some (q,b))
    (order : FirstOrder q.value) (doms : Domains b)
    (code : CompTerm (Name (Port n))) (closed : close q b = some code) :
    Typing (semantics (fromFamily table) v) [] (.lam t.embed) (code.eval Common.model (Shared.decode s p)) := by
  unfold close at closed
  cases got : group q.effects with
  | none => simp [got] at closed
  | some picked =>
    simp only [got,bind,Option.bind_some] at closed
    split at closed
    · rename_i accepted
      have flags := Bool.and_eq_true_iff.mp accepted
      cases cs : b.calls with
      | nil => simp [cs] at closed
      | cons first rest =>
        simp only [cs] at closed
        obtain rfl := Option.some.inj closed.symm
        let tail : RowTerm (Name (Port n)) := .var (.param .tail)
        let visible := extend picked.handled tail
        let argTy := rest.foldl (fun old call => .inter old (callRequirement visible call))
          (callRequirement visible first)
        let d := argTy.eval Common.model (Shared.decode s p)
        let h : Common.Row := visible.eval Common.model (Shared.decode s p)
        let plugged := plug p d h
        have hEq : h = rowJoin (Yulang.I145.C697.Tail.allHandled picked.handled) (p .tail).2 :=
          extend_eval picked.handled tail s p
        have certain : Centers v plugged := centers
        have ctx : Ctx (s := s) plugged [some rootInput] [.mono (d,h)] :=
          ctx_cons (fun _ _ no => by simp at no)
        have approval : Checks s plugged b := by
          intro q' mem
          have both := folded_arrow_below s p visible rest (callRequirement visible first)
          have covers : Common.Subtype d ((callRequirement visible q').eval Common.model (Shared.decode s p)) := by
            rw [cs,List.mem_cons] at mem
            rcases mem with rfl | here
            · exact both.1
            · exact both.2 q' here
          have closedDomain := domain_unchanged q'.input (doms q' mem) s p d h
          change Common.Subtype d (Comp.arrow Common.model
            (q'.input.eval Common.model (Shared.decode s plugged)) (((p (.site q'.site)).1),h))
          rw [closedDomain]
          exact covers
        have bodyTyped := (actual_compiler_checks_type table t v plugged certain _ _ ctx _ _ _ built).2 approval
        have valEq := output_value_unchanged q.value order flags.2 s p d h
        have bounds : rowLe (q.effects.eval s plugged) (p .tail).2 := by
          rw [group_exact q.effects picked got s plugged]
          let r : Common.Row := (p .tail).2
          refine (Yulang.I145.C697.Tail.residual_iff_join picked.handled (formalRows plugged picked.ports) r).mpr ?_
          refine (formal_bound plugged picked.ports (rowJoin (Yulang.I145.C697.Tail.allHandled picked.handled) r)).mpr ?_
          intro port mem
          have portIn := same_ports_members flags.1 port mem
          unfold ports at portIn
          rcases List.mem_cons.mp portIn with rfl | site
          · exact fun j x => hEq ▸ x
          · obtain ⟨req,_,rfl⟩ := List.mem_map.mp site
            exact fun j x => hEq ▸ x
        refine Typing.lam bodyTyped ?_
        change Comp.le Common.model (fnValue (d,h) (q.eval s plugged) rowEmpty)
          (fnValue (d,h) (q.value.eval Common.model (Shared.decode s p),(p .tail).2) rowEmpty)
        exact (arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,(⟨valEq ▸ subtype_refl _,bounds⟩),rowLe_refl _⟩
    · cases closed

end Yulang.I146.C698.Shared.Assembly
