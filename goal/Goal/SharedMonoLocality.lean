import Goal.SharedMono
import Goal.LexicalLocality

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedMonoLocality

open Lexical LexicalLocality SharedMono

/-- One child may change its own interval of slots while the full symbolic
type of the shared binder remains fixed. The result and all source-generated
bound interpretations then depend only on this interval and the binder. -/
theorem locality (env : Env) (bank n : Nat)
    (bankEnough : ∀ s ∈ env.locals, s.parameters ≤ bank)
    (fixed : Ty (Fin n) .producer) (a b : Assignment n)
    (sameAnchor : fixed.subst a = fixed.subst b) (expr : Expr) :
    ∀ start pack, SharedMono.emit env bank fixed start expr = some pack →
      Agree a b start (slots bank expr) → InterpretEq a b pack := by
  apply Expr.rec
    (motive_1 := fun e =>
      ∀ start pack, SharedMono.emit env bank fixed start e = some pack →
        Agree a b start (slots bank e) → InterpretEq a b pack)
    (motive_2 := fun fs =>
      ∀ start rows, SharedMono.emitRow env bank fixed start fs = some rows →
        Agree a b start (slotsRow bank fs) → InterpretEq a b rows.asValue)
    (motive_3 := fun _ => True)
    (motive_4 := fun pair =>
      ∀ start pack, SharedMono.emit env bank fixed start pair.2 = some pack →
        Agree a b start (slots bank pair.2) → InterpretEq a b pack)
    (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  case var =>
    intro i start pack got close
    cases i with
    | zero =>
      simp [SharedMono.emit] at got
      subst pack
      exact ⟨sameAnchor,by simp,by simp⟩
    | succ i =>
      cases found : env.locals[i]? with
      | none => simp [SharedMono.emit,found] at got
      | some sig =>
        by_cases room : start+sig.parameters≤n
        · simp [SharedMono.emit,found,room] at got
          subst pack
          refine ⟨?_,by simp,by simp⟩
          have cap := bankEnough sig (List.mem_of_getElem? found)
          let shift : Fin sig.parameters → Fin n :=
            fun j => ⟨start+j.val,by have small := j.isLt; omega⟩
          change ((sig.body.toTy .producer).subst (fun _ i => .param (shift i))).subst a =
            ((sig.body.toTy .producer).subst (fun _ i => .param (shift i))).subst b
          rw [Apply.subst_rename,Apply.subst_rename]
          congr 1
          funext p i
          apply close p (shift i)
          · change start ≤ start+i.val
            omega
          · have small := i.isLt
            have more : bank ≤ max 1 bank := Nat.le_max_right _ _
            change start+i.val < start+max 1 bank
            omega
        · simp [SharedMono.emit,found,room] at got
  case lit =>
    intro v start pack got close
    simp [SharedMono.emit] at got
    subst pack
    exact ⟨by cases v <;> rfl,by simp,by simp⟩
  case field =>
    intro source label ih start pack got close
    have ready : Agree a b start (1+slots bank source) := close
    by_cases room : start<n
    · let key : Fin n := ⟨start,room⟩
      cases inner : SharedMono.emit env bank fixed (start+1) source with
      | none => simp [SharedMono.emit,room,inner] at got
      | some prior =>
        simp [SharedMono.emit,room,inner] at got
        subst pack
        have old : InterpretEq a b prior := ih (start+1) prior inner (by
          intro p i low high
          exact ready p i (by omega) (by omega))
        have returned : a .producer key = b .producer key :=
          ready .producer key (Nat.le_refl _) (by change start < _; omega)
        refine ⟨returned,?_,old.demands⟩
        intro bound mem
        rcases List.mem_cons.mp mem with rfl | later
        · change Subtype (prior.body.subst a) (.record (.cons label (a .producer key) .nil)) ↔
            Subtype (prior.body.subst b) (.record (.cons label (b .producer key) .nil))
          rw [returned,old.result]
        · exact old.constraints _ later
    · simp [SharedMono.emit,room] at got
  case app =>
    intro f arg fIH aIH start pack got close
    have all : Agree a b start (2+slots bank f+slots bank arg) := close
    by_cases fresh : start+1<n
    · let input : Fin n := ⟨start,by omega⟩
      let output : Fin n := ⟨start+1,fresh⟩
      cases left : SharedMono.emit env bank fixed (start+2) f with
      | none => simp [SharedMono.emit,fresh,left] at got
      | some fn =>
        cases right : SharedMono.emit env bank fixed (start+2+slots bank f) arg with
        | none => simp [SharedMono.emit,fresh,left,right] at got
        | some ap =>
          have formed : call fn input output (.accepts ap.body (.param input)::ap.bounds) [] = pack :=
            by simpa [SharedMono.emit,fresh,left,right,input,output] using got
          subst pack
          have fEq := fIH (start+2) fn left (by
            intro p i l r; exact all p i (by omega) (by omega))
          have aEq := aIH (start+2+slots bank f) ap right (by
            intro p i l r; exact all p i (by omega) (by omega))
          have inputEq := all .demand input (Nat.le_refl _) (by change start < _; omega)
          have outputEq := all .producer output (by change start ≤ start+1; omega)
            (by change start+1 < _; omega)
          apply LexicalLocality.boundCall a b fn input output _ _ fEq inputEq outputEq ?_ (by simp)
          intro c mem
          rcases List.mem_cons.mp mem with rfl | older
          · change Accepts CastTable.empty (ap.body.subst a) (a .demand input) ↔
              Accepts CastTable.empty (ap.body.subst b) (b .demand input)
            rw [aEq.result,inputEq]
          · exact aEq.constraints _ older
    · simp [SharedMono.emit,fresh] at got
  case record =>
    intro fs ih start pack got close
    cases read : SharedMono.emitRow env bank fixed start fs with
    | none => simp [SharedMono.emit,read] at got
    | some row =>
      simp [SharedMono.emit,read] at got
      subst pack
      exact ih start row read close
  case nil =>
    intro start row got close
    simp [SharedMono.emitRow] at got
    subst row
    exact ⟨rfl,by simp [RowPacket.asValue,rowNil],by simp [RowPacket.asValue,rowNil]⟩
  case cons =>
    intro pair tail headIH tailIH start row got close
    rcases pair with ⟨label,e⟩
    have all : Agree a b start (slots bank e+slotsRow bank tail) := close
    cases front : SharedMono.emit env bank fixed start e with
    | none => simp [SharedMono.emitRow,front] at got
    | some head =>
      cases back : SharedMono.emitRow env bank fixed (start+slots bank e) tail with
      | none => simp [SharedMono.emitRow,front,back] at got
      | some rest =>
        simp [SharedMono.emitRow,front,back] at got
        subst row
        have fEq := headIH start head front (by
          intro p i l r
          change i.val < start + slots bank e at r
          exact all p i l (by omega))
        have rEq := tailIH (start+slots bank e) rest back (by
          intro p i l r; exact all p i (by omega) (by omega))
        exact LexicalLocality.extendLocality a b label head rest fEq rEq
  case mk =>
    intro label e ih; exact ih
  all_goals intros; simp [SharedMono.emit] at *

theorem row_locality (env : Env) (bank n : Nat)
    (bankEnough : ∀ s ∈ env.locals, s.parameters ≤ bank)
    (fixed : Ty (Fin n) .producer) (a b : Assignment n)
    (sameAnchor : fixed.subst a = fixed.subst b)
    (fields : List (Nat × Expr)) (start : Nat) (row : RowPacket n)
    (built : SharedMono.emitRow env bank fixed start fields = some row)
    (same : Agree a b start (slotsRow bank fields)) : InterpretEq a b row.asValue := by
  have lift : SharedMono.emit env bank fixed start (.record fields) = some row.asValue := by
    simp [SharedMono.emit,built]
  exact locality env bank n bankEnough fixed a b sameAnchor (.record fields) start row.asValue lift same

end Yulang.Goal.SharedMonoLocality

