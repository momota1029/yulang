import Goal.SharedMono
import Goal.LexicalLocality

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedMonoLocality

open Lexical LexicalLocality SharedMono

/-- One child may change its own interval of slots while the full symbolic
type of the shared binder remains fixed. The result and all source-generated
bound interpretations then depend only on this interval and the binder. -/
def ReadAgreement {n : Nat} (bank : Nat) (reader : Nat → Option (Packet n))
    (a b : Assignment n) : Prop :=
  ∀ start packet, reader start = some packet → Agree a b start (max 1 bank) → InterpretEq a b packet

theorem localityWith (env : Env) (bank n : Nat)
    (bankEnough : ∀ s ∈ env.locals, s.parameters ≤ bank)
    (reader : Nat → Option (Packet n)) (a b : Assignment n)
    (sameRead : ReadAgreement bank reader a b) (expr : Expr) :
    ∀ depth start pack, SharedMono.emitWith env bank reader depth start expr = some pack →
      Agree a b start (slots bank expr) → InterpretEq a b pack := by
  apply Expr.rec
    (motive_1 := fun e =>
      ∀ depth start pack, SharedMono.emitWith env bank reader depth start e = some pack →
        Agree a b start (slots bank e) → InterpretEq a b pack)
    (motive_2 := fun fs =>
      ∀ depth start rows, SharedMono.emitRowsWith env bank reader depth start fs = some rows →
        Agree a b start (slotsRow bank fs) → InterpretEq a b rows.asValue)
    (motive_3 := fun _ => True)
    (motive_4 := fun pair =>
      ∀ depth start pack, SharedMono.emitWith env bank reader depth start pair.2 = some pack →
        Agree a b start (slots bank pair.2) → InterpretEq a b pack)
    (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  case var =>
    intro i depth start pack got close
    by_cases later : depth≤i
    · cases relative : i-depth with
      | zero =>
        simp [SharedMono.emitWith,later,relative] at got
        exact sameRead start pack got close
      | succ index =>
        cases found : env.locals[index]? with
        | none => simp [SharedMono.emitWith,later,relative,found] at got
        | some sig =>
          by_cases room : start+sig.parameters≤n
          · simp [SharedMono.emitWith,later,relative,found,room] at got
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
          · simp [SharedMono.emitWith,later,relative,found,room] at got
    · by_cases room : start<n
      · simp [SharedMono.emitWith,later,room] at got
        subst pack
        let key : Fin n := ⟨start,room⟩
        have slot (p : Polarity) : a p key = b p key := close p key (Nat.le_refl _) (by
          have one := Nat.le_max_left 1 bank
          change start < start+max 1 bank
          omega)
        refine ⟨slot .producer,by simp,?_⟩
        intro need used
        have same := List.mem_singleton.mp used
        subst need
        exact slot .demand
      · simp [SharedMono.emitWith,later,room] at got
  case lam =>
    intro body ih depth start pack got close
    cases read : SharedMono.emitWith env bank reader (depth+1) start body with
    | none => simp [SharedMono.emitWith,read] at got
    | some inner =>
      simp [SharedMono.emitWith,read] at got
      subst pack
      exact LexicalLocality.boundLambda a b inner (ih (depth+1) start inner read close)
  case lit =>
    intro v depth start pack got close
    simp [SharedMono.emitWith] at got
    subst pack
    exact ⟨by cases v <;> rfl,by simp,by simp⟩
  case field =>
    intro source label ih depth start pack got close
    have ready : Agree a b start (1+slots bank source) := close
    by_cases room : start<n
    · let key : Fin n := ⟨start,room⟩
      cases inner : SharedMono.emitWith env bank reader depth (start+1) source with
      | none => simp [SharedMono.emitWith,room,inner] at got
      | some prior =>
        simp [SharedMono.emitWith,room,inner] at got
        subst pack
        have old : InterpretEq a b prior := ih depth (start+1) prior inner (by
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
    · simp [SharedMono.emitWith,room] at got
  case app =>
    intro f arg fIH aIH depth start pack got close
    have all : Agree a b start (2+slots bank f+slots bank arg) := close
    by_cases fresh : start+1<n
    · let input : Fin n := ⟨start,by omega⟩
      let output : Fin n := ⟨start+1,fresh⟩
      cases left : SharedMono.emitWith env bank reader depth (start+2) f with
      | none => simp [SharedMono.emitWith,fresh,left] at got
      | some fn =>
        have fEq := fIH depth (start+2) fn left (by
          intro p i l r; exact all p i (by omega) (by omega))
        have inputEq := all .demand input (Nat.le_refl _) (by change start < _; omega)
        have outputEq := all .producer output (by change start ≤ start+1; omega)
          (by change start+1 < _; omega)
        cases mode : localPath depth arg with
        | some index =>
          have formed : call fn input output [] [(index,FieldDemand.pull arg (.param input))] = pack :=
            by simpa [SharedMono.emitWith,fresh,left,mode,input,output] using got
          subst pack
          apply LexicalLocality.boundCall a b fn input output _ _ fEq inputEq outputEq (by simp) ?_
          intro need used
          have eq := List.mem_singleton.mp used
          subst need
          simp only [FieldDemand.pull_subst,Ty.subst,inputEq]
        | none =>
          cases right : SharedMono.emitWith env bank reader depth (start+2+slots bank f) arg with
          | none => simp [SharedMono.emitWith,fresh,left,mode,right] at got
          | some ap =>
            have formed : call fn input output (.accepts ap.body (.param input)::ap.bounds) ap.needs = pack :=
              by simpa [SharedMono.emitWith,fresh,left,mode,right,input,output] using got
            subst pack
            have aEq := aIH depth (start+2+slots bank f) ap right (by
              intro p i l r; exact all p i (by omega) (by omega))
            apply LexicalLocality.boundCall a b fn input output _ _ fEq inputEq outputEq ?_ aEq.demands
            intro c mem
            rcases List.mem_cons.mp mem with rfl | older
            · change Accepts CastTable.empty (ap.body.subst a) (a .demand input) ↔
                Accepts CastTable.empty (ap.body.subst b) (b .demand input)
              rw [aEq.result,inputEq]
            · exact aEq.constraints _ older
    · simp [SharedMono.emitWith,fresh] at got
  case record =>
    intro fs ih depth start pack got close
    cases read : SharedMono.emitRowsWith env bank reader depth start fs with
    | none => simp [SharedMono.emitWith,read] at got
    | some row =>
      simp [SharedMono.emitWith,read] at got
      subst pack
      exact ih depth start row read close
  case nil =>
    intro depth start row got close
    simp [SharedMono.emitRowsWith] at got
    subst row
    exact ⟨rfl,by simp [RowPacket.asValue,rowNil],by simp [RowPacket.asValue,rowNil]⟩
  case cons =>
    intro pair tail headIH tailIH depth start row got close
    rcases pair with ⟨label,e⟩
    have all : Agree a b start (slots bank e+slotsRow bank tail) := close
    cases front : SharedMono.emitWith env bank reader depth start e with
    | none => simp [SharedMono.emitRowsWith,front] at got
    | some head =>
      cases back : SharedMono.emitRowsWith env bank reader depth (start+slots bank e) tail with
      | none => simp [SharedMono.emitRowsWith,front,back] at got
      | some rest =>
        simp [SharedMono.emitRowsWith,front,back] at got
        subst row
        have fEq := headIH depth start head front (by
          intro p i l r
          change i.val < start + slots bank e at r
          exact all p i l (by omega))
        have rEq := tailIH depth (start+slots bank e) rest back (by
          intro p i l r; exact all p i (by omega) (by omega))
        exact LexicalLocality.extendLocality a b label head rest fEq rEq
  case mk =>
    intro label e ih; exact ih
  all_goals intros; simp [SharedMono.emitWith] at *

theorem rowLocalityWith (env : Env) (bank n : Nat)
    (bankEnough : ∀ s ∈ env.locals, s.parameters ≤ bank)
    (reader : Nat → Option (Packet n)) (a b : Assignment n)
    (sameRead : ReadAgreement bank reader a b)
    (fields : List (Nat × Expr)) (depth start : Nat) (row : RowPacket n)
    (built : SharedMono.emitRowsWith env bank reader depth start fields = some row)
    (same : Agree a b start (slotsRow bank fields)) : InterpretEq a b row.asValue := by
  have lift : SharedMono.emitWith env bank reader depth start (.record fields) = some row.asValue := by
    simp [SharedMono.emitWith,built]
  exact localityWith env bank n bankEnough reader a b sameRead (.record fields) depth start row.asValue lift same

theorem monoAgreement {n : Nat} (bank : Nat) (fixed : Ty (Fin n) .producer)
    (a b : Assignment n) (same : fixed.subst a = fixed.subst b) :
    ReadAgreement bank (monoRead fixed) a b := by
  intro start pack read _
  simp [monoRead] at read
  subst pack
  exact ⟨same,by simp,by simp⟩

theorem locality (env : Env) (bank n : Nat)
    (bankEnough : ∀ s ∈ env.locals, s.parameters ≤ bank)
    (fixed : Ty (Fin n) .producer) (a b : Assignment n)
    (sameAnchor : fixed.subst a = fixed.subst b) (expr : Expr) :
    ∀ start pack, SharedMono.emit env bank fixed start expr = some pack →
      Agree a b start (slots bank expr) → InterpretEq a b pack :=
  localityWith env bank n bankEnough (monoRead fixed) a b
    (monoAgreement bank fixed a b sameAnchor) expr 0

theorem row_locality (env : Env) (bank n : Nat)
    (bankEnough : ∀ s ∈ env.locals, s.parameters ≤ bank)
    (fixed : Ty (Fin n) .producer) (a b : Assignment n)
    (sameAnchor : fixed.subst a = fixed.subst b)
    (fields : List (Nat × Expr)) (start : Nat) (row : RowPacket n)
    (built : SharedMono.emitRow env bank fixed start fields = some row)
    (same : Agree a b start (slotsRow bank fields)) : InterpretEq a b row.asValue :=
  rowLocalityWith env bank n bankEnough (monoRead fixed) a b
    (monoAgreement bank fixed a b sameAnchor) fields 0 start row built same

end Yulang.Goal.SharedMonoLocality
