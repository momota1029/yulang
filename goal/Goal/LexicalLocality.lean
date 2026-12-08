import Goal.LexicalScope

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.LexicalLocality

open Lexical

def Agree {n : Nat} (a b : Assignment n) (start width : Nat) : Prop :=
  ∀ (p : Polarity) (i : Fin n), start ≤ i.val → i.val < start + width → a p i = b p i

structure InterpretEq {n : Nat} (a b : Assignment n) (pack : Packet n) : Prop where
  result : pack.body.subst a = pack.body.subst b
  constraints : ∀ bound ∈ pack.bounds, Apply.Holds a bound ↔ Apply.Holds b bound
  demands : ∀ needed ∈ pack.needs, needed.2.subst a = needed.2.subst b

private theorem proveMeet {n : Nat} (a b : Assignment n) (types : List (Ty (Fin n) .demand))
    (equiv : ∀ d ∈ types, d.subst a = d.subst b) :
    (meet types).subst a = (meet types).subst b := by
  induction types with
  | nil => rfl
  | cons value rest ih =>
    cases rest with
    | nil => exact equiv value List.mem_cons_self
    | cons head tail =>
      change Ty.inter (value.subst a) ((meet (head::tail)).subst a) =
        Ty.inter (value.subst b) ((meet (head::tail)).subst b)
      rw [equiv value List.mem_cons_self, ih (fun d mem => equiv d (List.mem_cons_of_mem _ mem))]

private theorem boundLambda {n : Nat} (a b : Assignment n) (body : Packet n)
    (both : InterpretEq a b body) :
    InterpretEq a b ⟨.arrow (meet (here body.needs)) body.body,body.bounds,outer body.needs⟩ := by
  constructor
  · have sameDomain := proveMeet a b (here body.needs) (by
      intro d used
      obtain ⟨pair,mem,eq⟩ := List.mem_filterMap.mp used
      obtain ⟨index,need⟩ := pair
      cases index <;> simp at eq
      subst need
      exact both.demands (0,d) mem)
    change Ty.arrow (p := .producer) ((meet (here body.needs)).subst a) (body.body.subst a) =
      Ty.arrow (p := .producer) ((meet (here body.needs)).subst b) (body.body.subst b)
    rw [sameDomain,both.result]
  · exact both.constraints
  · intro pair used
    obtain ⟨before,mem,eq⟩ := List.mem_filterMap.mp used
    obtain ⟨index,need⟩ := before
    cases index with
    | zero => simp at eq
    | succ index =>
      simp at eq
      subst pair
      exact both.demands (index+1,need) mem

private theorem boundCall {n : Nat} (a b : Assignment n) (fn : Packet n)
    (input output : Fin n) (argBounds : List (Bound (Fin n))) (argNeeds : List (Need n))
    (fnEq : InterpretEq a b fn)
    (inputEq : a .demand input = b .demand input)
    (outputEq : a .producer output = b .producer output)
    (argEq : ∀ c ∈ argBounds, Apply.Holds a c ↔ Apply.Holds b c)
    (needsEq : ∀ need ∈ argNeeds, need.2.subst a = need.2.subst b) :
    InterpretEq a b (call fn input output argBounds argNeeds) := by
  constructor
  · exact outputEq
  · intro bound used
    rcases List.mem_cons.mp used with eq | mem
    · subst bound
      change Subtype (fn.body.subst a) (.arrow (a .demand input) (a .producer output)) ↔
        Subtype (fn.body.subst b) (.arrow (b .demand input) (b .producer output))
      rw [fnEq.result,inputEq,outputEq]
    · rcases List.mem_append.mp mem with old | newer
      · exact fnEq.constraints _ old
      · exact argEq _ newer
  · intro need used
    rcases List.mem_append.mp used with arg | funPart
    · exact needsEq _ arg
    · exact fnEq.demands _ funPart

private theorem extendLocality {n : Nat} (a b : Assignment n) (label : Nat)
    (head : Packet n) (tail : RowPacket n) (left : InterpretEq a b head)
    (right : InterpretEq a b tail.asValue) :
    InterpretEq a b (rowCons label head tail).asValue := by
  constructor
  · have rows := right.result
    change Ty.record (tail.shape.subst a) = Ty.record (tail.shape.subst b) at rows
    have eq : tail.shape.subst a = tail.shape.subst b := by injection rows
    change Ty.record (.cons label (head.body.subst a) (tail.shape.subst a)) =
      Ty.record (.cons label (head.body.subst b) (tail.shape.subst b))
    rw [left.result,eq]
  · intro b mem
    rcases List.mem_append.mp mem with l | r
    · exact left.constraints _ l
    · exact right.constraints _ r
  · intro need mem
    rcases List.mem_append.mp mem with l | r
    · exact left.demands _ l
    · exact right.demands _ r

/-- Exact slot separation for emitted packets: changing a model outside a
single source subtree's allocated interval cannot change a body instance,
an ordinary bound, or any captured lexical requirement. -/
private theorem locality (env : Env) (bank n : Nat)
    (bankEnough : ∀ s ∈ env.locals, s.parameters ≤ bank) (a b : Assignment n)
    (expr : Expr) : ∀ depth start pack, emit env.locals bank n depth start expr = some pack →
      Agree a b start (slots bank expr) → InterpretEq a b pack := by
  apply Expr.rec (motive_1 := fun e =>
    ∀ depth start pack, emit env.locals bank n depth start e = some pack →
      Agree a b start (slots bank e) → InterpretEq a b pack)
    (motive_2 := fun fields => ∀ depth start row, emitRow env.locals bank n depth start fields = some row →
      Agree a b start (slotsRow bank fields) → InterpretEq a b row.asValue)
    (motive_3 := fun _ => True)
    (motive_4 := fun pair => ∀ depth start pack, emit env.locals bank n depth start pair.2 = some pack →
      Agree a b start (slots bank pair.2) → InterpretEq a b pack)
    (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  case lit =>
    intro lit depth start pack actual _
    simp [emit] at actual
    subst pack
    exact ⟨by cases lit <;> rfl,by simp,by simp⟩
  case var =>
    intro i depth start pack actual same
    have ione : 1 ≤ max 1 bank := Nat.le_max_left _ _
    have agree : Agree a b start (max 1 bank) := same
    by_cases bound : i < depth
    · by_cases room : start < n
      · simp [emit,bound,room] at actual
        subst pack
        let key : Fin n := ⟨start,room⟩
        have atKey (p : Polarity) : a p key = b p key :=
          agree p key (Nat.le_refl _) (by change start < _; omega)
        refine ⟨atKey .producer,by simp,?_⟩
        intro need used
        have sameNeed := List.mem_singleton.mp used
        subst need
        exact atKey .demand
      · simp [emit,bound,room] at actual
    · cases lookup : env.locals[i-depth]? with
      | none => simp [emit,bound,lookup] at actual
      | some sig =>
        by_cases room : start + sig.parameters ≤ n
        · simp [emit,bound,lookup,room] at actual
          subst pack
          have cap := bankEnough sig (List.mem_of_getElem? lookup)
          have right : bank ≤ max 1 bank := Nat.le_max_right _ _
          let translate : Fin sig.parameters → Fin n :=
            fun j => ⟨start+j.val,by have s := j.isLt; omega⟩
          refine ⟨?_,by simp,by simp⟩
          change ((sig.body.toTy .producer).subst (fun _ i => .param (translate i))).subst a =
            ((sig.body.toTy .producer).subst (fun _ i => .param (translate i))).subst b
          rw [Apply.subst_rename translate a,Apply.subst_rename translate b]
          congr 1
          funext p j
          have fits := j.isLt
          exact agree p (translate j) (by change start ≤ start+j.val; omega)
            (by change start+j.val < _; omega)
        · simp [emit,bound,lookup,room] at actual
  case lam =>
    intro body ih depth start pack actual same
    cases found : emit env.locals bank n (depth+1) start body with
    | none => simp [emit,found] at actual
    | some inner =>
      simp [emit,found] at actual
      subst pack
      exact boundLambda a b inner (ih (depth+1) start inner found same)
  case field =>
    intro source label ih depth start pack actual same
    have interval : Agree a b start (1+slots bank source) := same
    by_cases room : start<n
    · cases got : emit env.locals bank n depth (start+1) source with
      | none => simp [emit,room,got] at actual
      | some prior =>
        simp [emit,room,got] at actual
        subst pack
        let key : Fin n := ⟨start,room⟩
        have prev : InterpretEq a b prior := ih depth (start+1) prior got (by
          intro p i lo hi
          exact interval p i (by omega) (by omega))
        have eq : a .producer key = b .producer key :=
          interval .producer key (Nat.le_refl _) (by change start < _; omega)
        refine ⟨eq,?_,prev.demands⟩
        intro bound used
        rcases List.mem_cons.mp used with own | rest
        · subst bound
          change Subtype (prior.body.subst a) (.record (.cons label (a .producer key) .nil)) ↔
            Subtype (prior.body.subst b) (.record (.cons label (b .producer key) .nil))
          rw [prev.result,eq]
        · exact prev.constraints _ rest
    · simp [emit,room] at actual
  case app =>
    intro fn arg fi ai depth start pack actual same
    have all : Agree a b start (2+slots bank fn+slots bank arg) := same
    by_cases skip : unsupportedArg depth arg = true
    · simp [emit,skip] at actual
    · by_cases room : start+1<n
      · let input : Fin n := ⟨start,by omega⟩
        let output : Fin n := ⟨start+1,room⟩
        have inputEq : a .demand input = b .demand input :=
          all .demand input (Nat.le_refl _) (by change start < _; omega)
        have outputEq : a .producer output = b .producer output :=
          all .producer output (by change start ≤ start+1; omega) (by change start+1 < _; omega)
        cases head : emit env.locals bank n depth (start+2) fn with
        | none => simp [emit,skip,room,head] at actual
        | some f =>
          have fnPart : InterpretEq a b f := fi depth (start+2) f head (by
            intro p i lower upper
            exact all p i (by omega) (by omega))
          cases mode : localPath depth arg with
          | some i =>
            have samePack : call f input output [] [(i,FieldDemand.pull arg (.param input))] = pack := by
              simpa [emit,skip,room,head,mode,input,output] using actual
            subst pack
            refine boundCall a b f input output _ _ fnPart inputEq outputEq (by simp) ?_
            intro need about
            have only := List.mem_singleton.mp about
            subst need
            simp only [FieldDemand.pull_subst,Ty.subst,inputEq]
          | none =>
            cases tail : emit env.locals bank n depth (start+2+slots bank fn) arg with
            | none => simp [emit,skip,room,head,mode,tail] at actual
            | some ar =>
              have samePack : call f input output (.accepts ar.body (.param input) :: ar.bounds) ar.needs = pack := by
                simpa [emit,skip,room,head,mode,tail,input,output] using actual
              subst pack
              have argPart : InterpretEq a b ar := ai depth (start+2+slots bank fn) ar tail (by
                intro p i lower upper
                exact all p i (by omega) (by omega))
              refine boundCall a b f input output _ _ fnPart inputEq outputEq ?_ argPart.demands
              intro c found
              rcases List.mem_cons.mp found with own | rest
              · subst c
                change Accepts CastTable.empty (ar.body.subst a) (a .demand input) ↔
                  Accepts CastTable.empty (ar.body.subst b) (b .demand input)
                rw [argPart.result,inputEq]
              · exact argPart.constraints _ rest
      · simp [emit,skip,room] at actual
  case record =>
    intro fields ih depth start pack live equal
    cases got : emitRow env.locals bank n depth start fields with
    | none => simp [emit,got] at live
    | some row =>
      simp [emit,got] at live
      subst pack
      exact ih depth start row got equal
  case nil =>
    intro depth start row live _
    simp [emitRow] at live
    subst row
    exact ⟨rfl,by simp [RowPacket.asValue,rowNil],by simp [RowPacket.asValue,rowNil]⟩
  case cons =>
    intro field tail headIH tailIH depth start row live common
    rcases field with ⟨label,expr⟩
    have cover : Agree a b start (slots bank expr+slotsRow bank tail) := common
    cases head : emit env.locals bank n depth start expr with
    | none => simp [emitRow,head] at live
    | some prior =>
      cases rest : emitRow env.locals bank n depth (start+slots bank expr) tail with
      | none => simp [emitRow,head,rest] at live
      | some rows =>
        simp [emitRow,head,rest] at live
        subst row
        have left := headIH depth start prior head (by
          intro p i l r
          change i.val < start + slots bank expr at r
          exact cover _ _ l (by omega))
        have right := tailIH depth (start+slots bank expr) rows rest (by
          intro p i l r
          exact cover _ _ (by omega) (by omega))
        exact extendLocality a b label prior rows left right
  case mk => intro label e ih; exact ih
  all_goals intros; simp [emit] at *

theorem emit_locality (env : Env) (bank n : Nat)
    (bankEnough : ∀ s ∈ env.locals, s.parameters ≤ bank) (a b : Assignment n)
    (expr : Expr) (depth start : Nat) (pack : Packet n)
    (built : emit env.locals bank n depth start expr = some pack)
    (same : Agree a b start (slots bank expr)) :
    InterpretEq a b pack :=
  locality env bank n bankEnough a b expr depth start pack built same

theorem emitRow_locality (env : Env) (bank n : Nat)
    (bankEnough : ∀ s ∈ env.locals, s.parameters ≤ bank) (a b : Assignment n)
    (fields : List (Nat × Expr)) (depth start : Nat) (row : RowPacket n)
    (built : emitRow env.locals bank n depth start fields = some row)
    (same : Agree a b start (slotsRow bank fields)) :
    InterpretEq a b row.asValue := by
  have lifted : emit env.locals bank n depth start (.record fields) = some row.asValue := by
    simp [emit,built]
  exact locality env bank n bankEnough a b (.record fields) depth start row.asValue lifted same

/-- Combining the assignments of adjacent subtrees does not identify their
metavariables, even for repeated uses of one ambient quantified signature. -/
def splice {n : Nat} (low high : Assignment n) (cut : Nat) : Assignment n :=
  fun p i => if i.val < cut then low p i else high p i

theorem splice_compatible {n : Nat} (low high : Assignment n) (cut : Nat)
    (hL : Intro.Compatible low) (hR : Intro.Compatible high) :
    Intro.Compatible (splice low high cut) := by
  intro i c k q ready
  by_cases h : i.val < cut
  · simp [splice,h] at ready ⊢
    exact hL i c k q ready
  · simp [splice,h] at ready ⊢
    exact hR i c k q ready

theorem splice_adjacent {n : Nat} (low high : Assignment n) (start left right : Nat) :
    Agree low (splice low high (start+left)) start left ∧
      Agree high (splice low high (start+left)) (start+left) right := by
  constructor
  · intro p i _ before
    simp [splice,before]
  · intro p i later _
    have notBefore := Nat.not_lt_of_ge later
    simp [splice,notBefore]

end Yulang.Goal.LexicalLocality
