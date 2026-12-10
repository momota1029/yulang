import Goal.LexicalLocality
import Goal.RecordOrder
import Goal.FiniteTypeSyntax

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.LexicalCoverage

open Lexical LexicalLocality

structure Model {n : Nat} (a : Assignment n) (ctx : List Demand) (pack : Packet n) : Prop where
  coherent : Intro.Compatible a
  bounds : ∀ b ∈ pack.bounds, Apply.Holds a b
  needs : ∀ needed ∈ pack.needs, Meets a ctx needed

private def allAny {n : Nat} : Assignment n := fun _ _ => .any

private theorem allAnyGuaranteed (input : Demand) (casts : CastTable) (k : Nat)
    (q : Probe) (h : q.holdsAt casts k (.any : MonoTy)) : q.holdsAt casts k input := by
  cases k <;> cases q <;> simp_all [Probe.holdsAt, Probe.step]

private theorem demandAnyCovered (input : Demand) (casts : CastTable) (k : Nat)
    (q : Probe) (h : q.holdsAt casts k (.any : Demand)) : q.holdsAt casts k input := by
  cases k <;> cases q <;> simp_all [Probe.holdsAt, Probe.step]

private def fixedSlot {n : Nat} (i : Fin n) (input : Demand) (output : MonoTy) :
    Assignment n :=
  fun p j => if j = i then
    match p with
    | .producer => output
    | .demand => input
  else .any

private theorem fixedSlot_ok {n : Nat} (i : Fin n) (input : Demand) (output : MonoTy)
    (seen : ∀ (casts : CastTable) (k : Nat) (q : Probe), q.holdsAt casts k output →
      q.holdsAt casts k input) :
    Intro.Compatible (fixedSlot i input output) := by
  intro j c k q h
  by_cases atI : j = i
  · simp [fixedSlot,atI] at h ⊢
    exact seen c k q h
  · simp [fixedSlot,atI] at h ⊢
    exact Intro.anyCompatible j c k q h

private def callPrefix {n : Nat} (keyIn keyOut : Fin n) (input : Demand) (output : MonoTy) :
    Assignment n :=
  fun p j => if j = keyIn then
    match p with
    | .producer => .any
    | .demand => input
  else fixedSlot keyOut .never output p j

private theorem prefix_ok {n : Nat} (keyIn keyOut : Fin n) (input : Demand) (output : MonoTy) :
    Intro.Compatible (callPrefix keyIn keyOut input output) := by
  intro i casts k q h
  by_cases atIn : i = keyIn
  · simp [callPrefix,atIn] at h ⊢
    exact allAnyGuaranteed input casts k q h
  · simp [callPrefix,atIn] at h ⊢
    exact fixedSlot_ok keyOut .never output (fun c dep q _ => FunctionOrder.neverProbe c dep q)
      i casts k q h

private def callModel {n : Nat} (start leftWidth : Nat) (fresh : start+1 < n)
    (input : Demand) (output : MonoTy) (left right : Assignment n) :
    Assignment n :=
  splice (callPrefix ⟨start,by omega⟩ ⟨start+1,fresh⟩ input output)
    (splice left right (start+2+leftWidth)) (start+2)

private theorem callModel_ok {n : Nat} (start leftWidth : Nat) (fresh : start+1<n)
    (input : Demand) (output : MonoTy) (left right : Assignment n)
    (lf : Intro.Compatible left) (rt : Intro.Compatible right) :
    Intro.Compatible (callModel start leftWidth fresh input output left right) :=
  splice_compatible _ _ _ (prefix_ok _ _ _ _) (splice_compatible _ _ _ lf rt)

private theorem callModel_in {n : Nat} (start leftWidth : Nat) (fresh : start+1<n)
    (input : Demand) (output : MonoTy) (left right : Assignment n) :
    callModel start leftWidth fresh input output left right .demand ⟨start,by omega⟩ = input := by
  have lt : start < start+2 := by omega
  simp [callModel,splice,callPrefix,lt]

private theorem callModel_out {n : Nat} (start leftWidth : Nat) (fresh : start+1<n)
    (input : Demand) (output : MonoTy) (left right : Assignment n) :
    callModel start leftWidth fresh input output left right .producer ⟨start+1,fresh⟩ = output := by
  have lt : start+1 < start+2 := by omega
  have diff : (⟨start+1,fresh⟩ : Fin n) ≠ ⟨start,by omega⟩ := by
    intro h
    have values := congrArg Fin.val h
    simp at values
  simp [callModel,splice,callPrefix,lt,diff,fixedSlot]

private theorem callModel_left {n : Nat} (start leftWidth : Nat) (fresh : start+1<n)
    (input : Demand) (output : MonoTy) (left right : Assignment n) :
    Agree left (callModel start leftWidth fresh input output left right) (start+2) leftWidth := by
  intro p i h₁ h₂
  have notHead := Nat.not_lt_of_ge h₁
  simp [callModel,splice,h₂,notHead]

private theorem callModel_right {n : Nat} (start leftWidth : Nat) (fresh : start+1<n)
    (input : Demand) (output : MonoTy) (left right : Assignment n) (rightWidth : Nat) :
    Agree right (callModel start leftWidth fresh input output left right)
      (start+2+leftWidth) rightWidth := by
  intro p i h₁ _
  have notLeft := Nat.not_lt_of_ge h₁
  have notHead : ¬i.val < start+2 := by omega
  simp [callModel,splice,notLeft,notHead]

private theorem transportNeeds {n : Nat} {a b : Assignment n} {locals : List Demand} {pair : Need n}
    (same : pair.2.subst a = pair.2.subst b) (old : Meets a locals pair) :
    Meets b locals pair := by
  unfold Meets at *
  rw [← same]
  exact old

private theorem model_transfer {n : Nat} {a b : Assignment n} {locals : List Demand} {packet : Packet n}
    (before : Model a locals packet) (coherent : Intro.Compatible b)
    (same : InterpretEq a b packet) : Model b locals packet :=
  ⟨coherent, fun c mem => (same.constraints c mem).mp (before.bounds c mem),
    fun pair mem => transportNeeds (same.demands pair mem) (before.needs pair mem)⟩

private theorem foldDemandCovered {n : Nat} (a : Assignment n) (input : Demand)
    (list : List (Ty (Fin n) .demand))
    (all : ∀ d ∈ list, ∀ (casts : CastTable) (k : Nat) (q : Probe),
      q.holdsAt casts k (d.subst a) → q.holdsAt casts k input) :
    ∀ (casts : CastTable) (k : Nat) (q : Probe),
      q.holdsAt casts k ((meet list).subst a) → q.holdsAt casts k input := by
  induction list with
  | nil => exact demandAnyCovered input
  | cons d ds ih =>
    cases ds with
    | nil => exact all d List.mem_cons_self
    | cons head tail =>
      intro c k q meets
      have pair := (Order.demand_inter_probes c (d.subst a) ((meet (head::tail)).subst a) k q).mp meets
      rcases pair with first | later
      · exact all d List.mem_cons_self c k q first
      · exact ih (fun need used => all need (List.mem_cons_of_mem _ used)) c k q later

theorem savedMeet {n : Nat} {a : Assignment n} {inputs : List Demand} {input : Demand}
    {packet : Packet n} (model : Model a (input::inputs) packet) :
    ∀ (k : Nat) (q : Probe),
      q.holdsAt CastTable.empty k ((meet (here packet.needs)).subst a) →
      q.holdsAt CastTable.empty k input := by
  apply foldDemandCovered
  intro d used
  obtain ⟨pair,mem,hit⟩ := List.mem_filterMap.mp used
  obtain ⟨index,need⟩ := pair
  cases index <;> simp at hit
  subst need
  obtain ⟨before,got,covered⟩ := model.needs (0,d) mem
  have eq : input = before := Option.some.inj got
  subst before
  exact covered

theorem leaveInput {n : Nat} {a : Assignment n} {inputs : List Demand} {input : Demand}
    {packet : Packet n} (model : Model a (input::inputs) packet) :
    Model a inputs ⟨.arrow (meet (here packet.needs)) packet.body,packet.bounds,outer packet.needs⟩ := by
  refine ⟨model.coherent,model.bounds,?_⟩
  intro pair used
  obtain ⟨older,mem,read⟩ := List.mem_filterMap.mp used
  obtain ⟨index,need⟩ := older
  cases index with
  | zero => simp at read
  | succ i =>
    simp at read
    subst pair
    exact model.needs (i+1,need) mem


private def sigModel {n : Nat} {s : Signature} (offset : Nat)
    (view : (p : Polarity) → Fin s.parameters → Ty Empty p) : Assignment n :=
  fun p i => if h : offset ≤ i.val ∧ i.val < offset+s.parameters then
    view p ⟨i.val-offset, by omega⟩ else .any

private theorem sigModel_ok {n : Nat} {s : Signature} (offset : Nat)
    (view : (p : Polarity) → Fin s.parameters → Ty Empty p)
    (good : Intro.Compatible view) :
    Intro.Compatible (sigModel (n := n) offset view) := by
  intro i casts k q h
  by_cases hIn : offset ≤ i.val ∧ i.val < offset+s.parameters
  · simp [sigModel,hIn] at h ⊢
    exact good ⟨i.val-offset,by omega⟩ casts k q h
  · simp [sigModel,hIn] at h ⊢
    exact Intro.anyCompatible i casts k q h

private theorem sigModel_type {n : Nat} (s : Signature) (offset : Nat)
    (room : offset+s.parameters ≤ n)
    (view : (p : Polarity) → Fin s.parameters → Ty Empty p) :
    (renamedSignature s offset room).subst (sigModel offset view) =
      (s.body.toTy .producer).subst view := by
  let f : Fin s.parameters → Fin n := fun i => ⟨offset+i.val,by have h := i.isLt; omega⟩
  change ((s.body.toTy .producer).subst (fun _ i => .param (f i))).subst _ = _
  rw [Apply.subst_rename f (sigModel offset view)]
  congr 1
  funext p i
  have hi := i.isLt
  have good : offset ≤ offset+i.val ∧ offset+i.val < offset+s.parameters := by omega
  simp [sigModel,f,good]

private theorem completeCall {n : Nat} {a : Assignment n} {locals : List Demand}
    (fn : Packet n) (keyIn keyOut : Fin n) (input : Demand) (output : MonoTy)
    (inEq : a .demand keyIn = input) (outEq : a .producer keyOut = output)
    (active : Model a locals fn)
    (fType : Subtype (fn.body.subst a) (.arrow input output))
    (extra : List (Bound (Fin n))) (uses : List (Need n))
    (otherBounds : ∀ b ∈ extra, Apply.Holds a b)
    (otherNeeds : ∀ pair ∈ uses, Meets a locals pair) :
    Model a locals (call fn keyIn keyOut extra uses) := by
  refine ⟨active.coherent,?_,?_⟩
  · intro bd called
    rcases List.mem_cons.mp called with own | inherited
    · subst bd
      change Subtype (fn.body.subst a) (.arrow (a .demand keyIn) (a .producer keyOut))
      rw [inEq,outEq]
      exact fType
    · rcases List.mem_append.mp inherited with fromFn | fromArg
      · exact active.bounds _ fromFn
      · exact otherBounds _ fromArg
  · intro needed called
    rcases List.mem_append.mp called with onArg | onFn
    · exact otherNeeds _ onArg
    · exact active.needs _ onFn

open Yulang.Goal.ConstraintLanguage

private def Coverage (env : Env) (bank n : Nat) (bindings : List Binding)
    (expr : Expr) : {p : Polarity} → Ty Empty p → Prop
  | .producer, out =>
    ∀ (locals : List Demand), bindings = context env locals →
      ∀ start (pack : Packet n), emit env.locals bank n locals.length start expr = some pack →
        ∃ a, Model a locals pack ∧ Subtype (pack.body.subst a) out
  | .demand, need =>
    ∀ (locals : List Demand), bindings = context env locals →
      ∀ start (pack : Packet n), emit env.locals bank n locals.length start expr = some pack →
        producerArgumentRoot locals.length expr = true →
        ∃ a, Model a locals pack ∧ Accepts CastTable.empty (pack.body.subst a) need

private def RowCoverage (env : Env) (bank n : Nat) (bindings : List Binding)
    (fields : List (Nat × Expr)) (out : RecordTy Empty .producer) : Prop :=
  ∀ (locals : List Demand), bindings = context env locals →
    ∀ start (row : RowPacket n), emitRow env.locals bank n locals.length start fields = some row →
      ∃ a, Model a locals row.asValue ∧ RecordOrder.Pairs (row.shape.subst a) out

private theorem ambientVar (env : Env) {locals : List Demand} {i : Nat} {d : Demand} {b : Binding}
    (declared : (context env locals)[i]? = some b)
    (isAmbient : ¬i < locals.length) (actual : BindingTyping env.enums b d) : False := by
  cases whereIs : env.locals[i-locals.length]? with
  | none =>
    have lt := Nat.le_of_not_gt isAmbient
    unfold context at declared
    rw [List.getElem?_append_right (by simpa using lt),List.length_map,
      List.getElem?_map,whereIs] at declared
    cases declared
  | some sig =>
    have eq := Option.some.inj (declared.symm.trans (lookupOuter env locals isAmbient whereIs))
    subst b
    cases actual

private theorem projection_model (env : Env) (bank n : Nat)
    (bankEnough : ∀ s ∈ env.locals, s.parameters ≤ bank) (locals : List Demand)
    (start : Nat) (room : start < n) (source : Expr) (label : Nat)
    (type : MonoTy) (prior : Packet n) (a : Lexical.Assignment n)
    (produced : emit env.locals bank n locals.length (start+1) source = some prior)
    (before : Model a locals prior)
    (below : Subtype (prior.body.subst a) (.record (.cons label type .nil))) :
    ∃ updated, Model updated locals (projection label ⟨start,room⟩ prior) ∧
      updated .producer ⟨start,room⟩ = type := by
  let key : Fin n := ⟨start,room⟩
  let front := fixedSlot key .never type
  let updated := splice front a (start+1)
  have stable : InterpretEq a updated prior := emit_locality env bank n bankEnough
    _ _ source locals.length (start+1) prior produced (by
      intro mode i low high
      have right := Nat.not_lt_of_ge low
      simp [updated,splice,right])
  have coherent : Intro.Compatible updated :=
    splice_compatible front a (start+1)
      (fixedSlot_ok key .never type (fun casts k q _ => FunctionOrder.neverProbe casts k q))
      before.coherent
  have still := model_transfer before coherent stable
  have here : updated .producer key = type := by
    have hi : key.val < start+1 := by change start<start+1; omega
    simp [updated,splice,hi,front,fixedSlot]
  refine ⟨updated,⟨coherent,?_,still.needs⟩,?_⟩
  · intro b included
    rcases List.mem_cons.mp included with first | rest
    · subst b
      change Subtype (prior.body.subst updated)
        (.record (.cons label (updated .producer key) .nil))
      rw [here,← stable.result]
      exact below
    · exact still.bounds _ rest
  · exact here

/-- Every declarative derivation in the emitted lexical fragment is covered
by an instance of its generated packet, up to precisely frozen producer
subtyping. This is about the finite model set, not the fast witness pass. -/
private theorem coverageTyped (env : Env) (bank n : Nat)
    (bankEnough : ∀ s ∈ env.locals, s.parameters ≤ bank)
    {ctx : List Binding} {expr : Expr} {p : Polarity} {type : Ty Empty p}
    (typed : LocalTyping env.enums ctx expr type) : Coverage env bank n ctx expr type := by
  apply LocalTyping.rec (motive_1 := fun bindings expr {_} type _ =>
    Coverage env bank n bindings expr type)
    (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun scope fields row _ => RowCoverage env bank n scope fields row)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case var =>
    intro mode bindings i b type declared boundRead _
    cases mode with
    | demand =>
      intro locals aligned start pack emitted root
      have external : ¬ i < locals.length := Nat.not_lt_of_ge (of_decide_eq_true root)
      rw [aligned] at declared
      exact False.elim (ambientVar env declared external boundRead)
    | producer =>
      intro locals aligned start pack emitted
      rw [aligned] at declared
      by_cases localUse : i < locals.length
      · by_cases room : start < n
        · simp [emit,localUse,room] at emitted
          subst pack
          let input := locals[i]
          have loc : locals[i]? = some input := List.getElem?_eq_getElem localUse
          have eq := Option.some.inj (declared.symm.trans (lookupLocal env loc))
          subst b
          cases boundRead with
          | parameter directly =>
            let j : Fin n := ⟨start,room⟩
            let model := fixedSlot j input type
            refine ⟨model,⟨fixedSlot_ok j input type directly,by simp,?_⟩,?_⟩
            · intro pair used
              have only := List.mem_singleton.mp used
              subst pair
              refine ⟨input,loc,?_⟩
              intro casts k q h
              change q.holdsAt casts k (model .demand j) at h
              simpa [model,fixedSlot] using h
            · change Subtype (model .producer j) type
              simpa [model,fixedSlot] using Order.subtype_refl type
        · simp [emit,localUse,room] at emitted
      · cases whereIs : env.locals[i-locals.length]? with
        | none => simp [emit,localUse,whereIs] at emitted
        | some sig =>
          by_cases room : start+sig.parameters ≤ n
          · simp [emit,localUse,whereIs,room] at emitted
            subst pack
            have eq := Option.some.inj (declared.symm.trans (lookupOuter env locals localUse whereIs))
            subst b
            cases boundRead with
            | signature inst =>
              obtain ⟨a,comp,_,ret⟩ := inst
              refine ⟨sigModel start a,⟨sigModel_ok start a comp,by simp,by simp⟩,?_⟩
              change Subtype ((renamedSignature sig start room).subst (sigModel start a)) type
              rw [sigModel_type sig start room a]
              rw [ret]
              exact Order.subtype_refl _
          · simp [emit,localUse,whereIs,room] at emitted
  case lit =>
    intro bindings l locals aligned start pack hit
    simp [emit] at hit
    subst pack
    refine ⟨allAny,⟨Intro.anyCompatible,by simp,by simp⟩,?_⟩
    cases l <;> exact Order.subtype_refl _
  case lam =>
    intro bindings input out body _ ih locals aligned start pack hit
    cases found : emit env.locals bank n (locals.length+1) start body with
    | none => simp [emit,found] at hit
    | some prior =>
      simp [emit,found] at hit
      subst pack
      have ctx' : .parameter input :: bindings = context env (input::locals) := by
        rw [aligned]
        rfl
      obtain ⟨a,claim,low⟩ := ih (input::locals) ctx' start prior found
      refine ⟨a,leaveInput claim,?_⟩
      exact Order.subtype_trans
        (FunctionOrder.arrow_domain (prior.body.subst a) (savedMeet claim))
        (FunctionOrder.arrow_result low input)
  case app =>
    intro bindings ef ea input output ft atD fModel aModel locals aligned start pack hit
    by_cases skip : unsupportedArg locals.length ea = true
    · simp [emit,skip] at hit
    · by_cases fresh : start+1<n
      · let ik : Fin n := ⟨start,by omega⟩
        let ok : Fin n := ⟨start+1,fresh⟩
        cases done : emit env.locals bank n locals.length (start+2) ef with
        | none => simp [emit,skip,fresh,done] at hit
        | some f =>
          obtain ⟨left,leftOK,leftType⟩ := fModel locals aligned (start+2) f done
          let widthF := slots bank ef
          cases argMode : localPath locals.length ea with
          | some index =>
            have asPack : call f ik ok [] [(index,FieldDemand.pull ea (.param ik))] = pack := by
              simpa [emit,skip,fresh,done,argMode,ik,ok] using hit
            subst pack
            let joined := callModel start widthF fresh input output left allAny
            have same : InterpretEq left joined f :=
              emit_locality env bank n bankEnough _ _ ef locals.length _ f done
                (callModel_left start widthF fresh _ _ _ _)
            have current : Model joined locals f := model_transfer leftOK
              (callModel_ok _ _ fresh _ _ _ _ leftOK.coherent Intro.anyCompatible) same
            have inEq : joined .demand ik = input := callModel_in start widthF fresh _ _ _ _
            have outEq : joined .producer ok = output := callModel_out start widthF fresh _ _ _ _
            obtain ⟨rootIs,lt⟩ := localPath_spec argMode
            let owner := locals[index]
            have exactSlot : locals[index]? = some owner := List.getElem?_eq_getElem lt
            have inEnv : bindings[index]? = some (.parameter owner) := by
              rw [aligned]
              exact lookupLocal env exactSlot
            have onRoot := (FieldDemand.check_root_iff env.enums bindings ea input).mp atD
            rw [rootIs] at onRoot
            have direct := (CastExtension.parameter_check_iff env.enums bindings index owner
              (FieldDemand.pull ea input) inEnv).mp onRoot
            refine ⟨joined, ?_, ?_⟩
            · apply completeCall f ik ok input output inEq outEq current
              · rw [← same.result]
                exact leftType
              · simp
              · intro pair used
                have eq := List.mem_singleton.mp used
                subst pair
                refine ⟨owner,exactSlot,?_⟩
                intro casts k q ready
                change q.holdsAt casts k ((FieldDemand.pull ea (.param ik)).subst joined) at ready
                rw [FieldDemand.pull_subst] at ready
                change q.holdsAt casts k (FieldDemand.pull ea (joined .demand ik)) at ready
                rw [inEq] at ready
                exact direct casts k q ready
            · change Subtype (joined .producer ok) output
              rw [outEq]
              exact Order.subtype_refl _
          | none =>
            cases other : emit env.locals bank n locals.length (start+2+slots bank ef) ea with
            | none => simp [emit,skip,fresh,done,argMode,other] at hit
            | some ap =>
              have asPack : call f ik ok (.accepts ap.body (.param ik) :: ap.bounds) ap.needs = pack := by
                simpa [emit,skip,fresh,done,argMode,other,ik,ok] using hit
              subst pack
              have anchored := anchored_arg_of_none argMode (Bool.eq_false_iff.mpr skip)
              obtain ⟨right,rightOK,rightType⟩ := aModel locals aligned (start+2+widthF) ap other anchored
              let joined := callModel start widthF fresh input output left right
              have sameF : InterpretEq left joined f :=
                emit_locality env bank n bankEnough _ _ ef locals.length _ f done
                  (callModel_left start widthF fresh _ _ _ _)
              have sameA : InterpretEq right joined ap :=
                emit_locality env bank n bankEnough _ _ ea locals.length _ ap other
                  (callModel_right start widthF fresh _ _ _ _ _)
              have compatible : Intro.Compatible joined :=
                callModel_ok _ _ fresh _ _ _ _ leftOK.coherent rightOK.coherent
              have l := model_transfer leftOK compatible sameF
              have r := model_transfer rightOK compatible sameA
              have inEq : joined .demand ik = input := callModel_in start widthF fresh _ _ _ _
              have outEq : joined .producer ok = output := callModel_out start widthF fresh _ _ _ _
              refine ⟨joined, ?_, ?_⟩
              · apply completeCall f ik ok input output inEq outEq l
                · rw [← sameF.result]
                  exact leftType
                · intro bd mem
                  rcases List.mem_cons.mp mem with own | inherited
                  · subst bd
                    change Accepts CastTable.empty (ap.body.subst joined) (joined .demand ik)
                    rw [← sameA.result,inEq]
                    exact rightType
                  · exact r.bounds _ inherited
                · exact r.needs
              · change Subtype (joined .producer ok) output
                rw [outEq]
                exact Order.subtype_refl _
      · simp [emit,skip,fresh] at hit
  case subsume =>
    intro _ e _ _ _ low ih locals aligned start packet hit
    obtain ⟨a,models,smaller⟩ := ih locals aligned start packet hit
    exact ⟨a,models,Order.subtype_trans smaller low⟩
  case check =>
    intro _ e _ demand _ fit ih locals aligned start packet hit root
    obtain ⟨a,models,smaller⟩ := ih locals aligned start packet hit
    exact ⟨a,models,smaller CastTable.empty demand fit⟩
  case letValue =>
    intro p scope rhs type body out _ _ _ _ _
    cases p <;> intro locals aligned start pack hit <;> simp [emit] at hit
  case letMono =>
    intro p scope rhs type body out _ _ _ _
    cases p <;> intro locals aligned start pack hit <;> simp [emit] at hit
  case field =>
    intro p bindings source label type original ih
    cases p with
    | demand =>
      intro locals aligned start pack got root
      by_cases room : start<n
      · cases produced : emit env.locals bank n locals.length (start+1) source with
        | none => simp [emit,room,produced] at got
        | some prior =>
          simp [emit,room,produced] at got
          subst pack
          obtain ⟨a,before,enters⟩ := ih locals aligned (start+1) prior produced root
          obtain ⟨payload,below,observes⟩ := Records.reveal_demanded_field _ label type enters
          obtain ⟨u,model,here⟩ := projection_model env bank n bankEnough locals start room
            source label payload prior a produced before below
          refine ⟨u,model,?_⟩
          change Accepts CastTable.empty (u .producer ⟨start,room⟩) type
          rw [here]
          exact observes
      · simp [emit,room] at got
    | producer =>
      intro locals aligned start pack got
      by_cases room : start<n
      · cases produced : emit env.locals bank n locals.length (start+1) source with
        | none => simp [emit,room,produced] at got
        | some prior =>
          simp [emit,room,produced] at got
          subst pack
          obtain ⟨a,before,below⟩ := ih locals aligned (start+1) prior produced
          obtain ⟨u,model,here⟩ := projection_model env bank n bankEnough locals start room
            source label type prior a produced before below
          refine ⟨u,model,?_⟩
          change Subtype (u .producer ⟨start,room⟩) type
          rw [here]
          exact Order.subtype_refl _
      · simp [emit,room] at got
  case record =>
    intro scope fields type _ ih locals aligned start pack hit
    cases got : emitRow env.locals bank n locals.length start fields with
    | none => simp [emit,got] at hit
    | some row =>
      simp [emit,got] at hit
      subst pack
      obtain ⟨a, model, pairs⟩ := ih locals aligned start row got
      exact ⟨a,model,RecordOrder.covariant pairs⟩
  case nil =>
    intro scope locals aligned start row hit
    simp [emitRow] at hit
    subst row
    exact ⟨allAny,⟨Intro.anyCompatible,by simp [RowPacket.asValue,rowNil],
      by simp [RowPacket.asValue,rowNil]⟩,by simp [rowNil,RecordOrder.Pairs,CastExtension.fieldAt]⟩
  case cons =>
    intro scope value type fields target label _ _ valueIH rowIH locals aligned start row hit
    cases front : emit env.locals bank n locals.length start value with
    | none => simp [emitRow,front] at hit
    | some head =>
      cases back : emitRow env.locals bank n locals.length (start+slots bank value) fields with
      | none => simp [emitRow,front,back] at hit
      | some tail =>
        simp [emitRow,front,back] at hit
        subst row
        obtain ⟨a,headModel,headBelow⟩ := valueIH locals aligned start head front
        obtain ⟨b,tailModel,tailPairs⟩ := rowIH locals aligned (start+slots bank value) tail back
        let joined := splice a b (start+slots bank value)
        have joinedOk : Intro.Compatible joined := splice_compatible _ _ _ headModel.coherent tailModel.coherent
        have blocks := splice_adjacent a b start (slots bank value) (slotsRow bank fields)
        have left := emit_locality env bank n bankEnough a joined value locals.length start head front blocks.1
        have right := emitRow_locality env bank n bankEnough b joined fields locals.length
          (start+slots bank value) tail back blocks.2
        have headNow := model_transfer headModel joinedOk left
        have tailNow := model_transfer tailModel joinedOk right
        have rowEq : tail.shape.subst b = tail.shape.subst joined := by
          have results := right.result
          change Ty.record (tail.shape.subst b) = Ty.record (tail.shape.subst joined) at results
          injection results
        refine ⟨joined,⟨joinedOk,?_,?_⟩,?_⟩
        · intro c hc
          change c ∈ head.bounds ++ tail.bounds at hc
          rcases List.mem_append.mp hc with used | used
          · exact headNow.bounds _ used
          · exact tailNow.bounds _ used
        · intro d hd
          change d ∈ head.needs ++ tail.needs at hd
          rcases List.mem_append.mp hd with used | used
          · exact headNow.needs _ used
          · exact tailNow.needs _ used
        · change RecordOrder.Pairs (.cons label (head.body.subst joined) (tail.shape.subst joined))
            (.cons label type target)
          rw [← left.result,← rowEq]
          exact RecordOrder.consCovariant label headBelow tailPairs
  case ctor =>
    intro scope family tag decl args _ _ locals aligned start pack hit
    simp [emit] at hit
  case caseE =>
    intro scope scrutinee input arms output _ _ _ _ _ _ locals aligned start pack hit
    simp [emit] at hit

/-- Covers every declarative type by an instance below it, even when
the public dispatcher uses a separate route for this root constructor. -/
theorem core_packet_covers (env : Env) (expr : Expr) (scheme : Scheme) (target : MonoTy)
    (generated : generateCore env expr = some scheme) (typed : Typing env expr target) :
    ∃ t, scheme.Instance t ∧ Subtype t target := by
  have live := coverageTyped env (Intro.signatureCapacity env.locals)
    (slots (Intro.signatureCapacity env.locals) expr) Intro.le_signatureCapacity typed
  unfold generateCore at generated
  cases form : emit env.locals (Intro.signatureCapacity env.locals)
      (slots (Intro.signatureCapacity env.locals) expr) 0 0 expr with
  | none => simp [form] at generated
  | some pack =>
    by_cases noNeeds : pack.needs.isEmpty = true
    · simp [form,noNeeds] at generated
      subst scheme
      obtain ⟨a,model,lower⟩ := live [] rfl 0 pack form
      exact ⟨pack.body.subst a,⟨a,model.coherent,fun b hb => by
        cases b <;> exact model.bounds _ hb,rfl⟩,lower⟩
    · simp [form,noNeeds] at generated

theorem lexical_packet_covers (env : Env) (expr : Expr) (scheme : Scheme) (target : MonoTy)
    (generated : generate env expr = some scheme) (typed : Typing env expr target) :
    ∃ t, scheme.Instance t ∧ Subtype t target := by
  cases routed : deferredRoot expr with
  | true => simp [generate,routed] at generated
  | false =>
    exact core_packet_covers env expr scheme target
      ((generate_eq_core _ _ routed).symm.trans generated) typed

/-- One emission and the common solver, with no interpretation of an
unknown result as rejection. This does not change public return schemes. -/
def decideGeneratedCore (env : Env) (expr : Expr) : Option Bool :=
  (generateCore env expr).bind ConstraintLanguage.checkWrittenOutputGraph

theorem decide_generated_core_exact (env : Env) (expr : Expr) (answer : Bool)
    (read : decideGeneratedCore env expr = some answer) :
    answer = true ↔ ∃ t, Typing env expr t := by
  unfold decideGeneratedCore at read
  cases emitted : generateCore env expr with
  | none => simp [emitted] at read
  | some scheme =>
    have tested : ConstraintLanguage.checkWrittenOutputGraph scheme = some answer := by
      simpa [emitted] using read
    have pin := ConstraintLanguage.check_written_output_graph_exact scheme answer tested
    exact pin.trans ⟨fun ⟨t,m⟩ => ⟨t,generated_core_sound env expr scheme emitted t m⟩,
      fun ⟨t,h⟩ => by
        obtain ⟨u,m,_⟩ := core_packet_covers env expr scheme t emitted h
        exact ⟨u,m⟩⟩

/-- At a positive common decision, keep the emission itself, not an
arbitrarily selected instance or a normalized set of constraints. -/
def checkedCore (env : Env) (expr : Expr) : Option Scheme := do
  let scheme ← generateCore env expr
  if ConstraintLanguage.checkWrittenOutputGraph scheme == some true then some scheme else none

theorem checked_core_spec (env : Env) (expr : Expr) (scheme : Scheme)
    (returned : checkedCore env expr = some scheme) :
    (∃ t, scheme.Instance t) ∧
    (∀ t, scheme.Instance t → Typing env expr t) ∧
    (∀ t, Typing env expr t → ∃ u, scheme.Instance u ∧ Subtype u t) := by
  cases emitted : generateCore env expr with
  | none => simp [checkedCore,emitted] at returned
  | some packet =>
    cases yes : ConstraintLanguage.checkWrittenOutputGraph packet with
    | none => simp [checkedCore,emitted,yes] at returned
    | some answer =>
      cases answer with
      | false => simp [checkedCore,emitted,yes] at returned
      | true =>
        have same : packet = scheme := by simpa [checkedCore,emitted,yes] using returned
        subst packet
        exact ⟨(ConstraintLanguage.check_written_output_graph_exact _ _ yes).mp rfl,
          fun t m => generated_core_sound env expr scheme emitted t m,
          fun t h => core_packet_covers env expr scheme t emitted h⟩

theorem lexical_witness_covers (env : Env) (expr : Expr) (scheme : Scheme) (target : MonoTy)
    (returned : LexicalWitness.run env expr = some scheme) (typed : Typing env expr target) :
    ∃ t, scheme.Instance t ∧ Subtype t target := by
  unfold LexicalWitness.run at returned
  cases found : generate env expr with
  | none => simp [found] at returned
  | some packet =>
    by_cases yes : LexicalWitness.hasWitness packet = true
    · simp [found,yes] at returned
      subst scheme
      exact lexical_packet_covers env expr packet target found typed
    · simp [found,yes] at returned

end Yulang.Goal.LexicalCoverage
