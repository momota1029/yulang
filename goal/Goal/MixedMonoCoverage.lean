import Goal.MixedMonoModels

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MixedMono

open Lexical LexicalLocality SharedMono SharedMonoCoverage

private def Admissible {n : Nat} (frames : List (Frame n)) (source : Expr) : Polarity → Prop
  | .producer => True
  | .demand => tailInput (frames.map Frame.isInput) source = false

def BoundedRoot.Covers (origin : BoundedRoot) (env : Env) : Prop :=
  ∀ e s, origin = some (e,s) →
    (∀ t, Typing env e t → ∃ u, s.Instance u ∧ Subtype u t) ∧
    (∀ d, LocalTyping env.enums (env.locals.map Binding.signature) e d →
      ∃ u, s.Instance u ∧ Accepts CastTable.empty u d)

protected theorem BoundedRoot.Covers.empty (env : Env) : BoundedRoot.Covers none env :=
  fun _ _ impossible => nomatch impossible

theorem bounded_install {n : Nat} (rhs : Scheme) (start : Nat) (room : start+rhs.parameters≤n)
    (base : Assignment n) (ok : Intro.Compatible base) (limit : Nat) (after : limit≤start)
    (locals : List Demand) (ty : MonoTy) (member : rhs.Instance ty) :
    ∃ a, Model base a limit (boundedPacket rhs start room) locals ∧
      (boundedPacket rhs start room).body.subst a = ty := by
  obtain ⟨assignment,compatible,holds,rfl⟩ := member
  let a := insertRead base assignment start
  have exactSlots : (fun p i => a p (boundedShift start room i)) = assignment := by
    funext p j
    simp [a,insertRead,boundedShift]
  refine ⟨a,⟨insert_ok base assignment start ok compatible,?_,
    insert_kept base assignment start limit after,by simp [boundedPacket]⟩,?_⟩
  · apply (bounded_rows rhs start room a).mpr
    rw [exactSlots]
    intro b mem
    cases b <;> exact holds _ mem
  · rw [bounded_body,exactSlots]

private def Covered (env : Env) (origin : BoundedRoot) (bank n : Nat) (ctx : List Binding) (expr : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | p, target =>
    ∀ (frames : List (Frame n)) (locals : List Demand) (base : Assignment n)
      (limit start : Nat) (pack : Packet n),
      ScopeAt env origin base locals frames ctx → limit≤start → Intro.Compatible base →
      FrameStability frames base limit → MixedMono.emit env bank frames start expr = some pack →
      Admissible frames expr p → ∃ a, Model base a limit pack locals ∧ Result a pack target

private def CoveredRows (env : Env) (origin : BoundedRoot) (bank n : Nat) (ctx : List Binding)
    (expr : List (Nat × Expr)) (target : RecordTy Empty .producer) : Prop :=
  ∀ (frames : List (Frame n)) (locals : List Demand) (base : Assignment n)
    (limit start : Nat) (pack : RowPacket n),
    ScopeAt env origin base locals frames ctx → limit≤start → Intro.Compatible base →
    FrameStability frames base limit → MixedMono.emitRows env bank frames start expr = some pack →
    ∃ a, Model base a limit pack.asValue locals ∧ RecordOrder.Pairs (pack.shape.subst a) target

private theorem lowerHead {enums : List EnumDecl} {ctx : List Binding} {term : Expr}
    {lo hi : MonoTy} {p : Polarity} {type : Ty Empty p}
    (below : Subtype lo hi) (before : LocalTyping enums (.mono hi::ctx) term type) :
    LocalTyping enums (.mono lo::ctx) term type := by
  apply LiteralLet.transport before (.cons (.direct ?_) (LiteralLet.sameContext _ _))
  intro p t scope ix found inst
  cases inst
  exact LocalTyping.subsume (LocalTyping.var found BindingTyping.mono) below

private theorem polyHead {enums : List EnumDecl} {ctx : List Binding} {term rhs : Expr}
    {value : MonoTy} {p : Polarity} {ty : Ty Empty p}
    (produced : LocalTyping enums ctx rhs value)
    (before : LocalTyping enums (.mono value::ctx) term ty) :
    LocalTyping enums (.poly rhs ctx::ctx) term ty := by
  apply LiteralLet.transport before (.cons (.direct ?_) (LiteralLet.sameContext _ _))
  intro p t scope ix found inst
  cases inst
  exact LocalTyping.var found (BindingTyping.poly produced)

private def CoveredUpTo (env : Env) (origin : BoundedRoot) (bank n bound : Nat) : Prop :=
  ∀ (ctx : List Binding) (expr : Expr) {p : Polarity} {type : Ty Empty p},
    sizeOf expr ≤ bound →
    LocalTyping env.enums ctx expr type → Covered env origin bank n ctx expr type

private theorem codeMatch_unique {enums : List EnumDecl} {pat : Pattern} {left right : List MonoTy}
    (mode : Option Nat) (root : MonoTy)
    (l : ClosedCase.Matches enums (caseInput mode root) pat left)
    (r : ClosedCase.Matches enums (caseInput mode root) pat right) : left = right := by
  cases pat with
  | wildcard => exact l.trans r.symm
  | bind => exact l.trans r.symm
  | ctor f t k =>
    rcases l with ⟨_,decl,args,seen,tag,types,_⟩
    rcases r with ⟨_,decl',args',seen',tag',types',_⟩
    rw [seen] at seen'
    cases seen'
    rw [tag] at tag'
    cases tag'
    exact types.trans types'.symm

private theorem lowerDefaultArms {enums : List EnumDecl} {ctx : List Binding}
    {arms : List (Pattern × Expr)} {low high out : MonoTy}
    (allDefault : firstFamily arms = none)
    (below : Subtype low high) (before : ArmsTyping enums ctx high arms out) :
    ArmsTyping enums ctx low arms out := by
  induction arms with
  | nil => exact ArmsTyping.nil
  | cons arm tail ih =>
    rcases arm with ⟨p,e⟩
    rcases default_pat allDefault (pat := p) (body := e) List.mem_cons_self with rfl | rfl
    · have tailDefault : firstFamily tail = none := allDefault
      cases before with
      | cons ready body remaining =>
        change _ = [high] at ready
        subst_vars
        exact ArmsTyping.cons (pattern := .bind) (locals := [low]) rfl (lowerHead below body)
          (ih tailDefault remaining)
    · have tailDefault : firstFamily tail = none := allDefault
      cases before with
      | cons ready body remaining =>
        change _ = [] at ready
        subst_vars
        exact ArmsTyping.cons (pattern := .wildcard) (locals := []) rfl body (ih tailDefault remaining)

private theorem cover_arms (env : Env) (origin : BoundedRoot) (bank n bound : Nat) (mode : Option Nat)
    (root : Ty (Fin n) .producer)
    (enough : ∀ s ∈ env.locals, s.parameters≤bank)
    (smaller : ∀ k<bound, CoveredUpTo env origin bank n k)
    (arms : List (Pattern × Expr)) (sizes : ∀ e ∈ arms, sizeOf e.2 < bound)
    (ctx : List Binding) (out : MonoTy)
    (frames : List (Frame n)) (locals : List Demand) (base : Assignment n) (limit start : Nat)
    (packet : Packet n) (scope : ScopeAt env origin base locals frames ctx) (ok : Intro.Compatible base)
    (stable : FrameStability (.mono root::frames) base limit) (later : limit≤start)
    (typed : ArmsTyping env.enums ctx (caseInput mode (root.subst base)) arms out)
    (built : emitArms env bank frames mode root start arms = some packet) :
    ∃ a, Model base a limit packet locals ∧ Subtype (packet.body.subst a) out := by
  induction arms generalizing base limit start packet with
  | nil =>
    simp [emitArms] at built
    subst packet
    exact ⟨base,⟨ok,by simp [BoundModel],fun _ _ _ => rfl,by simp⟩,Order.never_is_bottom _⟩
  | cons item tail ih =>
    rcases item with ⟨pat,body⟩
    cases chosen : armCodes env mode pat with
    | none => simp [emitArms,chosen] at built
    | some codes =>
      let armFrames := codeFrames root codes ++ frames
      cases head : emit env bank armFrames start body with
      | none => simp [emitArms,chosen,armFrames,head] at built
      | some left =>
        let cut := start+width bank body
        cases rest : emitArms env bank frames mode root cut tail with
        | none => simp [emitArms,chosen,cut,rest] at built
        | some right =>
          simp [emitArms,chosen,armFrames,head,cut,rest] at built
          subst packet
          have source : LocalTyping env.enums ((codeTypes (root.subst base) codes).map Binding.mono++ctx) body out := by
            cases typed with
            | cons fit check _ =>
              have same := codeMatch_unique mode (root.subst base) fit
                (armCodes_matches env mode pat (root.subst base) codes chosen)
              rwa [same] at check
          have restrict (a b : Assignment n) (ka : Kept base a limit) (kb : Kept base b limit) :
              SameFrames a b frames := fun t h => stable a b ka kb t (List.mem_cons_of_mem _ h)
          have rootEq (a b : Assignment n) (ka : Kept base a limit) (kb : Kept base b limit) :
              root.subst a = root.subst b := stable a b ka kb _ List.mem_cons_self
          have headStable : FrameStability armFrames base limit :=
            fun a b ka kb => (restrict a b ka kb).codes root (rootEq a b ka kb) codes
          obtain ⟨mid,mHead,lowHead⟩ := smaller (sizeOf body) (sizes (pat,body) List.mem_cons_self)
            _ body (Nat.le_refl _) source armFrames locals base limit start left (scope.codes root codes)
            later ok headStable head True.intro
          have carryScope := scope.interpret_eq (restrict base mid (fun _ _ _ => rfl) mHead.kept)
          have limitToCut : limit≤cut := by dsimp [cut]; omega
          have tailStable : FrameStability (.mono root::frames) mid cut :=
            fun a b ka kb => stable a b (kept_trans mHead.kept ka limitToCut) (kept_trans mHead.kept kb limitToCut)
          have restTyping : ArmsTyping env.enums ctx (caseInput mode (root.subst mid)) tail out := by
            rw [← rootEq base mid (fun _ _ _ => rfl) mHead.kept]
            cases typed with | cons _ _ remaining => exact remaining
          obtain ⟨final,mRest,lowRest⟩ := ih (fun item member => sizes item (List.mem_cons_of_mem _ member))
            mid cut cut right carryScope mHead.compatible tailStable (Nat.le_refl _) restTyping rest
          have kept := kept_trans mHead.kept mRest.kept limitToCut
          have keptHead := locality env bank enough mid final body armFrames start left head
            (headStable mid final mHead.kept kept) (fun p i lo hi => (mRest.kept p i hi).symm)
          have both := concatenate (transfer mHead mRest.compatible kept keptHead)
            (show Model base final limit right locals from ⟨mRest.compatible,mRest.bounds,kept,mRest.needs⟩)
          refine ⟨final,⟨both.compatible,both.bounds,both.kept,both.needs⟩,?_⟩
          change Subtype (.union (left.body.subst final) (right.body.subst final)) out
          exact (Order.union_is_join _ _ _).mpr ⟨by rw [← keptHead.result]; exact lowHead,lowRest⟩

private theorem case_coverage (env : Env) (origin : BoundedRoot) (bank n bound : Nat)
    (enough : ∀ s ∈ env.locals, s.parameters≤bank)
    (smaller : ∀ k<bound, CoveredUpTo env origin bank n k)
    (ctx : List Binding) (source : Expr) (input out : MonoTy) (arms : List (Pattern × Expr))
    (atSource : Covered env origin bank n ctx source input)
    (typed : ArmsTyping env.enums ctx input arms out)
    (sizes : ∀ e ∈ arms, sizeOf e.2 < bound)
    (frames : List (Frame n)) (locals : List Demand) (base : Assignment n) (limit start : Nat)
    (pack : Packet n) (scope : ScopeAt env origin base locals frames ctx) (ready : limit≤start)
    (good : Intro.Compatible base) (stable : FrameStability frames base limit)
    (found : (do
      let mode ← caseHead env arms
      let root ← emit env bank frames start source
      let children ← emitArms env bank frames mode root.body (start+width bank source) arms
      some (casePacket mode root children)) = some pack) :
    ∃ a, Model base a limit pack locals ∧ Subtype (pack.body.subst a) out := by
  cases nominal : caseHead env arms with
  | none => simp [nominal] at found
  | some mode =>
    cases left : emit env bank frames start source with
    | none => simp [nominal,left] at found
    | some root =>
      let cut := start+width bank source
      cases right : emitArms env bank frames mode root.body cut arms with
      | none => simp [nominal,left,cut,right] at found
      | some children =>
        simp [nominal,left,cut,right] at found
        subst pack
        obtain ⟨mid,rootModel,rootLow⟩ := atSource frames locals base limit start root scope ready good stable left True.intro
        have rootScope := scope.interpret_eq (stable base mid (fun _ _ _ => rfl) rootModel.kept)
        have limitToCut : limit≤cut := by dsimp [cut]; omega
        have stableCut := stable.afterRhs env bank enough rootModel.kept ready source root left
        have inputChecked : input = .nominal (mode.getD 0) ∨ mode = none := by
          cases mode with
          | none => exact Or.inr rfl
          | some family =>
            exact Or.inl (ClosedCase.input_family family (caseHead_nominal env arms family nominal) typed)
        have narrowed : ArmsTyping env.enums ctx (caseInput mode (root.body.subst mid)) arms out := by
          cases mode with
          | none => exact lowerDefaultArms (caseHead_default env arms nominal).1 rootLow typed
          | some f =>
            rcases inputChecked with equal | absent
            · subst input; exact typed
            · contradiction
        obtain ⟨final,armModel,below⟩ := cover_arms env origin bank n bound mode root.body enough smaller
          arms sizes ctx out frames locals mid cut cut children rootScope rootModel.compatible stableCut
          (Nat.le_refl _) narrowed right
        have kept := kept_trans rootModel.kept armModel.kept limitToCut
        have scopeEq := locality env bank enough mid final source frames start root left
          (stable mid final rootModel.kept kept) (fun p i lo hi => (armModel.kept p i hi).symm)
        have combined := concatenate (transfer rootModel armModel.compatible kept scopeEq)
          (show Model base final limit children locals from ⟨armModel.compatible,armModel.bounds,kept,armModel.needs⟩)
        cases mode with
        | none => exact ⟨final,combined,below⟩
        | some family =>
          refine ⟨final,⟨combined.compatible,?_,combined.kept,combined.needs⟩,below⟩
          intro edge member
          rcases List.mem_cons.mp member with rfl | rest
          · change Subtype (root.body.subst final) (.nominal family)
            rcases inputChecked with equal | absent
            · subst input
              rwa [← scopeEq.result]
            · contradiction
          · exact combined.bounds edge rest

private theorem coverStep {env : Env} (origin : BoundedRoot)
    (sourceCovers : origin.Covers env) (bank n : Nat)
    (bankEnough : ∀ s ∈ env.locals, s.parameters≤bank)
    (bound : Nat) (smaller : ∀ k<bound, CoveredUpTo env origin bank n k) : CoveredUpTo env origin bank n bound := by
  intro ctx expr p type big typed
  revert big
  apply LocalTyping.rec
    (motive_1 := fun scope e {_} t _ => sizeOf e ≤ bound → Covered env origin bank n scope e t)
    (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun scope fs row _ => sizeOf fs ≤ bound → CoveredRows env origin bank n scope fs row)
    (motive_4 := fun _ _ _ _ _ => True) (t := typed)
  all_goals try (intros; exact True.intro)
  case var =>
    intro mode ctx i binding ty looked raw _ big frames locals base limit start pack scope widthOk baseOk stable hit admiss
    cases f : frames[i]? with
    | some frame =>
      cases frame with
      | mono code =>
        have hbind := Option.some.inj (looked.symm.trans (scope.mono_read i code f))
        subst binding
        cases raw
        simp [MixedMono.emit,f] at hit
        subst pack
        exact ⟨base,⟨baseOk,by simp [BoundModel],fun _ _ _ => rfl,by simp⟩,Order.subtype_refl _⟩
      | captured count j =>
        obtain ⟨rhs,saved,iSource,owner,atCtx,positive,sourceForm,physical,found⟩ :=
          scope.captured_read i count j f
        have same := Option.some.inj (looked.symm.trans atCtx)
        subst binding
        cases raw with
        | poly typed =>
          by_cases room : start<n
          · simp [MixedMono.emit,f,room] at hit
            subst pack
            rw [sourceForm] at typed
            have models : ∃ v : MonoTy,
                (∀ (c : CastTable) (d : Nat) (q : Probe), q.holdsAt c d v → q.holdsAt c d owner) ∧
                (match mode with
                 | .producer => Subtype (CapturedConstant.constantType count v) ty
                 | .demand => Accepts CastTable.empty (CapturedConstant.constantType count v) ty) := by
              cases mode with
              | producer => exact CapturedConstant.captures env.enums count saved iSource owner physical ty typed
              | demand => exact CapturedConstant.captures_demand env.enums count positive saved iSource owner physical ty typed
            obtain ⟨v,guarantees,lower⟩ := models
            let key : Fin n := ⟨start,room⟩
            let answer := setView base key owner v
            have good := set_ok base key owner v baseOk guarantees
            refine ⟨answer,⟨good,by simp [BoundModel],set_kept key _ _ widthOk (fun _ _ _ => rfl),?_⟩,?_⟩
            · intro need present
              obtain rfl := List.mem_singleton.mp present
              refine ⟨owner,found,?_⟩
              intro c d q ready
              change q.holdsAt c d (answer .demand key) at ready
              simpa [answer,setView] using ready
            · have exactType : (CapturedConstant.constantType count (.param key)).subst answer =
                CapturedConstant.constantType count v := by
                rw [CapturedConstant.constantSubst]
                simp [Ty.subst,answer,setView]
              cases mode with
              | producer =>
                change Subtype ((CapturedConstant.constantType count (.param key)).subst answer) ty
                rwa [exactType]
              | demand =>
                change Accepts CastTable.empty ((CapturedConstant.constantType count (.param key)).subst answer) ty
                rwa [exactType]
          · simp [MixedMono.emit,f,room] at hit
      | encoded sig =>
        obtain ⟨rhs,captured,atCtx,code⟩ := scope.encoded_read i sig f
        have same := Option.some.inj (looked.symm.trans atCtx)
        subst binding
        cases raw with
        | poly source =>
          by_cases room : start+sig.parameters≤n ∧ sig.parameters≤bank
          · simp [MixedMono.emit,f,room] at hit
            subst pack
            have witness : ∃ u, sig.Instance u ∧
                (match mode with | .producer => Subtype u ty | .demand => Accepts CastTable.empty u ty) := by
              cases mode with
              | producer => exact ClosedValues.covers env rhs sig captured code ty source
              | demand => exact ClosedValues.covers_demand env rhs sig captured code ty source
            obtain ⟨u,⟨original,ok,_,instanceEq⟩,fact⟩ := witness
            let answer := insertRead base original start
            have physical : (renamedSignature sig start room.1).subst answer = u :=
              (insert_read sig base original start room.1).trans instanceEq
            refine ⟨answer,⟨insert_ok base original start baseOk ok,by simp [BoundModel],
              insert_kept base original start limit widthOk,by simp⟩,?_⟩
            cases mode <;> simpa only [Result,physical] using fact
          · simp [MixedMono.emit,f,room] at hit
      | bounded rhsScheme =>
        obtain ⟨rhs,authorized,atCtx⟩ := scope.bounded_read i rhsScheme f
        have same := Option.some.inj (looked.symm.trans atCtx)
        subst binding
        cases raw with
        | poly source =>
          by_cases room : start+rhsScheme.parameters≤n ∧ rhsScheme.parameters≤bank
          · simp [MixedMono.emit,f,room] at hit
            subst pack
            have witness : ∃ u, rhsScheme.Instance u ∧
                (match mode with
                 | .producer => Subtype u ty | .demand => Accepts CastTable.empty u ty) := by
              cases mode with
              | producer => exact (sourceCovers rhs rhsScheme authorized).1 ty source
              | demand => exact (sourceCovers rhs rhsScheme authorized).2 ty source
            obtain ⟨u,one,property⟩ := witness
            obtain ⟨answer,model,typed⟩ :=
              bounded_install rhsScheme start room.1 base baseOk limit widthOk locals u one
            refine ⟨answer,model,?_⟩
            cases mode <;> simpa only [Result,typed] using property
          · simp [MixedMono.emit,f,room] at hit
      | input j =>
        cases mode with
        | demand =>
          simp [Admissible,tailInput,List.getElem?_map,f,Frame.isInput] at admiss
        | producer =>
          obtain ⟨input,found,atCtx⟩ := scope.input_present i j f
          have hbind := Option.some.inj (looked.symm.trans atCtx)
          subst binding
          cases raw with
          | parameter promised =>
            by_cases room : start<n
            · simp [MixedMono.emit,f,room] at hit
              subst pack
              let key : Fin n := ⟨start,room⟩
              let answer := setView base key input ty
              have well := set_ok base key input ty baseOk (fun c k q h => promised c k q h)
              refine ⟨answer,⟨well,by simp [BoundModel],set_kept key _ _ widthOk
                (fun _ _ _ => rfl),?_⟩,?_⟩
              · intro used proof
                obtain rfl := List.mem_singleton.mp proof
                refine ⟨input,found,?_⟩
                intro c k q ready
                change q.holdsAt c k (answer .demand key) at ready
                simpa [answer,setView] using ready
              · change Subtype (answer .producer key) ty
                simpa [answer,setView] using Order.subtype_refl ty
            · simp [MixedMono.emit,f,room] at hit
    | none =>
      have eq := scope.ambient_read i f
      cases chosen : env.locals[i-frames.length]? with
      | none => simp [chosen,looked] at eq
      | some sig =>
        have fromSignature : ctx[i]? = some (.signature sig) := by simpa [chosen] using eq
        have bindingEq := Option.some.inj (looked.symm.trans fromSignature)
        subst binding
        cases raw with
        | signature instanceAt =>
          by_cases room : start+sig.parameters≤n
          · simp [MixedMono.emit,f,chosen,room] at hit
            subst pack
            obtain ⟨original,ok,_,rfl⟩ := instanceAt
            let answer := insertRead base original start
            refine ⟨answer,⟨insert_ok base original start baseOk ok,by simp [BoundModel],
              insert_kept base original start limit widthOk,by simp⟩,?_⟩
            change Subtype ((renamedSignature sig start room).subst answer) _
            rw [insert_read sig base original start room]
            exact Order.subtype_refl _
          · simp [MixedMono.emit,f,chosen,room] at hit
  case lit =>
    intro ctx value big frames locals base limit start pack scope widthOk baseOk stable hit _
    simp [MixedMono.emit] at hit
    subst pack
    refine ⟨base,⟨baseOk,by simp [BoundModel],fun _ _ _ => rfl,by simp⟩,?_⟩
    cases value <;> exact Order.subtype_refl _
  case lam =>
    intro ctx input out body _ ih big frames locals base limit start pack scope widthOk baseOk stable hit _
    cases built : MixedMono.emit env bank (pushInput frames) start body with
    | none => simp [MixedMono.emit,built] at hit
    | some before =>
      simp [MixedMono.emit,built] at hit
      subst pack
      obtain ⟨a,saved,lower⟩ := ih (by simp only [Expr.lam.sizeOf_spec] at big; omega) (pushInput frames) (input::locals) base limit start before
        (scope.lambda input) widthOk baseOk stable.shift built True.intro
      have old : LexicalCoverage.Model a (input::locals) before := ⟨saved.compatible,saved.bounds,saved.needs⟩
      have left := LexicalCoverage.leaveInput old
      exact ⟨a,⟨left.coherent,left.bounds,saved.kept,left.needs⟩,
        Order.subtype_trans (FunctionOrder.arrow_domain _ (LexicalCoverage.savedMeet old))
          (FunctionOrder.arrow_result lower input)⟩
  case letValue =>
    intro mode ctx rhs r body out value hR hB rIH bIH big frames locals base limit start pack scope later well stable got admiss
    cases recoded : valueFrame env bank frames rhs with
    | none => simp [MixedMono.emit,value,recoded] at got
    | some sig =>
      have continuation : MixedMono.emit env bank (sig::frames) start body = some pack :=
        by simpa [MixedMono.emit,value,recoded] using got
      have safe : Admissible (sig::frames) body mode := by
        cases mode with
        | producer => exact True.intro
        | demand =>
          have noInput := valueFrame_noInput env bank frames rhs sig recoded
          simpa [Admissible,noInput,tailInput] using admiss
      exact bIH (by simp only [Expr.letE.sizeOf_spec] at big; omega) _ locals base limit start pack
        (scope.adjoinValue rhs sig recoded).1 later well (stable.adjoinValue rhs sig recoded) continuation safe
  case letMono =>
    intro mode ctx rhs r body out hR hB rIH bIH big frames locals base limit start pack scope later well stable got admiss
    by_cases value : rhs.isValue = true
    · cases recoded : valueFrame env bank frames rhs with
      | none => simp [MixedMono.emit,value,recoded] at got
      | some sig =>
        have continuation : MixedMono.emit env bank (sig::frames) start body = some pack :=
          by simpa [MixedMono.emit,value,recoded] using got
        have safe : Admissible (sig::frames) body mode := by
          cases mode with
          | producer => exact True.intro
          | demand =>
            have noInput := valueFrame_noInput env bank frames rhs sig recoded
            simpa [Admissible,noInput,tailInput] using admiss
        have bodySmall : sizeOf body<bound := by simp only [Expr.letE.sizeOf_spec] at big; omega
        exact smaller (sizeOf body) bodySmall _ body (Nat.le_refl _) (polyHead hR hB) _ locals base limit
          start pack (scope.adjoinValue rhs sig recoded).1 later well
          (stable.adjoinValue rhs sig recoded) continuation safe
    · cases builtR : MixedMono.emit env bank frames start rhs with
      | none => simp [MixedMono.emit,value,builtR] at got
      | some lhs =>
        let cut := start+width bank rhs
        cases builtB : MixedMono.emit env bank (.mono lhs.body::frames) cut body with
        | none => simp [MixedMono.emit,value,builtR,cut,builtB] at got
        | some part =>
          simp [MixedMono.emit,value,builtR,cut,builtB] at got
          subst pack
          obtain ⟨middle,lhsModel,small⟩ := rIH (by simp only [Expr.letE.sizeOf_spec] at big; omega) frames locals base limit start lhs scope later well stable builtR True.intro
          have context := scope.interpret_eq (stable base middle (fun _ _ _ => rfl) lhsModel.kept)
          have newScope := ScopeAt.computed (code := lhs.body) context
          have nextStable := stable.afterRhs env bank bankEnough lhsModel.kept later rhs lhs builtR
          have safe : Admissible (.mono lhs.body::frames) body mode := by
            cases mode with
            | producer => exact True.intro
            | demand => exact admiss
          have possible := lowerHead small hB
          have bodySmall : sizeOf body < bound := by simp only [Expr.letE.sizeOf_spec] at big; omega
          obtain ⟨finish,bodyModel,lower⟩ := smaller (sizeOf body) bodySmall _ body (Nat.le_refl _)
            possible _ locals middle cut cut part newScope (Nat.le_refl _) lhsModel.compatible nextStable builtB safe
          have kept := kept_trans lhsModel.kept bodyModel.kept (by dsimp [cut]; omega)
          have same := locality env bank bankEnough middle finish rhs frames start lhs builtR
            (stable middle finish lhsModel.kept kept) (fun p i low hi => (bodyModel.kept p i hi).symm)
          have intact := transfer lhsModel bodyModel.compatible kept same
          have carried : Model base finish limit part locals :=
            ⟨bodyModel.compatible,bodyModel.bounds,kept,bodyModel.needs⟩
          exact ⟨finish,concatenate intact carried,lower⟩
  case ctor =>
    intro ctx family tag decl args found selected big frames locals base limit start pack scope widthOk baseOk stable hit _
    have closed : MonomorphicCtor.code env family tag = some (MonomorphicCtor.closedType family args) := by
      simp [MonomorphicCtor.code,found,selected]
    simp [MixedMono.emit,closed] at hit
    subst pack
    refine ⟨base,⟨baseOk,by simp [BoundModel],fun _ _ _ => rfl,by simp⟩,?_⟩
    change Subtype ((MonomorphicCtor.liftClosed (MonomorphicCtor.closedType family args)).subst base) _
    rw [MonomorphicCtor.subst_lift_closed]
    exact Order.subtype_refl _
  case caseE =>
    intro ctx source input arms out sTyped nonempty exhaustive armTyped sIH _ big
      frames locals base limit start pack scope ready good stable hit _
    have smallS : sizeOf source ≤ bound := by simp at big; omega
    have sizes (e : Pattern × Expr) (member : e ∈ arms) : sizeOf e.2 < bound := by
      have inList := List.sizeOf_lt_of_mem member
      rcases e with ⟨pattern,body⟩
      simp at inList big ⊢
      omega
    cases arms with
    | nil =>
      exact case_coverage env origin bank n bound bankEnough smaller ctx source input out _ (sIH smallS)
        armTyped sizes frames locals base limit start pack scope ready good stable hit
    | cons headed tail =>
      cases tail with
      | cons extra later =>
        rcases headed with ⟨pattern,body⟩
        cases pattern <;> exact case_coverage env origin bank n bound bankEnough smaller ctx source input out _
          (sIH smallS) armTyped sizes frames locals base limit start pack scope ready good stable hit
      | nil =>
        rcases headed with ⟨pattern,body⟩
        have smallB : sizeOf body < bound := by simp at big; omega
        cases pattern with
        | ctor f t k =>
          exact case_coverage env origin bank n bound bankEnough smaller ctx source input out _
            (sIH smallS) armTyped sizes frames locals base limit start pack scope ready good stable hit
        | wildcard =>
          cases foundS : MixedMono.emit env bank frames start source with
          | none => simp [MixedMono.emit,foundS] at hit
          | some src =>
            let cut := start+width bank source
            cases foundB : MixedMono.emit env bank frames cut body with
            | none => simp [MixedMono.emit,foundS,cut,foundB] at hit
            | some bran =>
              simp [MixedMono.emit,cut,foundS,foundB] at hit
              subst pack
              obtain ⟨mid,mSrc,_⟩ := sIH smallS frames locals base limit start src scope ready good stable foundS True.intro
              have sameScope := scope.interpret_eq (stable base mid (fun _ _ _ => rfl) mSrc.kept)
              have limitStep : limit≤cut := by dsimp [cut]; omega
              have nextStable : FrameStability frames mid cut := by
                intro d e keepD keepE t owned
                exact stable d e (kept_trans mSrc.kept keepD limitStep) (kept_trans mSrc.kept keepE limitStep) t owned
              obtain ⟨final,branch,low⟩ := smaller (sizeOf body) smallB _ body (Nat.le_refl _)
                (DefaultCase.wildcard_body armTyped) frames locals mid cut cut bran sameScope
                (Nat.le_refl _) mSrc.compatible nextStable foundB True.intro
              have kept := kept_trans mSrc.kept branch.kept limitStep
              have unaltered := locality env bank bankEnough mid final source frames start src foundS
                (stable mid final mSrc.kept kept) (fun p i lo hi => (branch.kept p i hi).symm)
              exact ⟨final,concatenate (transfer mSrc branch.compatible kept unaltered)
                ⟨branch.compatible,branch.bounds,kept,branch.needs⟩,low⟩
        | bind =>
          cases foundS : MixedMono.emit env bank frames start source with
          | none => simp [MixedMono.emit,foundS] at hit
          | some src =>
            let cut := start+width bank source
            cases foundB : MixedMono.emit env bank (.mono src.body::frames) cut body with
            | none => simp [MixedMono.emit,foundS,cut,foundB] at hit
            | some bran =>
              simp [MixedMono.emit,cut,foundS,foundB] at hit
              subst pack
              obtain ⟨mid,mSrc,lowSrc⟩ := sIH smallS frames locals base limit start src scope ready good stable foundS True.intro
              have sameScope := scope.interpret_eq (stable base mid (fun _ _ _ => rfl) mSrc.kept)
              have moved := lowerHead lowSrc (DefaultCase.bind_body armTyped)
              have ext := stable.afterRhs env bank bankEnough mSrc.kept ready source src foundS
              obtain ⟨final,branch,low⟩ := smaller (sizeOf body) smallB _ body (Nat.le_refl _)
                moved (.mono src.body::frames) locals mid cut cut bran (.computed sameScope)
                (Nat.le_refl _) mSrc.compatible ext foundB True.intro
              have kept := kept_trans mSrc.kept branch.kept (by dsimp [cut]; omega)
              have unaltered := locality env bank bankEnough mid final source frames start src foundS
                (stable mid final mSrc.kept kept) (fun p i lo hi => (branch.kept p i hi).symm)
              exact ⟨final,concatenate (transfer mSrc branch.compatible kept unaltered)
                ⟨branch.compatible,branch.bounds,kept,branch.needs⟩,low⟩
  case check =>
    intro ctx e src need _ fits ih big frames locals base limit start pack scope widthOk baseOk stable hit _
    obtain ⟨a,ready,below⟩ := ih big frames locals base limit start pack scope widthOk baseOk stable hit True.intro
    exact ⟨a,ready,below CastTable.empty need fits⟩
  case subsume =>
    intro ctx e src out _ low ih big frames locals base limit start pack scope widthOk baseOk stable hit _
    obtain ⟨a,ready,below⟩ := ih big frames locals base limit start pack scope widthOk baseOk stable hit True.intro
    exact ⟨a,ready,Order.subtype_trans below low⟩
  case app =>
    intro ctx fn arg d out _ argTyped fIH aIH big frames locals base limit start pack scope widthOk baseOk stable hit _
    by_cases room : start+1<n
    · let ik : Fin n := ⟨start,by omega⟩
      let pk : Fin n := ⟨start+1,room⟩
      cases foundF : MixedMono.emit env bank frames (start+2) fn with
      | none => simp [MixedMono.emit,room,foundF] at hit
      | some fp =>
        obtain ⟨a,fmodel,flow⟩ := fIH (by simp only [Expr.app.sizeOf_spec] at big; omega) frames locals base limit (start+2) fp scope (by omega)
          baseOk stable foundF True.intro
        cases mode : demandRoot frames arg with
        | some pair =>
          rcases pair with ⟨i,j⟩
          have shape : call fp ik pk [] [(j,FieldDemand.pull arg (.param ik))] = pack :=
            by simpa [MixedMono.emit,room,foundF,mode,ik,pk] using hit
          subst pack
          obtain ⟨origin,atBinding⟩ := demandRoot_shape mode
          obtain ⟨owner,picked,atCtx⟩ := scope.input_present i j atBinding
          have atRoot := (FieldDemand.check_root_iff env.enums ctx arg d).mp argTyped
          rw [origin] at atRoot
          have seen := (CastExtension.parameter_check_iff env.enums ctx i owner
            (FieldDemand.pull arg d) atCtx).mp atRoot
          obtain ⟨r,verified,eq⟩ := localApplicationModel env bank n limit base a frames bankEnough
            stable fn arg locals start j widthOk room fp foundF fmodel d owner out flow picked seen
          refine ⟨r,verified,?_⟩
          change Subtype ((call fp ik pk [] [(j,FieldDemand.pull arg (.param ik))]).body.subst r) out
          rw [eq]
          exact Order.subtype_refl _
        | none =>
          cases safe : tailInput (frames.map Frame.isInput) arg
          · cases foundA : MixedMono.emit env bank frames (start+2+width bank fn) arg with
            | none => simp [MixedMono.emit,room,foundF,mode,safe,foundA] at hit
            | some ap =>
              have shape : call fp ik pk (.accepts ap.body (.param ik)::ap.bounds) ap.needs = pack :=
                by simpa [MixedMono.emit,room,foundF,mode,safe,foundA,ik,pk] using hit
              subst pack
              obtain ⟨b,amodel,aguard⟩ := aIH (by simp only [Expr.app.sizeOf_spec] at big; omega) frames locals base limit (start+2+width bank fn) ap scope
                (by omega) baseOk stable foundA safe
              obtain ⟨result,ready,resultEq⟩ := applicationModel env bank n limit base a b bankEnough
                frames stable fn arg locals start widthOk room fp ap foundF foundA fmodel amodel d out flow aguard
              refine ⟨result,ready,?_⟩
              change Subtype ((call fp ik pk (.accepts ap.body (.param ik)::ap.bounds) ap.needs).body.subst result) out
              rw [resultEq]
              exact Order.subtype_refl _
          · simp [MixedMono.emit,room,foundF,mode,safe] at hit
    · simp [MixedMono.emit,room] at hit
  case field =>
    intro mode ctx source label ty _ ih
    cases mode <;> intro big frames locals base limit start pack scope widthOk baseOk stable got admissible
    all_goals
      by_cases room : start<n
      · cases found : MixedMono.emit env bank frames (start+1) source with
        | none => simp [MixedMono.emit,room,found] at got
        | some prior =>
          simp [MixedMono.emit,room,found] at got
          subst pack
          obtain ⟨a,old,low⟩ := ih (by simp only [Expr.field.sizeOf_spec] at big; omega) frames locals base limit (start+1) prior scope (by omega) baseOk stable found admissible
          first
          | obtain ⟨b,ready,eq⟩ := projectModel env bank n limit base a bankEnough frames stable
              source locals start label widthOk room prior found old ty low
            refine ⟨b,ready,?_⟩
            change Subtype ((projection label ⟨start,room⟩ prior).body.subst b) ty
            rw [eq]
            exact Order.subtype_refl _
          | obtain ⟨field,sub,fits⟩ := Records.reveal_demanded_field (prior.body.subst a) label ty low
            obtain ⟨b,ready,eq⟩ := projectModel env bank n limit base a bankEnough frames stable
              source locals start label widthOk room prior found old field sub
            refine ⟨b,ready,?_⟩
            change Accepts CastTable.empty ((projection label ⟨start,room⟩ prior).body.subst b) ty
            rwa [eq]
      · simp [MixedMono.emit,room] at got
  case record =>
    intro ctx fields ty _ ih big frames locals base limit start pack scope widthOk baseOk stable got _
    cases read : MixedMono.emitRows env bank frames start fields with
    | none => simp [MixedMono.emit,read] at got
    | some row =>
      simp [MixedMono.emit,read] at got
      subst pack
      obtain ⟨a,good,covered⟩ := ih (by simp only [Expr.record.sizeOf_spec] at big; omega) frames locals base limit start row scope widthOk baseOk stable read
      exact ⟨a,good,RecordOrder.covariant covered⟩
  case nil =>
    intro ctx big frames locals base limit start row scope widthOk baseOk stable got
    simp [MixedMono.emitRows] at got
    subst row
    exact ⟨base,⟨baseOk,by simp [rowNil,RowPacket.asValue,BoundModel],fun _ _ _ => rfl,by simp [rowNil,RowPacket.asValue]⟩,
      by simp [rowNil,RecordOrder.Pairs,CastExtension.fieldAt]⟩
  case cons =>
    intro ctx value type fields target label _ _ first rest big frames locals base limit start row scope widthOk baseOk stable got
    cases head : MixedMono.emit env bank frames start value with
    | none => simp [MixedMono.emitRows,head] at got
    | some piece =>
      cases tail : MixedMono.emitRows env bank frames (start+width bank value) fields with
      | none => simp [MixedMono.emitRows,head,tail] at got
      | some remainder =>
        simp [MixedMono.emitRows,head,tail] at got
        subst row
        obtain ⟨a,oldHead,headSub⟩ := first (by simp only [List.cons.sizeOf_spec,Prod.mk.sizeOf_spec] at big; omega) frames locals base limit start piece scope widthOk baseOk stable head True.intro
        obtain ⟨b,oldTail,tailPairs⟩ := rest (by simp only [List.cons.sizeOf_spec,Prod.mk.sizeOf_spec] at big; omega) frames locals base limit (start+width bank value) remainder
          scope (by omega) baseOk stable tail
        let joined := splice a b (start+width bank value)
        have ok := splice_compatible a b (start+width bank value) oldHead.compatible oldTail.compatible
        have saved := keptSplice (start+width bank value) oldHead.kept oldTail.kept
        have slotsEq := splice_adjacent a b start (width bank value) (widths bank fields)
        have firstEq := locality env bank bankEnough a joined value frames start piece head
          (stable a joined oldHead.kept saved) slotsEq.1
        have tailEq := rowLocality env bank bankEnough b joined fields frames _ remainder tail
          (stable b joined oldTail.kept saved) slotsEq.2
        have keepHead := transfer oldHead ok saved firstEq
        have keepTail := transfer oldTail ok saved tailEq
        have rowEq : remainder.shape.subst b = remainder.shape.subst joined := by
          have eq := tailEq.result
          change Ty.record (remainder.shape.subst b) = Ty.record (remainder.shape.subst joined) at eq
          injection eq
        refine ⟨joined,⟨ok,?_,saved,?_⟩,?_⟩
        · intro bound mem
          rcases List.mem_append.mp mem with h | t
          · exact keepHead.bounds _ h
          · exact keepTail.bounds _ t
        · intro need mem
          rcases List.mem_append.mp mem with h | t
          · exact keepHead.needs _ h
          · exact keepTail.needs _ t
        · change RecordOrder.Pairs (.cons label (piece.body.subst joined) (remainder.shape.subst joined))
            (.cons label type target)
          rw [← firstEq.result,← rowEq]
          exact RecordOrder.consCovariant label headSub tailPairs

/-- Model construction for every successful emission in the stated scope,
including a computed RHS followed by a body in a narrowed mono frame. -/
theorem covers_with {env : Env} (origin : BoundedRoot)
    (sourceCovers : origin.Covers env) (bank n : Nat) (bankEnough : ∀ s ∈ env.locals, s.parameters≤bank)
    {ctx : List Binding} {expr : Expr} {p : Polarity} {type : Ty Empty p}
    (typed : LocalTyping env.enums ctx expr type) : Covered env origin bank n ctx expr type := by
  have fixed (bound : Nat) : CoveredUpTo env origin bank n bound :=
    Nat.strongRecOn bound (fun b smaller => coverStep origin sourceCovers bank n bankEnough b smaller)
  exact fixed (sizeOf expr) ctx expr (Nat.le_refl _) typed

theorem covers {env : Env} (bank n : Nat) (bankEnough : ∀ s ∈ env.locals, s.parameters≤bank)
    {ctx : List Binding} {expr : Expr} {p : Polarity} {type : Ty Empty p}
    (typed : LocalTyping env.enums ctx expr type) : Covered env none bank n ctx expr type :=
  covers_with none (BoundedRoot.Covers.empty env) bank n bankEnough typed

end Yulang.Goal.MixedMono
