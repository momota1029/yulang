import Goal.MixedMonoSound

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MixedMono

open Lexical LexicalLocality

def SameFrames {n : Nat} (a b : Assignment n) (frames : List (Frame n)) : Prop :=
  ∀ u, Frame.mono u ∈ frames → u.subst a = u.subst b

theorem sameFrames_shift {n : Nat} {a b : Assignment n} {frames : List (Frame n)}
    (equal : SameFrames a b frames) : SameFrames a b (pushInput frames) := by
  intro t found
  rcases List.mem_cons.mp found with impossible | other
  · cases impossible
  · obtain ⟨prev,used,shape⟩ := List.mem_map.mp other
    cases prev with
    | input j => cases shape
    | encoded sig | bounded _ => cases shape
    | captured k j => cases shape
    | mono u =>
      change Frame.mono u = Frame.mono t at shape
      cases shape
      exact equal t used

theorem sameFrames_extend {n : Nat} {a b : Assignment n} {frames : List (Frame n)} {t : Ty (Fin n) .producer}
    (older : SameFrames a b frames) (newer : t.subst a = t.subst b) :
    SameFrames a b (.mono t::frames) := by
  intro u found
  rcases List.mem_cons.mp found with same | next
  · cases same
    exact newer
  · exact older u next

theorem SameFrames.closed {n : Nat} {a b : Assignment n} {frames : List (Frame n)}
    (ready : SameFrames a b frames) (types : List MonoTy) :
    SameFrames a b (closedFrames n types++frames) := by
  intro u seen
  rcases List.mem_append.mp seen with here | there
  · obtain ⟨ty,_,eq⟩ := List.mem_map.mp here
    have closed := Frame.mono.inj eq
    subst u
    rw [MonomorphicCtor.subst_lift_closed,MonomorphicCtor.subst_lift_closed]
  · exact ready u there

theorem SameFrames.codes {n : Nat} {a b : Assignment n} {frames : List (Frame n)}
    (ready : SameFrames a b frames) (root : Ty (Fin n) .producer)
    (rootEq : root.subst a = root.subst b) (codes : List (Option MonoTy)) :
    SameFrames a b (codeFrames root codes++frames) := by
  induction codes with
  | nil => exact ready
  | cons t ts ih =>
    cases t with
    | none => exact sameFrames_extend ih rootEq
    | some ty =>
      exact sameFrames_extend ih
        ((MonomorphicCtor.subst_lift_closed ty a).trans (MonomorphicCtor.subst_lift_closed ty b).symm)

theorem ScopeAt.interpret_eq {n : Nat} {env : Env} {origin : BoundedRoot} {a b : Assignment n} {demands : List Demand}
    {frames : List (Frame n)} {ctx : List Binding} (scope : ScopeAt env origin a demands frames ctx)
    (eq : SameFrames a b frames) : ScopeAt env origin b demands frames ctx := by
  induction scope with
  | base => exact .base
  | argument found old ih =>
    exact .argument found (ih (fun u mem => eq u (List.mem_cons_of_mem _ mem)))
  | computed old ih =>
    rw [eq _ List.mem_cons_self]
    exact .computed (ih (fun u mem => eq u (List.mem_cons_of_mem _ mem)))
  | encoded proof old ih =>
    exact .encoded proof (ih (fun u mem => eq u (List.mem_cons_of_mem _ mem)))
  | bounded proof old ih =>
    exact .bounded proof (ih (fun u mem => eq u (List.mem_cons_of_mem _ mem)))
  | captured pos shape lookup demand old ih =>
    exact .captured pos shape lookup demand (ih (fun u mem => eq u (List.mem_cons_of_mem _ mem)))

private theorem letLocality {n : Nat} (a b : Assignment n) (lhs rhs : Packet n)
    (left : InterpretEq a b lhs) (right : InterpretEq a b rhs) :
    InterpretEq a b (joinLet lhs rhs) := by
  refine ⟨right.result,?_,?_⟩
  · intro c mem
    rcases List.mem_append.mp mem with l | r
    · exact left.constraints c l
    · exact right.constraints c r
  · intro d mem
    rcases List.mem_append.mp mem with l | r
    · exact left.demands d l
    · exact right.demands d r

theorem projectLocality {n : Nat} (a b : Assignment n) (recv : Packet n) (label : Nat) (i : Fin n)
    (subtree : InterpretEq a b recv) (slot : a .producer i = b .producer i) :
    InterpretEq a b (projection label i recv) := by
  refine ⟨slot,?_,subtree.demands⟩
  intro bound present
  rcases List.mem_cons.mp present with rfl | later
  · change Subtype (recv.body.subst a) (.record (.cons label (a .producer i) .nil)) ↔
      Subtype (recv.body.subst b) (.record (.cons label (b .producer i) .nil))
    rw [subtree.result,slot]
  · exact subtree.constraints bound later

private def LocalityAt {n : Nat} (env : Env) (bank : Nat) (a b : Assignment n)
    (source : Expr) : Prop :=
  ∀ frames start packet, emit env bank frames start source = some packet →
    SameFrames a b frames → Agree a b start (width bank source) → InterpretEq a b packet

private def RowsLocalityAt {n : Nat} (env : Env) (bank : Nat) (a b : Assignment n)
    (source : List (Nat × Expr)) : Prop :=
  ∀ frames start packet, emitRows env bank frames start source = some packet →
    SameFrames a b frames → Agree a b start (widths bank source) → InterpretEq a b packet.asValue

private def ArmsLocalityAt {n : Nat} (env : Env) (bank : Nat) (a b : Assignment n)
    (arms : List (Pattern × Expr)) : Prop :=
  ∀ frames mode root start packet, emitArms env bank frames mode root start arms = some packet →
    SameFrames a b frames → root.subst a = root.subst b →
    Agree a b start (armWidths bank arms) → InterpretEq a b packet

private theorem case_locality {n : Nat} (env : Env) (bank : Nat) (a b : Assignment n)
    (s : Expr) (arms : List (Pattern × Expr)) (srcProof : LocalityAt env bank a b s)
    (armsProof : ArmsLocalityAt env bank a b arms)
    (frames : List (Frame n)) (start : Nat) (pack : Packet n)
    (emitted : (do
      let mode ← caseHead env arms
      let src ← emit env bank frames start s
      let each ← emitArms env bank frames mode src.body (start+width bank s) arms
      some (casePacket mode src each)) = some pack)
    (scope : SameFrames a b frames)
    (agree : Agree a b start (width bank s + armWidths bank arms)) : InterpretEq a b pack := by
  cases chosen : caseHead env arms with
  | none => simp [chosen] at emitted
  | some mode =>
    cases src : emit env bank frames start s with
    | none => simp [chosen,src] at emitted
    | some lhs =>
      cases each : emitArms env bank frames mode lhs.body (start+width bank s) arms with
      | none => simp [chosen,src,each] at emitted
      | some rhs =>
        simp [chosen,src,each] at emitted
        subst pack
        have left := srcProof frames start lhs src scope (fun p i lo hi => agree p i lo (by omega))
        have right := armsProof frames mode lhs.body _ rhs each scope left.result
          (fun p i lo hi => agree p i (by omega) (by omega))
        have joined := letLocality a b lhs rhs left right
        cases mode with
        | none => exact joined
        | some f =>
          refine ⟨joined.result,?_,joined.demands⟩
          intro c h
          rcases List.mem_cons.mp h with rfl | rest
          · change Subtype (lhs.body.subst a) (.nominal f) ↔ Subtype (lhs.body.subst b) (.nominal f)
            rw [left.result]
          · exact joined.constraints c rest

/-- A packet uses its own interval of new variables and the symbolic mono
frames. The newly bound producer in a computed let is transferred from the
RHS equality, not assumed to agree in the two executions. -/
theorem locality {n : Nat} (env : Env) (bank : Nat)
    (cap : ∀ s ∈ env.locals, s.parameters ≤ bank) (a b : Assignment n) (source : Expr) :
    LocalityAt env bank a b source := by
  apply Expr.rec (motive_1 := LocalityAt env bank a b)
    (motive_2 := RowsLocalityAt env bank a b)
    (motive_3 := fun arms =>
      (∀ item, item ∈ arms → LocalityAt env bank a b item.2) ∧ ArmsLocalityAt env bank a b arms)
    (motive_4 := fun pair => LocalityAt env bank a b pair.2)
    (motive_5 := fun pair => LocalityAt env bank a b pair.2) (t := source)
  all_goals try (intros; exact True.intro)
  case lit =>
    intro v frames start packet hit _ _
    simp [emit] at hit
    subst packet
    exact ⟨by cases v <;> rfl,by simp,by simp⟩
  case var =>
    intro i frames start packet hit framesEq agrees
    have agree : Agree a b start (max 1 bank) := agrees
    cases found : frames[i]? with
    | some frame =>
      cases frame with
      | mono t =>
        simp [emit,found] at hit
        subst packet
        exact ⟨framesEq t (List.mem_of_getElem? found),by simp,by simp⟩
      | captured count j =>
        by_cases room : start<n
        · simp [emit,found,room] at hit
          subst packet
          let key : Fin n := ⟨start,room⟩
          have inside (p : Polarity) : a p key=b p key :=
            agree p key (Nat.le_refl _) (by change start<start+max 1 bank; omega)
          refine ⟨?_,by simp,?_⟩
          · simpa only [CapturedConstant.constantSubst,Ty.subst] using congrArg (CapturedConstant.constantType count) (inside .producer)
          · intro need used
            obtain rfl := List.mem_singleton.mp used
            exact inside .demand
        · simp [emit,found,room] at hit
      | encoded sig =>
        by_cases room : start+sig.parameters≤n ∧ sig.parameters≤bank
        · simp [emit,found,room] at hit
          subst packet
          let move : Fin sig.parameters → Fin n := fun j => ⟨start+j.val,by have l := j.isLt; omega⟩
          refine ⟨?_,by simp,by simp⟩
          change ((sig.body.toTy .producer).subst (fun _ i => .param (move i))).subst a =
            ((sig.body.toTy .producer).subst (fun _ i => .param (move i))).subst b
          rw [Apply.subst_rename,Apply.subst_rename]
          congr 1
          funext p j
          have inside := j.isLt
          have cap := room.2
          exact agree p (move j) (by change start≤start+j.val; omega)
            (by change start+j.val<start+max 1 bank; omega)
        · simp [emit,found,room] at hit
      | bounded rhs =>
        by_cases room : start+rhs.parameters≤n ∧ rhs.parameters≤bank
        · simp [emit,found,room] at hit
          subst packet
          have same : (fun p i => a p (boundedShift start room.1 i)) =
              fun p i => b p (boundedShift start room.1 i) := by
            funext p j
            have inside := j.isLt
            have cap := room.2
            apply agree p (boundedShift start room.1 j)
            · change start≤start+j.val
              omega
            · change start+j.val<start+max 1 bank
              omega
          refine ⟨by rw [bounded_body,bounded_body,same],?_,by simp [boundedPacket]⟩
          intro bound each
          obtain ⟨old,mem,rfl⟩ := List.mem_map.mp each
          rw [Apply.holds_mapBound,Apply.holds_mapBound,same]
        · simp [emit,found,room] at hit
      | input j =>
        by_cases room : start<n
        · simp [emit,found,room] at hit
          subst packet
          let key : Fin n := ⟨start,room⟩
          have inside (p : Polarity) : a p key=b p key :=
            agree p key (Nat.le_refl _) (by change start<start+max 1 bank; omega)
          refine ⟨inside .producer,by simp,?_⟩
          intro need used
          obtain rfl := List.mem_singleton.mp used
          exact inside .demand
        · simp [emit,found,room] at hit
    | none =>
      cases read : env.locals[i-frames.length]? with
      | none => simp [emit,found,read] at hit
      | some sig =>
        by_cases room : start + sig.parameters≤n
        · simp [emit,found,read,room] at hit
          subst packet
          have small := cap sig (List.mem_of_getElem? read)
          let move : Fin sig.parameters → Fin n := fun j => ⟨start+j.val,by have l := j.isLt; omega⟩
          refine ⟨?_,by simp,by simp⟩
          change ((sig.body.toTy .producer).subst (fun _ i => .param (move i))).subst a =
            ((sig.body.toTy .producer).subst (fun _ i => .param (move i))).subst b
          rw [Apply.subst_rename,Apply.subst_rename]
          congr 1
          funext p j
          have inside := j.isLt
          exact agree p (move j) (by change start≤start+j.val; omega)
            (by change start+j.val<start+max 1 bank; omega)
        · simp [emit,found,read,room] at hit
  case lam =>
    intro body ih frames start packet hit framesEq agree
    cases current : emit env bank (pushInput frames) start body with
    | none => simp [emit,current] at hit
    | some actual =>
      simp [emit,current] at hit
      subst packet
      exact boundLambda a b actual (ih _ _ _ current (sameFrames_shift framesEq) agree)
  case letE =>
    intro rhs body rhsIH bodyIH frames start packet hit framesEq agrees
    have agree : Agree a b start (width bank rhs+width bank body) := agrees
    by_cases value : rhs.isValue = true
    · cases code : valueFrame env bank frames rhs with
      | none => simp [emit,value,code] at hit
      | some sig =>
        have next : emit env bank (sig::frames) start body = some packet :=
          by simpa [emit,value,code] using hit
        have stable : SameFrames a b (sig::frames) := by
          intro u seen
          rcases List.mem_cons.mp seen with impossible | present
          · exact False.elim (valueFrame_noMono env bank frames rhs sig code u impossible)
          · exact framesEq u present
        exact bodyIH _ _ _ next stable (fun p i lo hi => agree p i lo (by omega))
    · cases read : emit env bank frames start rhs with
      | none => simp [emit,value,read] at hit
      | some left =>
        cases built : emit env bank (.mono left.body::frames) (start+width bank rhs) body with
        | none => simp [emit,value,read,built] at hit
        | some right =>
          simp [emit,value,read,built] at hit
          subst packet
          have rhsEq := rhsIH frames start left read framesEq
            (fun p i lo hi => agree p i lo (by omega))
          have bodyEq := bodyIH _ _ right built (sameFrames_extend framesEq rhsEq.result)
            (fun p i lo hi => agree p i (by omega) (by omega))
          exact letLocality a b left right rhsEq bodyEq
  case app =>
    intro f arg fIH argIH frames start pack hit framesEq agrees
    have agree : Agree a b start (2+width bank f+width bank arg) := agrees
    by_cases room : start+1<n
    · let input : Fin n := ⟨start,by omega⟩
      let output : Fin n := ⟨start+1,room⟩
      have inEq : a .demand input = b .demand input :=
        agree _ input (Nat.le_refl _) (by change start < _; omega)
      have outEq : a .producer output = b .producer output :=
        agree _ output (by change start≤start+1; omega) (by change start+1 < _; omega)
      cases head : emit env bank frames (start+2) f with
      | none => simp [emit,room,head] at hit
      | some fp =>
        have fnEq := fIH frames (start+2) fp head framesEq
          (fun p i lo hi => agree p i (by omega) (by omega))
        cases mode : demandRoot frames arg with
        | some pair =>
          rcases pair with ⟨i,j⟩
          have t : call fp input output [] [(j,FieldDemand.pull arg (.param input))] = pack := by
            simpa [emit,room,head,mode,input,output] using hit
          subst pack
          refine boundCall a b fp input output _ _ fnEq inEq outEq (by simp) ?_
          intro need mem
          obtain rfl := List.mem_singleton.mp mem
          simp only [FieldDemand.pull_subst,Ty.subst,inEq]
        | none =>
          by_cases safe : tailInput (frames.map Frame.isInput) arg = true
          · simp [emit,room,head,mode,safe] at hit
          · cases actual : emit env bank frames (start+2+width bank f) arg with
            | none => simp [emit,room,head,mode,safe,actual] at hit
            | some ap =>
              have t : call fp input output (.accepts ap.body (.param input)::ap.bounds) ap.needs = pack := by
                simpa [emit,room,head,mode,safe,actual,input,output] using hit
              subst pack
              have argEq := argIH frames _ ap actual framesEq
                (fun p i lo hi => agree p i (by omega) (by omega))
              refine boundCall a b fp input output _ _ fnEq inEq outEq ?_ argEq.demands
              intro c mem
              rcases List.mem_cons.mp mem with rfl | later
              · change Accepts CastTable.empty (ap.body.subst a) (a .demand input) ↔
                  Accepts CastTable.empty (ap.body.subst b) (b .demand input)
                rw [argEq.result,inEq]
              · exact argEq.constraints _ later
    · simp [emit,room] at hit
  case record =>
    intro fs ih frames start packet hit framesEq agree
    cases here : emitRows env bank frames start fs with
    | none => simp [emit,here] at hit
    | some p =>
      simp [emit,here] at hit
      subst packet
      exact ih _ _ _ here framesEq agree
  case field =>
    intro rx label ih frames start packet hit framesEq agrees
    have agree : Agree a b start (1+width bank rx) := agrees
    by_cases room : start<n
    · cases p : emit env bank frames (start+1) rx with
      | none => simp [emit,room,p] at hit
      | some source =>
        simp [emit,room,p] at hit
        subst packet
        exact projectLocality a b source label ⟨start,room⟩
          (ih _ _ _ p framesEq (fun mode i lo hi => agree mode i (by omega) (by omega)))
          (agree .producer ⟨start,room⟩ (Nat.le_refl _) (by change start < _; omega))
    · simp [emit,room] at hit
  case caseE =>
    intro source arms sourceIH armsIH frames start pack hit same agrees
    cases arms with
    | nil => exact case_locality env bank a b source [] sourceIH armsIH.2 frames start pack hit same agrees
    | cons head tail =>
      cases tail with
      | cons more rest =>
        rcases head with ⟨pat,body⟩
        cases pat <;> exact case_locality env bank a b source _ sourceIH armsIH.2 frames start pack hit same agrees
      | nil =>
        rcases head with ⟨pat,body⟩
        have armIH : LocalityAt env bank a b body := armsIH.1 (pat,body) List.mem_cons_self
        have full : Agree a b start (width bank source+width bank body) := agrees
        have left : Agree a b start (width bank source) :=
          fun p i lo hi => full p i lo (by omega)
        have right : Agree a b (start+width bank source) (width bank body) :=
          fun p i lo hi => full p i (by omega) (by omega)
        cases pat with
        | ctor f t k =>
          exact case_locality env bank a b source _ sourceIH armsIH.2 frames start pack hit same agrees
        | wildcard =>
          cases lhs : emit env bank frames start source with
          | none => simp [emit,lhs] at hit
          | some input =>
            cases rhs : emit env bank frames (start+width bank source) body with
            | none => simp [emit,lhs,rhs] at hit
            | some arm =>
              simp [emit,lhs,rhs] at hit
              subst pack
              exact letLocality a b input arm
                (sourceIH _ _ _ lhs same left) (armIH _ _ _ rhs same right)
        | bind =>
          cases lhs : emit env bank frames start source with
          | none => simp [emit,lhs] at hit
          | some input =>
            cases rhs : emit env bank (.mono input.body::frames) (start+width bank source) body with
            | none => simp [emit,lhs,rhs] at hit
            | some arm =>
              simp [emit,lhs,rhs] at hit
              subst pack
              have ready := sourceIH _ _ _ lhs same left
              exact letLocality a b input arm ready
                (armIH _ _ _ rhs (sameFrames_extend same ready.result) right)
  case ctor =>
    intro family tag frames start pack built _ _
    cases found : MonomorphicCtor.code env family tag with
    | none => simp [emit,found] at built
    | some ty =>
      simp [emit,found] at built
      subst pack
      refine ⟨?_,by simp,by simp⟩
      change (MonomorphicCtor.liftClosed ty).subst a = (MonomorphicCtor.liftClosed ty).subst b
      rw [MonomorphicCtor.subst_lift_closed,MonomorphicCtor.subst_lift_closed]
  case nil =>
    intro frames start pack hit _ _
    simp [emitRows] at hit
    subst pack
    exact ⟨rfl,by simp [rowNil,RowPacket.asValue],by simp [rowNil,RowPacket.asValue]⟩
  case cons =>
    intro head tail ihHead ihTail frames start pack hit framesEq agrees
    rcases head with ⟨label,term⟩
    have agree : Agree a b start (width bank term+widths bank tail) := agrees
    cases front : emit env bank frames start term with
    | none => simp [emitRows,front] at hit
    | some value =>
      cases rear : emitRows env bank frames (start+width bank term) tail with
      | none => simp [emitRows,front,rear] at hit
      | some rest =>
        simp [emitRows,front,rear] at hit
        subst pack
        exact extendLocality a b label value rest
          (ihHead _ _ _ front framesEq (fun p i lo hi => agree p i lo (by change i.val<start+width bank term at hi; omega)))
          (ihTail _ _ _ rear framesEq (fun p i lo hi => agree p i (by omega) (by omega)))
  case mk => intro _ _ ih; exact ih
  case nil =>
    refine ⟨fun item absent => by simp at absent,?_⟩
    intro frames mode root start p hit _ _ _
    simp [emitArms] at hit
    subst p
    exact ⟨rfl,by simp,by simp⟩
  case cons =>
    intro head tail atHead atTail
    constructor
    · intro item member
      rcases List.mem_cons.mp member with rfl | later
      · exact atHead
      · exact atTail.1 item later
    · intro frames mode root start pack hit scope rootEq agree
      rcases head with ⟨pat,body⟩
      have widthBoth : Agree a b start (width bank body+armWidths bank tail) := agree
      cases coded : armCodes env mode pat with
      | none => simp [emitArms,coded] at hit
      | some codes =>
        let extended := codeFrames root codes ++ frames
        cases head : emit env bank extended start body with
        | none => simp [emitArms,coded,extended,head] at hit
        | some left =>
          cases rest : emitArms env bank frames mode root (start+width bank body) tail with
          | none => simp [emitArms,coded,rest] at hit
          | some right =>
            simp [emitArms,coded,extended,head,rest] at hit
            subst pack
            have h := atHead extended start left head (scope.codes root rootEq codes)
              (fun p i lo hi => widthBoth p i lo (by change i.val<start+width bank body at hi; omega))
            have t := atTail.2 frames mode root _ right rest scope rootEq
              (fun p i lo hi => widthBoth p i (by omega) (by omega))
            have joined := letLocality a b left right h t
            refine ⟨?_,joined.constraints,joined.demands⟩
            change Ty.union (left.body.subst a) (right.body.subst a) =
              Ty.union (left.body.subst b) (right.body.subst b)
            rw [h.result,t.result]
  case mk => intro _ _ ih; exact ih
  all_goals simp [LocalityAt,emit]


theorem rowLocality {n : Nat} (env : Env) (bank : Nat) (cap : ∀ s ∈ env.locals, s.parameters≤bank)
    (a b : Assignment n) (fields : List (Nat × Expr)) (frames : List (Frame n)) (start : Nat)
    (row : RowPacket n) (found : emitRows env bank frames start fields = some row)
    (same : SameFrames a b frames) (agree : Agree a b start (widths bank fields)) :
    InterpretEq a b row.asValue :=
  locality env bank cap a b (.record fields) frames start row.asValue
    (by simp [emit,found]) same agree

end Yulang.Goal.MixedMono
