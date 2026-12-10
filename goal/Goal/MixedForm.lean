import Goal.MixedMonoRoutes

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MixedMono

open Lexical

def directInput (flags : List Bool) (arg : Expr) : Bool :=
  match FieldDemand.root arg with
  | .var i => flags[i]?.getD false
  | _ => false

theorem direct_input_correct {n : Nat} (frames : List (Frame n)) (arg : Expr) :
    (demandRoot frames arg).isSome = directInput (frames.map Frame.isInput) arg := by
  cases root : FieldDemand.root arg <;> try (simp [demandRoot,directInput,root]; done)
  rename_i i
  cases frame : frames[i]? with
  | none => simp [demandRoot,directInput,root,frame,List.getElem?_map]
  | some which => cases which <;> simp [demandRoot,directInput,root,frame,List.getElem?_map,Frame.isInput]

/- An independently recognizable lexical subset, expressed with declaration
counts and the source's lambda/mono positions, not with inferred types,
packets, or whether a solver succeeded. It includes arbitrary nesting of
computed lets, declarations and case forms, plus record/field/lambda/application syntax. -/
mutual
  def Plain (env : Env) (flags : List Bool) : Expr → Prop
    | .var i => i<flags.length+env.locals.length
    | .lit _ => True
    | .lam body => Plain env (true::flags) body
    | .letE rhs body => rhs.isValue = false ∧ Plain env flags rhs ∧ Plain env (false::flags) body
    | .app fn arg => Plain env flags fn ∧
        (directInput flags arg = true ∨ (tailInput flags arg = false ∧ Plain env flags arg))
    | .record fields => PlainRows env flags fields
    | .field e _ => Plain env flags e
    | .ctor family tag => (MonomorphicCtor.code env family tag).isSome = true
    | .caseE src [(.wildcard,body)] => Plain env flags src ∧ Plain env flags body
    | .caseE src [(.bind,body)] => Plain env flags src ∧ Plain env (false::flags) body
    | .caseE src arms => Plain env flags src ∧
        ∃ mode, caseHead env arms = some mode ∧ PlainArms env flags mode arms
  termination_by structural e => e

  def PlainRows (env : Env) (flags : List Bool) : List (Nat × Expr) → Prop
    | [] => True
    | (_,term)::tail => Plain env flags term ∧ PlainRows env flags tail
  termination_by structural fields => fields
  def PlainArms (env : Env) (flags : List Bool) (mode : Option Nat) : List (Pattern × Expr) → Prop
    | [] => True
    | (pat,term)::rest =>
      ∃ codes, armCodes env mode pat = some codes ∧
        Plain env (List.replicate codes.length false ++ flags) term ∧
        PlainArms env flags mode rest
  termination_by structural arms => arms

end

/- Executable recognition of the same independent source grammar.
No model, guessed type or inference result participates. -/
mutual
  def plainCheck (env : Env) (flags : List Bool) : Expr → Bool
    | .var i => decide (i < flags.length + env.locals.length)
    | .lit _ => true
    | .lam body => plainCheck env (true::flags) body
    | .letE rhs body => !rhs.isValue && (plainCheck env flags rhs && plainCheck env (false::flags) body)
    | .app fn arg => plainCheck env flags fn &&
        (directInput flags arg || (!tailInput flags arg && plainCheck env flags arg))
    | .record fields => plainRowsCheck env flags fields
    | .field e _ => plainCheck env flags e
    | .ctor family tag => (MonomorphicCtor.code env family tag).isSome
    | .caseE src [(.wildcard,body)] => plainCheck env flags src && plainCheck env flags body
    | .caseE src [(.bind,body)] => plainCheck env flags src && plainCheck env (false::flags) body
    | .caseE src arms => plainCheck env flags src &&
        (caseHead env arms).any (fun mode => plainArmsCheck env flags mode arms)
  termination_by structural e => e

  def plainRowsCheck (env : Env) (flags : List Bool) : List (Nat × Expr) → Bool
    | [] => true
    | (_,term)::tail => plainCheck env flags term && plainRowsCheck env flags tail
  termination_by structural fields => fields

  def plainArmsCheck (env : Env) (flags : List Bool) (mode : Option Nat) : List (Pattern × Expr) → Bool
    | [] => true
    | (pat,term)::rest =>
      (armCodes env mode pat).any (fun codes =>
        plainCheck env (List.replicate codes.length false ++ flags) term &&
        plainArmsCheck env flags mode rest)
  termination_by structural arms => arms
end

theorem plainCheck_exact (env : Env) (source : Expr) (flags : List Bool) :
    plainCheck env flags source = true ↔ Plain env flags source := by
  revert flags
  apply Expr.rec
    (motive_1 := fun e => ∀ flags, plainCheck env flags e = true ↔ Plain env flags e)
    (motive_2 := fun fs => ∀ flags, plainRowsCheck env flags fs = true ↔ PlainRows env flags fs)
    (motive_3 := fun arms =>
      (∀ e ∈ arms, ∀ flags, plainCheck env flags e.2 = true ↔ Plain env flags e.2) ∧
      (∀ flags mode, plainArmsCheck env flags mode arms = true ↔ PlainArms env flags mode arms))
    (motive_4 := fun f => ∀ flags, plainCheck env flags f.2 = true ↔ Plain env flags f.2)
    (motive_5 := fun a => ∀ flags, plainCheck env flags a.2 = true ↔ Plain env flags a.2)
    (t := source)
  case var => intro i flags; simp [plainCheck,Plain]
  case lit => intro v flags; simp [plainCheck,Plain]
  case lam => intro e ih flags; exact ih _
  case letE =>
    intro rhs body left right flags
    simp [plainCheck,Plain,left,right]
  case app =>
    intro fn arg left right flags
    simp [plainCheck,Plain,left,right]
  case record => intro fs ih flags; exact ih flags
  case field => intro e _ ih flags; exact ih flags
  case ctor => intro f t flags; rfl
  case nil => intro flags; simp [plainRowsCheck,PlainRows]
  case cons =>
    intro head tail ih more flags
    rcases head with ⟨label,term⟩
    simp [plainRowsCheck,PlainRows,ih,more]
  case mk => intro _ _ ih; exact ih
  case nil =>
    exact ⟨fun _ no => by simp at no,fun _ _ => by simp [plainArmsCheck,PlainArms]⟩
  case cons =>
    intro head tail ih more
    constructor
    · intro e member
      rcases List.mem_cons.mp member with rfl | later
      · exact ih
      · exact more.1 _ later
    · intro flags mode
      rcases head with ⟨pat,term⟩
      cases lookup : armCodes env mode pat <;> simp [plainArmsCheck,PlainArms,lookup,ih,more.2]
  case mk => intro _ _ ih; exact ih
  case caseE =>
    intro src arms ihSrc ihArms flags
    have generic : (caseHead env arms).any (fun mode => plainArmsCheck env flags mode arms) = true ↔
      ∃ mode, caseHead env arms = some mode ∧ PlainArms env flags mode arms := by
      cases caseHead env arms <;> simp [ihArms.2]
    cases arms with
    | nil => simp [plainCheck,Plain,ihSrc,generic]
    | cons front tail =>
      rcases front with ⟨pat,term⟩
      cases tail with
      | cons second rest => simp [plainCheck,Plain,ihSrc,generic]
      | nil =>
        cases pat with
        | ctor family tag arity => simp [plainCheck,Plain,ihSrc,generic]
        | wildcard =>
          have child := ihArms.1 (.wildcard,term) List.mem_cons_self flags
          simp [plainCheck,Plain,ihSrc,child]
        | bind =>
          have child := ihArms.1 (.bind,term) List.mem_cons_self (false::flags)
          simp [plainCheck,Plain,ihSrc,child]

def Frame.reservation {n : Nat} : Frame n → Nat
  | .encoded s => s.parameters
  | .bounded s => s.parameters
  | _ => 0

def FrameRoom {n : Nat} (bank : Nat) (frames : List (Frame n)) : Prop :=
  ∀ f ∈ frames, f.reservation≤bank

theorem pushFlags {n : Nat} (frames : List (Frame n)) :
    (pushInput frames).map Frame.isInput = true::frames.map Frame.isInput := by
  simp only [pushInput,List.map_cons,Frame.isInput,List.map_map]
  congr 1
  apply List.map_congr_left
  intro f _
  cases f <;> rfl

theorem frameRoomInput {n : Nat} {bank : Nat} {frames : List (Frame n)} (good : FrameRoom bank frames) :
    FrameRoom bank (pushInput frames) := by
  intro frame seen
  rcases List.mem_cons.mp seen with rfl | tail
  · exact Nat.zero_le _
  · obtain ⟨t,h,rfl⟩ := List.mem_map.mp tail
    have old := good t h
    cases t <;> exact old

theorem frameRoomMono {n : Nat} {bank : Nat} {frames : List (Frame n)} (good : FrameRoom bank frames)
    (ty : Ty (Fin n) .producer) : FrameRoom bank (.mono ty::frames) := by
  intro frame seen
  rcases List.mem_cons.mp seen with rfl | tail
  · exact Nat.zero_le _
  · exact good frame tail

theorem closedFlags {n : Nat} (types : List MonoTy) (frames : List (Frame n)) :
    (closedFrames n types++frames).map Frame.isInput =
      List.replicate types.length false++frames.map Frame.isInput := by
  induction types with
  | nil => rfl
  | cons x tail ih =>
    change false::(closedFrames n tail++frames).map Frame.isInput =
      false::(List.replicate tail.length false++frames.map Frame.isInput)
    rw [ih]

theorem frameRoomClosed {n : Nat} {bank : Nat} {frames : List (Frame n)} (good : FrameRoom bank frames)
    (types : List MonoTy) : FrameRoom bank (closedFrames n types++frames) := by
  induction types with
  | nil => exact good
  | cons t ts ih => exact frameRoomMono ih _

theorem codeFlags {n : Nat} (root : Ty (Fin n) .producer) (codes : List (Option MonoTy))
    (frames : List (Frame n)) : (codeFrames root codes++frames).map Frame.isInput =
      List.replicate codes.length false++frames.map Frame.isInput := by
  induction codes with
  | nil => rfl
  | cons t ts ih =>
    change false::(codeFrames root ts++frames).map Frame.isInput =
      false::(List.replicate ts.length false++frames.map Frame.isInput)
    rw [ih]

theorem frameRoomCodes {n : Nat} {bank : Nat} {frames : List (Frame n)} (good : FrameRoom bank frames)
    (root : Ty (Fin n) .producer) (codes : List (Option MonoTy)) :
    FrameRoom bank (codeFrames root codes++frames) := by
  induction codes with
  | nil => exact good
  | cons t ts ih => exact frameRoomMono ih _

private def EmissionAt (env : Env) (bank n : Nat) (term : Expr) : Prop :=
  ∀ (frames : List (Frame n)) (start : Nat), start+width bank term ≤ n →
    FrameRoom bank frames → Plain env (frames.map Frame.isInput) term →
    ∃ pack : Packet n, emit env bank frames start term = some pack

private def RowEmissionAt (env : Env) (bank n : Nat) (term : List (Nat × Expr)) : Prop :=
  ∀ (frames : List (Frame n)) (start : Nat), start+widths bank term ≤ n →
    FrameRoom bank frames → PlainRows env (frames.map Frame.isInput) term →
    ∃ pack : RowPacket n, emitRows env bank frames start term = some pack

private def ArmEmissionAt (env : Env) (bank n : Nat) (arms : List (Pattern × Expr)) : Prop :=
  ∀ (frames : List (Frame n)) (mode : Option Nat) (root : Ty (Fin n) .producer) (start : Nat),
    start+armWidths bank arms ≤ n →
    FrameRoom bank frames → PlainArms env (frames.map Frame.isInput) mode arms →
    ∃ pack : Packet n, emitArms env bank frames mode root start arms = some pack

private theorem case_emits (env : Env) (bank n : Nat) (src : Expr) (arms : List (Pattern × Expr))
    (sIH : EmissionAt env bank n src) (aIH : ArmEmissionAt env bank n arms)
    (frames : List (Frame n)) (start : Nat)
    (limit : start+width bank (.caseE src arms) ≤ n) (coherent : FrameRoom bank frames)
    (known : Plain env (frames.map Frame.isInput) src ∧
      ∃ mode, caseHead env arms = some mode ∧ PlainArms env (frames.map Frame.isInput) mode arms) :
    ∃ pack : Packet n, (do
      let mode ← caseHead env arms
      let a ← emit env bank frames start src
      let b ← emitArms env bank frames mode a.body (start+width bank src) arms
      some (casePacket mode a b)) = some pack := by
  have amount : start+width bank src+armWidths bank arms ≤ n := by
    simpa only [width,Nat.add_assoc] using limit
  obtain ⟨before,⟨fam,checked,plain⟩⟩ := known
  obtain ⟨root,ready⟩ := sIH frames start (by omega) coherent before
  obtain ⟨each,built⟩ := aIH frames fam root.body (start+width bank src) amount coherent plain
  exact ⟨casePacket fam root each,by simp [checked,ready,built]⟩

/-- Front-end existence is separate from finite-type witness search. Once
there is enough space, every term in the stated form emits a packet. -/
theorem emit_plain (env : Env) (bank n : Nat) (capacity : ∀ s ∈ env.locals, s.parameters≤bank)
    (term : Expr) : EmissionAt env bank n term := by
  apply Expr.rec (motive_1 := EmissionAt env bank n) (motive_2 := RowEmissionAt env bank n)
    (motive_3 := fun arms =>
      (∀ e, e ∈ arms → EmissionAt env bank n e.2) ∧ ArmEmissionAt env bank n arms)
    (motive_4 := fun h => EmissionAt env bank n h.2)
    (motive_5 := fun h => EmissionAt env bank n h.2) (t := term)
  all_goals try (intros; exact True.intro)
  case var =>
    intro i frames start limit coherent declared
    have size : start+max 1 bank≤n := limit
    have slot : start<n := by omega
    cases selected : frames[i]? with
    | some reference =>
      cases reference with
      | mono code => exact ⟨_,by simp [emit,selected] <;> rfl⟩
      | input j => exact ⟨_,by simp [emit,selected,slot] <;> rfl⟩
      | captured k j => exact ⟨_,by simp [emit,selected,slot] <;> rfl⟩
      | encoded sig =>
        have cap : sig.parameters≤bank := coherent (.encoded sig) (List.mem_of_getElem? selected)
        have room : start+sig.parameters≤n ∧ sig.parameters≤bank := ⟨by omega,cap⟩
        exact ⟨_,by simp [emit,selected,room] <;> rfl⟩
      | bounded rhs =>
        have cap : rhs.parameters≤bank := coherent (.bounded rhs) (List.mem_of_getElem? selected)
        have room : start+rhs.parameters≤n ∧ rhs.parameters≤bank := ⟨by omega,cap⟩
        exact ⟨_,by simp [emit,selected,room] <;> rfl⟩
    | none =>
      have after : frames.length ≤ i := List.getElem?_eq_none_iff.mp selected
      have inside : i-frames.length < env.locals.length := by
        simp only [Plain,List.length_map] at declared
        omega
      let sig := env.locals[i-frames.length]
      have available : env.locals[i-frames.length]? = some sig := List.getElem?_eq_getElem inside
      have cap := capacity sig (List.mem_of_getElem? available)
      have room : start+sig.parameters ≤n := by omega
      exact ⟨_,by simp [emit,selected,available,room] <;> rfl⟩
  case lit =>
    intro v frames start _ _ _
    exact ⟨_,by simp [emit] <;> rfl⟩
  case lam =>
    intro body ih frames start limit coherent declared
    have child : Plain env ((pushInput frames).map Frame.isInput) body := by
      simpa only [pushFlags,Plain] using declared
    obtain ⟨part,ok⟩ := ih (pushInput frames) start limit (frameRoomInput coherent) child
    exact ⟨_,by simp [emit,ok] <;> rfl⟩
  case letE =>
    intro rhs body rhsIH bodyIH frames start limit coherent declared
    have wide : start+width bank rhs+width bank body≤n := by
      simpa only [width,Nat.add_assoc] using limit
    obtain ⟨mono,lhs,rhsBody⟩ := declared
    obtain ⟨left,ready⟩ := rhsIH frames start (by omega) coherent lhs
    obtain ⟨right,checked⟩ := bodyIH (.mono left.body::frames) (start+width bank rhs) wide
      (frameRoomMono coherent left.body) rhsBody
    exact ⟨_,by simp [emit,mono,ready,checked] <;> rfl⟩
  case app =>
    intro fn arg fIH aIH frames start limit coherent declared
    have wide : start+2+width bank fn+width bank arg≤n := by
      simpa only [width,Nat.add_assoc] using limit
    have slot : start+1<n := by omega
    obtain ⟨f,policy⟩ := declared
    obtain ⟨fnPkt,fnHit⟩ := fIH frames (start+2) (by omega) coherent f
    cases mode : demandRoot frames arg with
    | some which =>
      rcases which with ⟨i,j⟩
      exact ⟨_,by simp [emit,slot,fnHit,mode] <;> rfl⟩
    | none =>
      have cannot : directInput (frames.map Frame.isInput) arg = false := by
        rw [← direct_input_correct frames arg,mode]; rfl
      rcases policy with impossible | ⟨safe,argForm⟩
      · rw [cannot] at impossible
        cases impossible
      · obtain ⟨argPkt,argHit⟩ := aIH frames (start+2+width bank fn) wide coherent argForm
        exact ⟨_,by simp [emit,slot,fnHit,mode,safe,argHit] <;> rfl⟩
  case field =>
    intro source label ih frames start limit coherent declared
    have wide : start+1+width bank source≤n := by simpa only [width,Nat.add_assoc] using limit
    have slot : start<n := by omega
    obtain ⟨inner,ok⟩ := ih frames (start+1) wide coherent declared
    exact ⟨_,by simp [emit,slot,ok] <;> rfl⟩
  case record =>
    intro fields ih frames start limit coherent declared
    obtain ⟨row,ok⟩ := ih frames start limit coherent declared
    exact ⟨_,by simp [emit,ok] <;> rfl⟩
  case ctor =>
    intro family tag frames start limit coherent found
    change (MonomorphicCtor.code env family tag).isSome = true at found
    cases ready : MonomorphicCtor.code env family tag with
    | none => simp [ready] at found
    | some ty => exact ⟨⟨MonomorphicCtor.liftClosed ty,[],[]⟩,by simp [emit,ready]⟩
  case caseE =>
    intro source arms sourceIH armsIH frames start limit coherent found
    cases arms with
    | nil => exact case_emits env bank n source [] sourceIH armsIH.2 frames start limit coherent found
    | cons head tail =>
      cases tail with
      | cons a b =>
        rcases head with ⟨pat,term⟩
        cases pat <;> exact case_emits env bank n source _ sourceIH armsIH.2 frames start limit coherent found
      | nil =>
        rcases head with ⟨pat,body⟩
        have armIH : EmissionAt env bank n body := armsIH.1 (pat,body) List.mem_cons_self
        have amount : start+width bank source+width bank body≤n := by
          simpa only [width,armWidths,Nat.add_zero,Nat.add_assoc] using limit
        cases pat with
        | ctor f t k => exact case_emits env bank n source _ sourceIH armsIH.2 frames start limit coherent found
        | wildcard =>
          obtain ⟨a,b⟩ := found
          obtain ⟨src,key⟩ := sourceIH frames start (by omega) coherent a
          obtain ⟨arm,built⟩ := armIH frames _ amount coherent b
          exact ⟨joinLet src arm,by simp [emit,key,built]⟩
        | bind =>
          obtain ⟨a,b⟩ := found
          obtain ⟨src,key⟩ := sourceIH frames start (by omega) coherent a
          obtain ⟨arm,built⟩ := armIH (.mono src.body::frames) _ amount (frameRoomMono coherent _) b
          exact ⟨joinLet src arm,by simp [emit,key,built]⟩
  case nil =>
    intro frames start _ _ _
    exact ⟨_,rfl⟩
  case cons =>
    intro value fields headIH tailIH frames start limit coherent declared
    rcases value with ⟨label,term⟩
    have wide : start+width bank term+widths bank fields≤n := by
      simpa only [widths,Nat.add_assoc] using limit
    obtain ⟨h,t⟩ := declared
    obtain ⟨head,ok⟩ := headIH frames start (by change start+width bank term≤n; omega) coherent h
    obtain ⟨tail,ready⟩ := tailIH frames (start+width bank term) wide coherent t
    exact ⟨_,by simp [emitRows,ok,ready] <;> rfl⟩
  case mk => intro _ _ ih; exact ih
  case nil =>
    exact ⟨fun _ member => by simp at member,fun _ _ _ _ _ _ _ => ⟨_,rfl⟩⟩
  case cons =>
    intro head tail atHead atTail
    constructor
    · intro e member
      rcases List.mem_cons.mp member with rfl | inward
      · exact atHead
      · exact atTail.1 e inward
    · intro frames mode root start limit coherent source
      rcases head with ⟨pat,body⟩
      obtain ⟨codes,read,first,rest⟩ := source
      have amount : start+width bank body+armWidths bank tail≤n := by
        simpa only [armWidths,Nat.add_assoc] using limit
      have admissible : Plain env ((codeFrames root codes++frames).map Frame.isInput) body :=
        by rw [codeFlags]; exact first
      obtain ⟨lhs,built⟩ := atHead _ start (by change start+width bank body≤n; omega) (frameRoomCodes coherent root codes) admissible
      obtain ⟨rhs,tailBuilt⟩ := atTail.2 frames mode root _ amount coherent rest
      exact ⟨unionArms lhs rhs,by simp [emitArms,read,built,tailBuilt]⟩
  case mk => intro _ _ ih; exact ih

theorem source_has_packet (env : Env) (source : Expr) (form : Plain env [] source) :
    ∃ pack : Packet (bodyWidth env source), emit env (bank env source) [] 0 source = some pack :=
  emit_plain env _ _ (bankEnough env source) source [] 0 (by simp)
    (by intro sig no; simp at no) form

/-- Conditional completeness of the generated finite instance family, not
the success of the executable witness procedure. The root has no deferred
lambda observations. This localizes the remaining search obligation. -/
theorem typed_plain_has_ground_model (env : Env) (source : Expr) (t : MonoTy)
    (form : Plain env [] source) (typed : Typing env source t) :
    ∃ (pack : Packet (bodyWidth env source)) (u : MonoTy),
      emit env (bank env source) [] 0 source = some pack ∧ pack.needs = [] ∧
      (⟨bodyWidth env source,pack.bounds,pack.body⟩ : Scheme).Instance u ∧ Subtype u t := by
  obtain ⟨pack,built⟩ := source_has_packet env source form
  let base : Assignment (bodyWidth env source) := fun _ _ => .any
  have stable : FrameStability [] base 0 := by intro _ _ _ _ _ none; simp at none
  obtain ⟨model,valid,below⟩ := covers (bank env source) (bodyWidth env source) (bankEnough env source) typed
    [] [] base 0 0 pack .base (Nat.le_refl _) Intro.anyCompatible stable built True.intro
  have empty : pack.needs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro needed used
    obtain ⟨_,impossible,_⟩ := valid.needs needed used
    simp at impossible
  refine ⟨pack,pack.body.subst model,built,empty,⟨model,valid.compatible,?_,rfl⟩,below⟩
  intro c mem
  cases c <;> exact valid.bounds _ mem

/-- Space for closed constrained value reads is structural, just as for
signature reads. On the ordinary mixed grammar the compiler cannot fail
for lack of a window, even in arbitrary nested mono lets and cases. -/
theorem bounded_plain_has_packet (env : Env) (rhs : Scheme) (body : Expr)
    (form : Plain env [false] body) :
    ∃ pack, emitBounded env rhs body = some pack := by
  have capacity : ∀ s ∈ env.locals, s.parameters≤boundedBank env rhs body :=
    fun s h => Nat.le_trans (bankEnough env body s h) (Nat.le_max_left _ _)
  have saved : FrameRoom (boundedBank env rhs body) ([.bounded rhs] : List (Frame (boundedWidth env rhs body))) := by
    intro f used
    obtain rfl := List.mem_singleton.mp used
    exact Nat.le_max_right _ _
  exact emit_plain env (boundedBank env rhs body) _ capacity body [.bounded rhs] 0
    (by rw [Nat.zero_add]; exact Nat.le_refl _) saved form

/-- This removes the emission-success premise for the whole ordinary
mixed grammar. Search completeness is a separate obligation. -/
theorem bounded_plain_has_ground_model (env : Env) (rhs : Scheme) (origin body : Expr)
    (form : Plain env [false] body)
    (rhsPos : ∀ t, Typing env origin t → ∃ u, rhs.Instance u ∧ Subtype u t)
    (rhsNeg : ∀ d, LocalTyping env.enums (env.locals.map Binding.signature) origin d →
      ∃ u, rhs.Instance u ∧ Accepts CastTable.empty u d)
    (t : MonoTy) (typed : LocalTyping env.enums (boundedCtx env origin) body t) :
    ∃ pack u, emitBounded env rhs body = some pack ∧ pack.needs = [] ∧
      (⟨boundedWidth env rhs body,pack.bounds,pack.body⟩ : Scheme).Instance u ∧ Subtype u t := by
  obtain ⟨p,emits⟩ := bounded_plain_has_packet env rhs body form
  obtain ⟨u,closed,valid,below⟩ := emittedBounded_covers env rhs origin body p emits rhsPos rhsNeg t typed
  exact ⟨p,u,emits,closed,valid,below⟩

#print axioms bounded_plain_has_packet
#print axioms bounded_plain_has_ground_model

inductive SourceVerdict where
  | inferred (scheme : Scheme)
  | impossible
  | inconclusive

def SourceVerdict.scheme? : SourceVerdict → Option Scheme
  | .inferred s => some s
  | .impossible | .inconclusive => none

/-- Both outcome signs are exact for a completed mixed packet. Use no
second source recognizer before accepting a negative decision. A failed
witness candidate remains inconclusive. -/
def inspectLexical (env : Env) (source : Expr) : SourceVerdict :=
  match emit (n := bodyWidth env source) env (bank env source) [] 0 source with
  | none => .inconclusive
  | some p =>
    if p.needs.isEmpty then
      let s : Scheme := ⟨bodyWidth env source,p.bounds,p.body⟩
      match LexicalWitness.inspect s with
      | .inl true | .inr true => .inferred s
      | .inl false => .impossible
      | .inr false => .inconclusive
    else .inconclusive

theorem inspectLexical_projection (env : Env) (source : Expr) :
    (inspectLexical env source).scheme? = runLexical env source := by
  cases computed : emit (n := bodyWidth env source) env (bank env source) [] 0 source with
  | none => simp [inspectLexical,computed,runLexical,SourceVerdict.scheme?]
  | some packet =>
    let s : Scheme := ⟨bodyWidth env source,packet.bounds,packet.body⟩
    cases closed : packet.needs.isEmpty
    · simp [inspectLexical,computed,runLexical,closed,SourceVerdict.scheme?]
    · cases verdict : LexicalWitness.inspect s with
      | inl b =>
        cases b <;> simp [inspectLexical,computed,closed,verdict,s,runLexical,LexicalWitness.hasWitness,SourceVerdict.scheme?]
      | inr b =>
        cases b <;> simp [inspectLexical,computed,closed,verdict,s,runLexical,LexicalWitness.hasWitness,SourceVerdict.scheme?]

theorem inspectLexical_impossible (env : Env) (source : Expr)
    (no : inspectLexical env source = .impossible) :
    ¬ ∃ t, Typing env source t := by
  rintro ⟨type,typed⟩
  cases emitted : emit (n := bodyWidth env source) env (bank env source) [] 0 source with
  | none => simp [inspectLexical,emitted] at no
  | some packet =>
    let s : Scheme := ⟨bodyWidth env source,packet.bounds,packet.body⟩
    cases closed : packet.needs.isEmpty
    · simp [inspectLexical,emitted,closed] at no
    · cases verdict : LexicalWitness.inspect s with
      | inr answer => cases answer <;> simp [inspectLexical,emitted,closed,verdict,s] at no
      | inl answer =>
        cases answer
        · obtain ⟨u,model,_⟩ := emittedLexical_covers env source packet emitted type typed
          exact LexicalWitness.inspect_exact_negative s verdict ⟨u,model⟩
        · simp [inspectLexical,emitted,closed,verdict,s] at no

#print axioms plainCheck
#print axioms inspectLexical
#print axioms inspectLexical_impossible

end Yulang.Goal.MixedMono
