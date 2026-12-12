import Goal.MixedMonoRoutes
import Goal.ExtendedRewrite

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
  match (lexicalEmission env source).result with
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


/- Transcribed from the supervisor finite-tree proof: Emission. -/
section
/-!
# 判定前候補の発行規則

候補選択に使う二つの入口を調べる。MixedMono の外部から挿入できる
bounded フレームは任意のスキームを含むので、ここでは空のスタックから
到達するフレームだけを扱う。
-/
open Yulang.Goal Yulang.Goal.Lexical Yulang.Goal.MixedMono
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Yulang.Goal.FiniteTree
variable {n : Nat}

private def clean (xs : List (Bound (Fin n))) : Prop :=
  (xs.all fun
    | .subtype _ y => Yulang.Goal.FiniteTree.Lowering.simple y
    | .accepts _ _ => true) = true

private theorem clean_eligible {s : Scheme} (h : clean s.bounds) : eligible s = true := by
  apply List.all_eq_true.mpr
  intro b hb
  have k := List.all_eq_true.mp h b hb
  cases b <;> exact k

private theorem lexical (locals : List Signature) (bank n d i : Nat) (e : Expr) :
    ∀ p, Lexical.emit locals bank n d i e = some p → clean p.bounds := by
  -- 呼び出しと射影が作る右辺を検査し、含まれる行は帰納法で引き継ぐ。
  induction d, i, e using Lexical.emit.induct locals bank n
    (motive_2 := fun d i xs => ∀ p, emitRow locals bank n d i xs = some p → clean p.bounds)
  case case16 t _ _ _ _ _ _ _ _ => cases t <;> simp_all [Lexical.emit]
  all_goals
    first | rw [Lexical.emit] | (rename_i p got; revert p; rw [emitRow])
    simp_all [Option.map_eq_some_iff,clean,call,projection,RowPacket.asValue,rowNil,rowCons,
      Yulang.Goal.FiniteTree.Lowering.simple,Yulang.Goal.FiniteTree.Lowering.simpleFields]
  all_goals grind

/-- 字句的な発行に成功したスキームは部分型行の右辺が単純である。 -/
theorem lexical_eligible {env : Env} {e : Expr} {s : Scheme}
    (h : Lexical.generate env e = some s) : eligible s = true := by
  unfold Lexical.generate generateCore at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  rename_i p got
  split at h <;> try contradiction
  cases h
  exact clean_eligible (lexical _ _ _ _ _ _ p got)

private def safe (fs : List (Frame n)) : Prop := ∀ s, .bounded s ∉ fs

private theorem safe_push {fs : List (Frame n)} (h : safe fs) : safe (pushInput fs) := by
  intro s k
  simp only [pushInput,List.mem_cons,List.mem_map] at k
  rcases k with k | ⟨t,m,e⟩
  · contradiction
  cases t <;> cases e
  exact h _ m

private theorem safe_codes {fs : List (Frame n)} (h : safe fs)
    (src : Ty (Fin n) .producer) (cs : List (Option MonoTy)) : safe (codeFrames src cs ++ fs) := by
  intro s k
  rcases List.mem_append.mp k with a | a
  · obtain ⟨_,_,e⟩ := List.mem_map.mp a
    contradiction
  · exact h _ a

private theorem mixed (env : Env) (bank : Nat) (fs : List (Frame n)) (i : Nat) (e : Expr) :
    safe fs → ∀ p, MixedMono.emit env bank fs i e = some p → clean p.bounds := by
  induction fs, i, e using MixedMono.emit.induct env bank
    (motive_2 := fun fs mode src i xs => safe fs →
      ∀ p, emitArms env bank fs mode src i xs = some p → clean p.bounds)
    (motive_3 := fun fs i xs => safe fs →
      ∀ p, emitRows env bank fs i xs = some p → clean p.bounds)
  -- 空から到達しない bounded だけが外部の制約をそのまま持ち込める。
  case case7 fs _ _ s picked _ =>
    intro hf
    exact False.elim (hf s (List.mem_of_getElem? picked))
  case case14 fs _ _ ih =>
    intro hf
    rw [MixedMono.emit]
    simpa [Option.map_eq_some_iff] using ih (safe_push hf)
  -- 値 let は署名か捕捉定数だけを加える。
  case case21 fs i rhs body hv c got ih =>
    intro hf
    rw [MixedMono.emit]
    simp only [hv,ite_true,got]
    apply ih
    rcases valueFrame_shape _ _ _ _ _ got with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simp [safe,hf _]
  -- 一般の case は検査対象と枝を合わせ、列挙型なら名目型への行を加える。
  case case32 fs i lhs arms a b ih it =>
    intro hf p got
    rw [MixedMono.emit.eq_def] at got
    split at got <;> try contradiction
    · rename_i eq
      exact False.elim (a _ (Expr.caseE.inj eq).2)
    · rename_i eq
      exact False.elim (b _ (Expr.caseE.inj eq).2)
    rename_i eq
    injection eq
    subst_vars
    simp [Option.bind_eq_some_iff] at got
    obtain ⟨mode,_,src,hs,rest,hr,rfl⟩ := got
    have u := ih hf _ hs
    have v := it mode src hf _ hr
    cases mode <;> simp [casePacket,joinLet,enumPacket,clean,Yulang.Goal.FiniteTree.Lowering.simple, -List.all_eq_true] at u v ⊢ <;> exact ⟨u,v⟩
  -- 枝の和は本体に入り、行は連結される。
  case case37 fs mode src i pat e rest ih it hf p got =>
    rw [emitArms] at got
    simp [Option.bind_eq_some_iff] at got
    obtain ⟨codes,_,x,hx,xs,ht,rfl⟩ := got
    have u := ih codes (safe_codes hf _ _) _ hx
    have v := it hf _ ht
    simp [unionArms,clean] at u v ⊢
    exact ⟨u,v⟩
  all_goals
    first
      | (intro hf; rw [MixedMono.emit])
      | (rename_i p got; revert p; first | rw [emitRows] | rw [emitArms])
    simp_all [Option.map_eq_some_iff,clean,call,projection,RowPacket.asValue,rowNil,rowCons,
      joinLet,Yulang.Goal.FiniteTree.Lowering.simple,Yulang.Goal.FiniteTree.Lowering.simpleFields,safe, -List.all_eq_true]
  all_goals grind

/-- 空のフレーム列から混合発行が返す全パケットは、要求の回収前から条件を満たす。 -/
theorem mixed_eligible {env : Env} {e : Expr} {p : Packet (bodyWidth env e)}
    (h : (lexicalEmission env e).result = some p) :
    eligible ⟨bodyWidth env e,p.bounds,p.body⟩ = true := by
  rw [lexicalEmission_original] at h
  exact clean_eligible (mixed _ _ _ _ _ (by simp [safe]) p h)

end Yulang.Goal.FiniteTree
end

#print axioms Yulang.Goal.FiniteTree.lexical_eligible
#print axioms Yulang.Goal.FiniteTree.mixed_eligible

namespace Yulang.Goal.PreparedScope
open AliasScope InlineCopy InlineGuard

/- Syntactic scope only; in the normalized phase also exclude value lets.
Neither variant contains a type, a model, or a solver result. -/
inductive Stage where
  | source | copied | floated

private def isLet : Expr → Bool
  | .letE .. => true
  | _ => false

mutual
  def Well (stage : Stage) (depth : Nat) : Expr → Prop
    | .var i => i < depth
    | .lit _ | .ctor _ _ => True
    | .lam b => Well stage (depth+1) b
    | .app f a => (stage = .floated → isLet a = false) ∧ Well stage depth f ∧ Well stage depth a
    | .letE rhs body => (stage ≠ .source → rhs.isValue = false) ∧
        Well stage depth rhs ∧ Well stage (depth+1) body
    | .record rows => WellRows stage depth rows
    | .field r _ => (stage = .floated → isLet r = false) ∧ Well stage depth r
    | .caseE src arms => Well stage depth src ∧ WellArms stage depth arms
  termination_by structural e => e
  def WellRows (stage : Stage) (depth : Nat) : List (Nat × Expr) → Prop
    | [] => True
    | (_,e)::es => Well stage depth e ∧ WellRows stage depth es
  termination_by structural es => es
  def WellArms (stage : Stage) (depth : Nat) : List (Pattern × Expr) → Prop
    | [] => True
    | (p,e)::es => Well stage (depth+binderCount p) e ∧ WellArms stage depth es
  termination_by structural es => es
end

private abbrev rowValue (r : List (Nat × Expr)) : Bool := (Expr.record r).isValue

private abbrev MapsInto (d : Nat) (positions : List Nat) : Prop := ∀ i ∈ positions, i < d
private theorem maps_into_cons {d : Nat} {positions : List Nat} (h : MapsInto d positions) :
    MapsInto (d+1) (underLambda positions) := by
  intro i mem
  rcases List.mem_cons.mp mem with same | shifted
  · omega
  · obtain ⟨k,seen,rfl⟩ := List.mem_map.mp shifted
    exact Nat.succ_lt_succ (h k seen)

private theorem maps_into_many {d : Nat} {positions : List Nat}
    (h : MapsInto d positions) (k : Nat) :
    MapsInto (d+k) (underMany k positions) := by
  induction k with
  | zero => exact h
  | succ k ih => exact maps_into_cons ih

private theorem alias_index_of_nonvalue (e : Expr) (no : e.isValue = false) : aliasIndex e = none := by
  cases e <;> first | rfl | cases no

private theorem rename_normalized (stage : Stage) (normalized : stage ≠ .source) (e : Expr) :
    ∀ (pos : List Nat) (d : Nat), MapsInto d pos → Well stage pos.length e →
    ∃ t, erase pos e = some t ∧ Well stage d t ∧ (t.isValue = e.isValue) ∧ isLet t = isLet e := by
  apply Expr.rec
    (motive_1 := fun e => ∀ (pos : List Nat) (d : Nat), MapsInto d pos → Well stage pos.length e →
      ∃ t, erase pos e = some t ∧ Well stage d t ∧ (t.isValue = e.isValue) ∧ isLet t = isLet e)
    (motive_2 := fun es => ∀ (pos : List Nat) (d : Nat), MapsInto d pos → WellRows stage pos.length es →
      ∃ ts, eraseFields pos es = some ts ∧ WellRows stage d ts ∧ rowValue ts = rowValue es)
    (motive_3 := fun es => ∀ (pos : List Nat) (d : Nat), MapsInto d pos → WellArms stage pos.length es →
      ∃ ts, eraseArms pos es = some ts ∧ WellArms stage d ts)
    (motive_4 := fun p => ∀ (pos : List Nat) (d : Nat), MapsInto d pos → Well stage pos.length p.2 →
      ∃ t, erase pos p.2 = some t ∧ Well stage d t ∧ (t.isValue = p.2.isValue) ∧ isLet t = isLet p.2)
    (motive_5 := fun p => ∀ (pos : List Nat) (d : Nat), MapsInto d pos → Well stage pos.length p.2 →
      ∃ t, erase pos p.2 = some t ∧ Well stage d t ∧ (t.isValue = p.2.isValue) ∧ isLet t = isLet p.2)
    (t:=e)
  case var =>
    intro i pos d good bound
    change i < pos.length at bound
    refine ⟨.var pos[i],by simp [erase,List.getElem?_eq_getElem bound],
      good _ (List.getElem_mem bound),rfl,rfl⟩
  case lit => intros; exact ⟨_,rfl,True.intro,rfl,rfl⟩
  case lam =>
    intro _ ih pos d good covered
    obtain ⟨t,rew,ready,_,_⟩ := ih (underLambda pos) (d+1) (maps_into_cons good) (by
      simpa [Well,Nat.add_comm] using covered)
    exact ⟨.lam t,by simp [erase,rew],ready,rfl,rfl⟩
  case app =>
    intro _ _ left right pos d good covered
    obtain ⟨a,one,x,_,_⟩ := left pos d good covered.2.1
    obtain ⟨b,two,y,_,isLetSame⟩ := right pos d good covered.2.2
    exact ⟨.app a b,by simp [erase,one,two],⟨fun h => isLetSame.trans (covered.1 h),x,y⟩,rfl,rfl⟩
  case letE =>
    intro rhs _ hr hb pos d good covered
    obtain ⟨a,one,x,same,_⟩ := hr pos d good covered.2.1
    obtain ⟨b,two,y,_,_⟩ := hb (underLambda pos) (d+1) (maps_into_cons good) (by
      simpa [Nat.add_comm] using covered.2.2)
    have no := covered.1 normalized
    exact ⟨.letE a b,by simp [erase,alias_index_of_nonvalue rhs no,one,two,same],
      ⟨fun _ => same.trans no,x,y⟩,rfl,rfl⟩
  case record =>
    intro _ ih pos d good covered
    obtain ⟨t,rew,ready,same⟩ := ih pos d good covered
    exact ⟨.record t,by simp [erase,rew],ready,same,rfl⟩
  case field =>
    intro _ label ih pos d good covered
    obtain ⟨t,rew,ready,_,isLetSame⟩ := ih pos d good covered.2
    exact ⟨.field t label,by simp [erase,rew],⟨fun h => isLetSame.trans (covered.1 h),ready⟩,rfl,rfl⟩
  case ctor => intros; exact ⟨_,rfl,True.intro,rfl,rfl⟩
  case caseE =>
    intro _ _ hs ha pos d good covered
    obtain ⟨s,rs,ws,_,_⟩ := hs pos d good covered.1
    obtain ⟨a,ra,wa⟩ := ha pos d good covered.2
    exact ⟨.caseE s a,by simp [erase,rs,ra],⟨ws,wa⟩,rfl,rfl⟩
  case nil => intros; exact ⟨[],rfl,True.intro,rfl⟩
  case cons =>
    intro head tail atHead atTail pos d good covered
    rcases head with ⟨key,e⟩
    obtain ⟨v,rh,bh,sh,_⟩ := atHead pos d good covered.1
    obtain ⟨vs,rt,bt,st⟩ := atTail pos d good covered.2
    refine ⟨(key,v)::vs,by simp [eraseFields,rh,rt],⟨bh,bt⟩,?_⟩
    change (v.isValue && rowValue vs) = (e.isValue && rowValue tail)
    rw [sh,st]
  case mk => intro _ _ ih; exact ih
  case nil => intros; exact ⟨[],rfl,True.intro⟩
  case cons =>
    intro hd tl hh ht pos d good covered
    rcases hd with ⟨pat,e⟩
    obtain ⟨v,rh,bh,_,_⟩ := hh (underMany (binderCount pat) pos) (d+binderCount pat)
      (maps_into_many good _) (by simpa [underMany_LEN,Nat.add_comm] using covered.1)
    obtain ⟨vs,rt,bt⟩ := ht pos d good covered.2
    exact ⟨(pat,v)::vs,by simp [eraseArms,rh,rt],⟨bh,bt⟩⟩
  case mk => intro _ _ ih; exact ih

private theorem raise_normalized {stage : Stage} {d : Nat} {e : Expr}
    (normalized : stage ≠ .source) (w : Well stage d e) :
    ∃ t, raise d e = some t ∧ Well stage (d+1) t ∧ (t.isValue = e.isValue) ∧ isLet t = isLet e := by
  let pos := FloatComputedArgument.shiftPositions d
  have lens : pos.length = d := by simp [pos,AliasScope.identity]
  have good : MapsInto (d+1) pos := by
    intro j mem
    obtain ⟨i,atI,rfl⟩ := List.mem_map.mp mem
    exact Nat.succ_lt_succ (List.mem_range.mp atI)
  exact rename_normalized stage normalized e pos (d+1) good (lens.symm ▸ w)

private theorem raise_many_normalized {d : Nat} {e : Expr} (w : Well .copied d e) (k : Nat) :
    ∃ t, raiseMany d k e = some t ∧ Well .copied (d+k) t ∧ t.isValue = e.isValue := by
  induction k with
  | zero => exact ⟨e,rfl,w,rfl⟩
  | succ k ih =>
    obtain ⟨old,read,formed,same⟩ := ih
    obtain ⟨t,next,tForm,tKind,_⟩ := raise_normalized (by intro h; cases h) formed
    exact ⟨t,by simp [raiseMany,read,next],tForm,tKind.trans same⟩

private theorem splice_normalized (e : Expr) :
    ∀ d slot rhs, Well .copied d rhs → rhs.isValue = true → Well .copied d e →
      ∃ t, splice d slot rhs e = some t ∧ Well .copied d t ∧ t.isValue = e.isValue := by
  apply Expr.rec
    (motive_1 := fun e => ∀ d slot rhs, Well .copied d rhs → rhs.isValue = true → Well .copied d e →
      ∃ t, splice d slot rhs e = some t ∧ Well .copied d t ∧ t.isValue = e.isValue)
    (motive_2 := fun es => ∀ d slot rhs, Well .copied d rhs → rhs.isValue = true → WellRows .copied d es →
      ∃ ts, spliceRowsMode false d slot rhs es = some ts ∧ WellRows .copied d ts ∧ rowValue ts = rowValue es)
    (motive_3 := fun es => ∀ d slot rhs, Well .copied d rhs → rhs.isValue = true → WellArms .copied d es →
      ∃ ts, spliceArmsMode false d slot rhs es = some ts ∧ WellArms .copied d ts)
    (motive_4 := fun p => ∀ d slot rhs, Well .copied d rhs → rhs.isValue = true → Well .copied d p.2 →
      ∃ t, splice d slot rhs p.2 = some t ∧ Well .copied d t ∧ t.isValue = p.2.isValue)
    (motive_5 := fun p => ∀ d slot rhs, Well .copied d rhs → rhs.isValue = true → Well .copied d p.2 →
      ∃ t, splice d slot rhs p.2 = some t ∧ Well .copied d t ∧ t.isValue = p.2.isValue)
    (t:=e)
  case var =>
    intro i d slot rhs ready value bound
    by_cases same : slot = i
    · exact ⟨rhs,by simp [spliceMode,selectMode,same],ready,value⟩
    · exact ⟨.var i,by simp [spliceMode,selectMode,remainingIndex,same],bound,rfl⟩
  case lit => intros; exact ⟨_,rfl,True.intro,rfl⟩
  case lam =>
    intro _ ih d slot rhs ready value covered
    obtain ⟨r,read,rGood,rClass,_⟩ := raise_normalized (by intro h; cases h) ready
    obtain ⟨b,out,bGood,_⟩ := ih (d+1) (slot+1) r rGood (rClass.trans value) covered
    exact ⟨.lam b,by simp [spliceMode,read,out],bGood,rfl⟩
  case app =>
    intro _ _ hf ha d slot rhs ready value covered
    obtain ⟨f,one,fw,_⟩ := hf d slot rhs ready value covered.2.1
    obtain ⟨a,two,aw,_⟩ := ha d slot rhs ready value covered.2.2
    exact ⟨.app f a,by simp [spliceMode,one,two],⟨(fun h => nomatch h),fw,aw⟩,rfl⟩
  case letE =>
    intro _ _ hr hb d slot rhs ready value covered
    obtain ⟨a,one,aw,valueClass⟩ := hr d slot rhs ready value covered.2.1
    obtain ⟨r,read,rGood,rClass,_⟩ := raise_normalized (by intro h; cases h) ready
    obtain ⟨b,two,bw,_⟩ := hb (d+1) (slot+1) r rGood (rClass.trans value) covered.2.2
    exact ⟨.letE a b,by simp [spliceMode,one,read,two,valueClass],
      ⟨fun _ => valueClass.trans (covered.1 (by intro h; cases h)),aw,bw⟩,rfl⟩
  case record =>
    intro _ ih d slot rhs ready value covered
    obtain ⟨q,read,good,same⟩ := ih d slot rhs ready value covered
    exact ⟨.record q,by simp [spliceMode,read],good,same⟩
  case field =>
    intro _ l ih d slot rhs ready value covered
    obtain ⟨q,read,good,_⟩ := ih d slot rhs ready value covered.2
    exact ⟨.field q l,by simp [spliceMode,read],⟨(fun h => nomatch h),good⟩,rfl⟩
  case ctor => intros; exact ⟨_,rfl,True.intro,rfl⟩
  case caseE =>
    intro _ _ hs ha d slot rhs ready value covered
    obtain ⟨s,one,sw,_⟩ := hs d slot rhs ready value covered.1
    obtain ⟨a,two,aw⟩ := ha d slot rhs ready value covered.2
    exact ⟨.caseE s a,by simp [spliceMode,one,two],⟨sw,aw⟩,rfl⟩
  case nil => intros; exact ⟨[],rfl,True.intro,rfl⟩
  case cons =>
    intro hd tl hh ht d slot rhs ready value covered
    rcases hd with ⟨k,e⟩
    obtain ⟨x,one,xw,xv⟩ := hh d slot rhs ready value covered.1
    obtain ⟨xs,two,xsw,xsv⟩ := ht d slot rhs ready value covered.2
    refine ⟨(k,x)::xs,by simp [spliceRowsMode,one,two],⟨xw,xsw⟩,?_⟩
    change (x.isValue && rowValue xs) = (e.isValue && rowValue tl)
    rw [xv,xsv]
  case mk => intro _ _ ih; exact ih
  case nil => intros; exact ⟨[],rfl,True.intro⟩
  case cons =>
    intro hd tl hh ht d slot rhs ready value covered
    rcases hd with ⟨p,e⟩
    obtain ⟨r,read,rw,rv⟩ := raise_many_normalized ready (binderCount p)
    obtain ⟨x,one,xw,_⟩ := hh (d+binderCount p) (slot+binderCount p) r rw (rv.trans value) covered.1
    obtain ⟨xs,two,xsw⟩ := ht d slot rhs ready value covered.2
    exact ⟨(p,x)::xs,by simp [spliceArmsMode,read,one,two],⟨xw,xsw⟩⟩
  case mk => intro _ _ ih; exact ih

private theorem guard_normalized {d : Nat} {e : Expr} (w : Well .copied d e) : Well .copied d (guard e) :=
  ⟨(fun h => nomatch h),True.intro,w,True.intro⟩

private theorem at_root_normalized {d : Nat} {rhs body : Expr} (w : Well .copied d rhs)
    (b : Well .copied (d+1) body) :
    Well .copied d (atRoot d rhs body) ∧ (atRoot d rhs body).isValue = false := by
  cases hv : rhs.isValue
  · simpa [atRoot,hv] using (show Well .copied d (.letE rhs body) ∧ (Expr.letE rhs body).isValue = false from
      ⟨⟨fun _ => hv,w,b⟩,rfl⟩)
  · obtain ⟨raised,read,ready,valueClass,_⟩ := raise_normalized (by intro h; cases h) w
    obtain ⟨replaced,hit,formed,_⟩ := splice_normalized body (d+1) 0 raised ready (valueClass.trans hv) b
    simpa [atRoot,hv,read,hit] using
      (show Well .copied d (.letE (guard rhs) replaced) ∧ (Expr.letE (guard rhs) replaced).isValue = false from
        ⟨⟨fun _ => rfl,guard_normalized w,formed⟩,rfl⟩)

theorem inline_normalizes (e : Expr) : ∀ d, Well .source d e →
    Well .copied d (InlineGuard.under d e) ∧ (InlineGuard.under d e).isValue = e.isValue := by
  apply Expr.rec
    (motive_1 := fun e => ∀ d, Well .source d e →
      Well .copied d (InlineGuard.under d e) ∧ (InlineGuard.under d e).isValue = e.isValue)
    (motive_2 := fun es => ∀ d, WellRows .source d es →
      WellRows .copied d (InlineGuard.underFields d es) ∧ rowValue (InlineGuard.underFields d es) = rowValue es)
    (motive_3 := fun es => ∀ d, WellArms .source d es → WellArms .copied d (InlineGuard.underArms d es))
    (motive_4 := fun p => ∀ d, Well .source d p.2 →
      Well .copied d (InlineGuard.under d p.2) ∧ (InlineGuard.under d p.2).isValue = p.2.isValue)
    (motive_5 := fun p => ∀ d, Well .source d p.2 →
      Well .copied d (InlineGuard.under d p.2) ∧ (InlineGuard.under d p.2).isValue = p.2.isValue)
    (t:=e)
  case var => intro _ _ w; exact ⟨w,rfl⟩
  case lit => intros; exact ⟨True.intro,rfl⟩
  case lam => intro _ ih _ w; exact ⟨(ih _ w).1,rfl⟩
  case app => intro _ _ ih hh d w; exact ⟨⟨(fun h => nomatch h),(ih d w.2.1).1,(hh d w.2.2).1⟩,rfl⟩
  case letE =>
    intro rhs body hr hb d w
    obtain ⟨ready,valueClass⟩ := hr d w.2.1
    have later := (hb (d+1) w.2.2).1
    change Well .copied d (prepareWith atRoot d rhs (InlineGuard.under d rhs)
      (InlineGuard.under (d+1) body)) ∧
      (prepareWith atRoot d rhs (InlineGuard.under d rhs)
        (InlineGuard.under (d+1) body)).isValue = false
    rw [prepareWith,ite_eq_left valueClass.symm]
    exact at_root_normalized ready later
  case record => intro _ ih d w; exact ih d w
  case field => intro _ _ ih d w; exact ⟨⟨(fun h => nomatch h),(ih d w.2).1⟩,rfl⟩
  case ctor => intros; exact ⟨True.intro,rfl⟩
  case caseE => intro _ _ ih hh d w; exact ⟨⟨(ih d w.1).1,hh d w.2⟩,rfl⟩
  case nil => intros; exact ⟨True.intro,rfl⟩
  case cons =>
    intro hd tl hh ht d w
    rcases hd with ⟨k,e⟩
    obtain ⟨one,cls⟩ := hh d w.1
    obtain ⟨two,tCls⟩ := ht d w.2
    refine ⟨⟨one,two⟩,?_⟩
    change ((InlineGuard.under d e).isValue && rowValue (InlineGuard.underFields d tl)) =
      (e.isValue && rowValue tl)
    rw [cls,tCls]
  case mk => intro _ _ ih; exact ih
  case nil => intros; exact True.intro
  case cons =>
    intro hd tl hh ht d w
    rcases hd with ⟨pat,e⟩
    exact ⟨(hh (d+binderCount pat) w.1).1,ht d w.2⟩
  case mk => intro _ _ ih; exact ih


/-- The fixed judgement carries enough names even in constructor arms;
it does not assume a second name or scope checker. -/
theorem typed_well {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums ctx e t) :
    Well .source ctx.length e := by
  apply LocalTyping.rec
    (motive_1 := fun ctx e {_} _ _ => Well .source ctx.length e)
    (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun ctx rows _ _ => WellRows .source ctx.length rows)
    (motive_4 := fun ctx _ arms _ _ => WellArms .source ctx.length arms)
    (t:=typed)
  case var =>
    intro _ ctx i b _ lookup _ _
    change i < ctx.length
    exact (List.getElem?_eq_some_iff.mp lookup).1
  case lit => intros; exact True.intro
  case lam => intro _ _ _ _ _ ih; exact ih
  case app => intro _ _ _ _ _ _ _ left right; exact ⟨(fun h => nomatch h),left,right⟩
  case letValue => intro _ _ _ _ _ _ _ _ _ left right; exact ⟨fun impossible => False.elim (impossible rfl),left,right⟩
  case letMono => intro _ _ _ _ _ _ _ _ left right; exact ⟨fun impossible => False.elim (impossible rfl),left,right⟩
  case record => intro _ _ _ _ ih; exact ih
  case field => intro _ _ _ _ _ _ ih; exact ⟨(fun h => nomatch h),ih⟩
  case ctor => intros; exact True.intro
  case caseE => intro _ _ _ _ _ _ _ _ _ hs ha; exact ⟨hs,ha⟩
  case subsume => intros; assumption
  case check => intros; assumption
  case mono => intros; trivial
  case parameter => intros; trivial
  case signature => intros; trivial
  case poly => intros; trivial
  case nil => intros; trivial
  case cons => intro _ _ _ _ _ _ _ _ h t; exact ⟨h,t⟩
  case nil => intros; trivial
  case cons =>
    intro ctx input pat locals body out arms matchProof _ _ front tail
    have length := matches_length (show ClosedCase.Matches enums input pat locals from by
      cases pat <;> exact matchProof)
    have first : Well .source (ctx.length+binderCount pat) body := by
      simpa only [List.length_append,List.length_map,length,Nat.add_comm] using front
    exact ⟨first,tail⟩


private theorem commute_floated (a : Expr) (d : Nat) (f : Expr)
    (hf : Well .floated d f) (ha : Well .floated d a) :
    Well .floated d (FloatComputedArgument.commute d f a) := by
  cases a <;> try (exact ⟨(fun _ => rfl),hf,ha⟩)
  case letE rhs body =>
    obtain ⟨shifted,read,ready,_,_⟩ := raise_normalized (by intro h; cases h) hf
    show Well .floated d (FloatComputedArgument.commute d f (.letE rhs body))
    simp only [FloatComputedArgument.commute,show erase (FloatComputedArgument.shiftPositions d) f = some shifted from read]
    exact ⟨ha.1,ha.2.1,commute_floated body (d+1) shifted ready ha.2.2⟩
termination_by structural a

private theorem commute_field_floated (a : Expr) (d label : Nat)
    (ha : Well .floated d a) : Well .floated d (FloatComputedArgument.commuteField label a) := by
  cases a <;> try (exact ⟨(fun _ => rfl),ha⟩)
  case letE rhs body =>
    exact ⟨ha.1,ha.2.1,commute_field_floated body (d+1) label ha.2.2⟩
termination_by structural a

theorem float_normalizes (e : Expr) : ∀ d, Well .copied d e →
    Well .floated d (FloatComputedArgument.under d e) := by
  apply Expr.rec
    (motive_1 := fun e => ∀ d, Well .copied d e → Well .floated d (FloatComputedArgument.under d e))
    (motive_2 := fun es => ∀ d, WellRows .copied d es → WellRows .floated d (FloatComputedArgument.underFields d es))
    (motive_3 := fun es => ∀ d, WellArms .copied d es → WellArms .floated d (FloatComputedArgument.underArms d es))
    (motive_4 := fun p => ∀ d, Well .copied d p.2 → Well .floated d (FloatComputedArgument.under d p.2))
    (motive_5 := fun p => ∀ d, Well .copied d p.2 → Well .floated d (FloatComputedArgument.under d p.2))
    (t := e)
  case var => intros; assumption
  case lit => intros; exact True.intro
  case lam => intro _ ih d w; exact ih (d+1) w
  case app =>
    intro f a hf ha d w
    exact commute_floated (FloatComputedArgument.under d a) d (FloatComputedArgument.under d f)
      (hf d w.2.1) (ha d w.2.2)
  case letE =>
    intro rhs body hr hb d w
    have no := w.1 (by intro h; cases h)
    simp only [FloatComputedArgument.under,no,Bool.false_eq_true,ite_false]
    exact ⟨fun _ => (FloatComputedArgument.under_value_class d rhs).trans no,hr d w.2.1,hb (d+1) w.2.2⟩
  case record => intro _ ih d w; exact ih d w
  case field => intro _ l ih d w; exact commute_field_floated _ _ l (ih d w.2)
  case ctor => intros; exact True.intro
  case caseE => intro _ _ hs ha d w; exact ⟨hs d w.1,ha d w.2⟩
  case nil => intros; exact True.intro
  case cons =>
    intro hd tl hh ht d w
    rcases hd with ⟨k,e⟩
    exact ⟨hh d w.1,ht d w.2⟩
  case mk => intro _ _ ih; exact ih
  case nil => intros; exact True.intro
  case cons =>
    intro hd tl hh ht d w
    rcases hd with ⟨pat,e⟩
    exact ⟨hh (d+binderCount pat) w.1,ht d w.2⟩
  case mk => intro _ _ ih; exact ih

private theorem aligned_demand (e : Expr) (d : Nat) (flags : List Bool)
    (world : Well .floated d e) (nonLet : isLet e = false) :
    MixedMono.tailInput flags e = MixedMono.directInput flags e := by
  cases e <;> try rfl
  case field recv label =>
    exact aligned_demand recv d flags world.2 (world.1 rfl)
  case letE => cases nonLet
termination_by structural e


private theorem first_family_member (arms : List (Pattern × Expr)) (family : Nat)
    (h : MixedMono.firstFamily arms = some family) :
    ∃ tag arity e, (Pattern.ctor family tag arity,e) ∈ arms := by
  induction arms with
  | nil => cases h
  | cons a as ih =>
    rcases a with ⟨p,e⟩
    cases p with
    | wildcard =>
      obtain ⟨tag,arity,out,mem⟩ := ih h
      exact ⟨tag,arity,out,List.mem_cons_of_mem _ mem⟩
    | bind =>
      obtain ⟨tag,arity,out,mem⟩ := ih h
      exact ⟨tag,arity,out,List.mem_cons_of_mem _ mem⟩
    | ctor f tag arity =>
      have same : f = family := Option.some.inj h
      subst f
      exact ⟨tag,arity,e,List.mem_cons_self⟩

private theorem matching_arm {enums : List EnumDecl} {ctx : List Binding}
    {input out : MonoTy} {arms : List (Pattern × Expr)}
    (typed : ArmsTyping enums ctx input arms out) (arm : Pattern × Expr) (h : arm ∈ arms) :
    ∃ vals, ClosedCase.Matches enums input arm.1 vals := by
  induction arms with
  | nil => simp at h
  | cons a as ih =>
    cases typed with
    | cons binds _ later =>
      rcases List.mem_cons.mp h with rfl | rest
      · exact ⟨_,binds⟩
      · exact ih later rest

private def AlignedMode (input : MonoTy) (arms : List (Pattern × Expr)) : Option Nat → Prop
  | none => MixedMono.firstFamily arms = none
  | some f => input = .nominal f

private theorem valid_case_mode (env : Env) {ctx : List Binding}
    {input out : MonoTy} {arms : List (Pattern × Expr)}
    (nonempty : arms ≠ []) (covered : ClosedCase.CoveredHeader env.enums input arms)
    (typed : ArmsTyping env.enums ctx input arms out) :
    ∃ mode, MixedMono.caseHead env arms = some mode ∧ AlignedMode input arms mode := by
  cases find : MixedMono.firstFamily arms with
  | none => exact ⟨none,by simp [MixedMono.caseHead,find,nonempty],find⟩
  | some f =>
    obtain ⟨tag,k,e,used⟩ := first_family_member arms f find
    obtain ⟨vals,matchTyped⟩ := matching_arm typed _ used
    have same : input = .nominal f := matchTyped.1
    refine ⟨some f,?_,same⟩
    rw [MixedMono.caseHead,find]
    have tagged : (arms.any (fun arm => ClosedCase.tagged f arm.1)) = true :=
      List.any_eq_true.mpr ⟨(.ctor f tag k,e),used,by simp [ClosedCase.tagged]⟩
    have covers : (arms.any (fun arm => ClosedCase.defaultArm arm.1) ||
        match env.enums[f]? with
        | none => false
        | some e => (List.range e.constructors.length).all
            (fun tag => arms.any (fun arm => ClosedCase.hasTag f tag arm.1))) = true := by
      rcases covered with ⟨arm,inside,valid⟩ | ⟨g,decl,eq,seen,all⟩
      · exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨arm,inside,valid⟩))
      · have ident := Ty.nominal.inj (same.symm.trans eq)
        subst g
        exact Bool.or_eq_true_iff.mpr (.inr (by
          rw [seen]
          exact List.all_eq_true.mpr (fun tag ht => List.any_eq_true.mpr (all tag (List.mem_range.mp ht)))))
    have valid : ClosedCase.header env f arms = true := Bool.and_eq_true_iff.mpr ⟨tagged,covers⟩
    change (if ClosedCase.header env f arms then some (some f) else none) = some (some f)
    rw [ite_eq_left valid]

private theorem code_of_match (env : Env) (input : MonoTy) (pat : Pattern) (body : Expr)
    (arms : List (Pattern × Expr)) (vals : List MonoTy) (mode : Option Nat)
    (consistent : AlignedMode input ((pat,body)::arms) mode)
    (matched : ClosedCase.Matches env.enums input pat vals) :
    ∃ codes, MixedMono.armCodes env mode pat = some codes ∧ codes.length = vals.length := by
  cases mode with
  | none =>
    cases pat with
    | wildcard =>
      change vals = [] at matched
      subst vals
      exact ⟨[],rfl,rfl⟩
    | bind =>
      change vals = [input] at matched
      subst vals
      exact ⟨[none],rfl,rfl⟩
    | ctor => cases consistent
  | some f =>
    change input = .nominal f at consistent
    subst input
    cases pat with
    | wildcard =>
      change vals = [] at matched
      subst vals
      exact ⟨[],rfl,rfl⟩
    | bind =>
      change vals = [.nominal f] at matched
      subst vals
      exact ⟨[some (.nominal f)],rfl,rfl⟩
    | ctor g tag arity =>
      obtain ⟨same,d,args,seen,rd,rfl,nargs⟩ := matched
      have ident := Ty.nominal.inj same
      subst g
      refine ⟨(ClosedCase.types (args.map ClosedCase.encode)).map some,?_,?_⟩
      · simp [MixedMono.armCodes,ClosedCase.plan,seen,rd,nargs]
      · simp [ClosedCase.types]

private theorem aligned_mode_tail {input : MonoTy} {pat : Pattern} {e : Expr}
    {tail : List (Pattern × Expr)} {mode : Option Nat}
    (guard : AlignedMode input ((pat,e)::tail) mode) : AlignedMode input tail mode := by
  cases mode with
  | some => exact guard
  | none =>
    cases pat with
    | wildcard => exact guard
    | bind => exact guard
    | ctor => cases guard

private theorem plain_case_of_arms (env : Env) (flags : List Bool) (src : Expr)
    (arms : List (Pattern × Expr)) (h : MixedMono.Plain env flags src)
    (a : ∃ mode, MixedMono.caseHead env arms = some mode ∧ MixedMono.PlainArms env flags mode arms) :
    MixedMono.Plain env flags (.caseE src arms) := by
  cases arms with
  | nil => exact ⟨h,a⟩
  | cons one more =>
    rcases one with ⟨pat,body⟩
    cases more with
    | cons next tail => cases pat <;> exact ⟨h,a⟩
    | nil =>
      cases pat with
      | ctor => exact ⟨h,a⟩
      | wildcard =>
        obtain ⟨mode,head,known⟩ := a
        have eq : (none : Option Nat) = mode := Option.some.inj head
        subst mode
        obtain ⟨codes,read,ready,_⟩ := known
        have cs : ([] : List (Option MonoTy)) = codes := Option.some.inj read
        subst codes
        exact ⟨h,ready⟩
      | bind =>
        obtain ⟨mode,head,known⟩ := a
        have eq : (none : Option Nat) = mode := Option.some.inj head
        subst mode
        obtain ⟨codes,read,ready,_⟩ := known
        have cs : ([none] : List (Option MonoTy)) = codes := Option.some.inj read
        subst codes
        exact ⟨h,ready⟩

/-- Once copies and leading lets are normalized, the fixed typing
derivation itself checks every constructor arm and validates names.
No solver outcome participates in membership in the mixed grammar. -/
theorem floated_typing_plain (env : Env) {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping env.enums ctx e t)
    (flags : List Bool) (scope : flags.length+env.locals.length = ctx.length)
    (well : Well .floated ctx.length e) : MixedMono.Plain env flags e := by
  apply LocalTyping.rec
    (motive_1 := fun ctx e {_} _ _ => ∀ flags : List Bool,
      flags.length+env.locals.length = ctx.length → Well .floated ctx.length e → MixedMono.Plain env flags e)
    (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun ctx rows _ _ => ∀ flags : List Bool, flags.length+env.locals.length = ctx.length →
      WellRows .floated ctx.length rows → MixedMono.PlainRows env flags rows)
    (motive_4 := fun ctx input arms _ _ => ∀ flags : List Bool, flags.length+env.locals.length = ctx.length →
      WellArms .floated ctx.length arms → ∀ mode, AlignedMode input arms mode → MixedMono.PlainArms env flags mode arms)
    (t:=typed) <;> try clear typed <;> try assumption
  case var =>
    intro _ _ i _ _ lookup _ _ flags size _
    change i < flags.length + env.locals.length
    rw [size]
    exact (List.getElem?_eq_some_iff.mp lookup).1
  case lit => intros; exact True.intro
  case lam =>
    intro _ _ _ _ _ ih flags size w
    exact ih (true::flags) (by simp [← size,Nat.add_right_comm]) w
  case app =>
    intro _ f a _ _ _ _ hf ha flags size w
    refine ⟨hf flags size w.2.1,?_⟩
    cases form : MixedMono.directInput flags a with
    | true => exact .inl rfl
    | false => exact .inr ⟨(aligned_demand a _ flags w.2.2 (w.1 rfl)).trans form,ha flags size w.2.2⟩
  case letValue =>
    intro _ _ _ _ _ _ value _ _ _ _ _ _ w
    exact False.elim (Bool.noConfusion (value.symm.trans (w.1 (by intro h; cases h))))
  case letMono =>
    intro _ _ _ _ _ _ _ _ hr hb flags size w
    exact ⟨w.1 (by intro h; cases h),hr flags size w.2.1,
      hb (false::flags) (by simp [← size,Nat.add_right_comm]) w.2.2⟩
  case record => intro _ _ _ _ ih flags size w; exact ih flags size w
  case field => intro _ _ _ _ _ _ ih flags size w; exact ih flags size w.2
  case ctor =>
    intro _ f tag decl args d r _ _ _
    change (MonomorphicCtor.code env f tag).isSome = true
    simp [MonomorphicCtor.code,d,r]
  case caseE =>
    intro ctx src inp arms out _ live cover ar hin har flags size w
    have covered : ClosedCase.CoveredHeader env.enums inp arms := by
      rcases cover with ⟨arm,inside,hit⟩ | ⟨family,picked,eq,read,all⟩
      · refine .inl ⟨arm,inside,?_⟩
        rcases arm with ⟨pat,body⟩
        cases pat <;> exact hit
      · refine .inr ⟨family,picked,eq,read,?_⟩
        intro tag inRange
        obtain ⟨arm,inside,hit⟩ := all tag inRange
        refine ⟨arm,inside,?_⟩
        rcases arm with ⟨pat,body⟩
        cases pat <;> exact hit
    obtain ⟨mode,tab,heading⟩ := valid_case_mode env live covered ar
    exact plain_case_of_arms env flags src arms (hin flags size w.1)
      ⟨mode,tab,har flags size w.2 mode heading⟩
  case subsume => intro _ _ _ _ _ _ ih; exact ih
  case check => intro _ _ _ _ _ _ ih; exact ih
  case mono => intros; trivial
  case parameter => intros; trivial
  case signature => intros; trivial
  case poly => intros; trivial
  case nil => intros; trivial
  case cons =>
    intro _ _ _ _ _ _ _ _ h t flags size w
    exact ⟨h flags size w.1,t flags size w.2⟩
  case nil => intros; trivial
  case cons =>
    intro ctx input pat vals body out arms binds _ _ front tail flags size w mode use
    have c : ClosedCase.Matches env.enums input pat vals := binds
    obtain ⟨codes,read,len⟩ := code_of_match env input pat body arms vals mode use c
    refine ⟨codes,read,front (List.replicate codes.length false ++ flags) ?_ ?_,
      tail flags size w.2 mode (aligned_mode_tail use)⟩
    · simp [List.length_append,len,← size,Nat.add_assoc]
    · simpa only [List.length_append,List.length_map,matches_length c,Nat.add_comm] using w.1


/-- One of the existing executed plans, not a new recognizer or retry. -/
def canonical (arity : Nat) (source : Expr) : Expr :=
  FloatComputedArgument.under arity (InlineGuard.under arity source)

theorem canonical_plan (arity : Nat) (source : Expr) :
    ExtendedRewrite.Plan arity source (canonical arity source) := .copied .float

theorem canonical_typing_iff (env : Env) (source : Expr) (target : MonoTy) :
    Typing env source target ↔ Typing env (canonical env.locals.length source) target := by
  have live := AliasVariables.signaturesLive env.enums env.locals
  exact ExtendedRewrite.readback env.enums _ live
    (by simpa only [List.length_map] using canonical_plan env.locals.length source) target

/-- There is no remaining source-form hypothesis on the *existence* of a
mixed packet after a certified available preparation. In particular the
same proof covers arbitrarily captured value lets and constructor arms
with any finite number of their declared payloads. -/
theorem canonical_plain (env : Env) (source : Expr) (target : MonoTy)
    (typed : Typing env source target) :
    MixedMono.Plain env [] (canonical env.locals.length source) := by
  let ctx := env.locals.map Binding.signature
  have size : ctx.length = env.locals.length := by simp [ctx]
  have names : Well .source env.locals.length source := by
    simpa only [← size] using typed_well typed
  have copy := (inline_normalizes source _ names).1
  have ready : Well .floated env.locals.length (canonical env.locals.length source) :=
    float_normalizes _ _ copy
  have moved := (canonical_typing_iff env source target).mp typed
  exact floated_typing_plain env moved [] (by simp [ctx,size]) (size.symm ▸ ready)

/-- Use the actual cached emitter, with a finite instance that covers the
given declarative type. Neither a successful emission nor a guard, fuel,
or written-language hypothesis is assumed. This is not yet a decision
procedure for the constraints in the emitted packet. -/
theorem canonical_packet (env : Env) (source : Expr) (target : MonoTy)
    (typed : Typing env source target) :
    let prepared := canonical env.locals.length source
    ∃ p : Lexical.Packet (MixedMono.bodyWidth env prepared), ∃ u : MonoTy,
      (MixedMono.lexicalEmission env prepared).result = some p ∧ p.needs = [] ∧
      (⟨MixedMono.bodyWidth env prepared,p.bounds,p.body⟩ : Scheme).Instance u ∧ Subtype u target := by
  obtain ⟨p,u,built,closed,chosen,lower⟩ := MixedMono.typed_plain_has_ground_model env _ target
    (canonical_plain env source target typed) ((canonical_typing_iff env source target).mp typed)
  exact ⟨p,u,(MixedMono.lexicalEmission_original env _).trans built,closed,chosen,lower⟩


/-- The canonical preparatory route succeeds on every declaratively
typed source. Its actual returned scheme is the authored mixed packet:
normalization internal to the finite-tree checker is not returned. -/
theorem canonical_run (env : Env) (source : Expr) (target : MonoTy)
    (typed : Typing env source target) :
    ∃ packet, MixedMono.runLexical env (canonical env.locals.length source) = some packet := by
  let prepared := canonical env.locals.length source
  obtain ⟨p,u,emitted,closed,model,_⟩ := canonical_packet env source target typed
  let packet : Scheme := ⟨MixedMono.bodyWidth env prepared,p.bounds,p.body⟩
  have found : MixedMono.emit env (MixedMono.bank env prepared) [] 0 prepared = some p :=
    (MixedMono.lexicalEmission_original env prepared).symm.trans emitted
  have ready : FiniteTree.eligible packet = true := FiniteTree.mixed_eligible emitted
  have inhabited : LexicalWitness.hasWitness packet = true :=
    (LexicalWitness.has_witness_iff_eligible packet ready).mpr ⟨u,model⟩
  refine ⟨packet,?_⟩
  change MixedMono.runLexical env prepared = some packet
  unfold MixedMono.runLexical
  rw [found]
  change (if p.needs.isEmpty && LexicalWitness.hasWitness packet then some packet else none) = some packet
  simp [closed,inhabited]

/-- The verified source boundary by itself decides typing. Keep earlier
routes if their scheme identity is part of the existing user-facing
interface; this compiler never changes an authored returned packet. -/
def inferCanonical (env : Env) (source : Expr) : Except InferError Scheme :=
  match MixedMono.runLexical env (canonical env.locals.length source) with
  | some scheme => .ok scheme
  | none => .error .untypable

theorem canonical_sound : Sound inferCanonical := by
  intro env source scheme returned
  cases known : MixedMono.runLexical env (canonical env.locals.length source) with
  | none => simp [inferCanonical,known] at returned
  | some actual =>
    have eq : actual = scheme := by simpa [inferCanonical,known] using returned
    subst actual
    obtain ⟨model,sound⟩ := MixedMono.runLexical_sound env _ scheme known
    exact ⟨model,fun t h => (canonical_typing_iff env source t).mpr (sound t h)⟩

theorem canonical_complete : Complete inferCanonical := by
  intro env source target typed
  obtain ⟨packet,emits⟩ := canonical_run env source target typed
  exact ⟨packet,by simp [inferCanonical,emits]⟩

theorem canonical_returned_principal (env : Env) (source : Expr) (scheme : Scheme)
    (returned : inferCanonical env source = .ok scheme) (target : MonoTy)
    (typed : Typing env source target) : ∃ u, scheme.Instance u ∧ Subtype u target := by
  cases known : MixedMono.runLexical env (canonical env.locals.length source) with
  | none => simp [inferCanonical,known] at returned
  | some actual =>
    have eq : actual = scheme := by simpa [inferCanonical,known] using returned
    subst actual
    exact MixedMono.runLexical_covers env _ scheme target known
      ((canonical_typing_iff env source target).mp typed)

theorem canonical_principal : Principal inferCanonical := by
  intro env source target typed
  obtain ⟨actual,returned⟩ := canonical_complete env source target typed
  obtain ⟨u,model,lower⟩ := canonical_returned_principal env source actual returned target typed
  exact ⟨actual,u,returned,model,lower⟩

#print axioms canonical_typing_iff
#print axioms canonical_plain
#print axioms canonical_packet
#print axioms canonical_run
#print axioms inferCanonical
#print axioms canonical_sound
#print axioms canonical_complete
#print axioms canonical_principal

end Yulang.Goal.PreparedScope
