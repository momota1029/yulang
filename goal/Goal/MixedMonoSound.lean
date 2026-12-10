import Goal.MixedMono

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MixedMono

open Lexical SharedMono

def BoundedRoot.Sound (origin : BoundedRoot) (env : Env) : Prop :=
  ∀ e s, origin = some (e,s) → ∀ t, s.Instance t → Typing env e t

protected theorem BoundedRoot.Sound.empty (env : Env) : BoundedRoot.Sound none env :=
  fun _ _ impossible => nomatch impossible

theorem bounded_instance {n : Nat} (rhs : Scheme) (start : Nat) (room : start+rhs.parameters≤n)
    (a : Assignment n) (ok : Intro.Compatible a)
    (holds : BoundModel a (boundedPacket rhs start room).bounds) :
    rhs.Instance ((boundedPacket rhs start room).body.subst a) := by
  rw [bounded_body]
  refine ⟨fun p i => a p (boundedShift start room i),fun i => ok (boundedShift start room i),?_,rfl⟩
  intro b mem
  have proof := (bounded_rows rhs start room a).mp holds b mem
  cases b <;> exact proof


private theorem signature_instance {n : Nat} (a : Assignment n) (ok : Intro.Compatible a)
    (sig : Signature) (start : Nat) (room : start+sig.parameters≤n) :
    sig.Instance ((renamedSignature sig start room).subst a) := by
  let key : Fin sig.parameters → Fin n := fun i => ⟨start+i.val,by have h := i.isLt; omega⟩
  refine ⟨fun p i => a p (key i),fun i => ok (key i),by simp,?_⟩
  exact (Apply.subst_rename key a (sig.body.toTy .producer)).symm

private def SoundAt {n : Nat} (env : Env) (origin : BoundedRoot) (Bank : Nat) (a : Assignment n)
    (e : Expr) : Prop :=
  ∀ (frames : List (Frame n)) (locals : List Demand) (ctx : List Binding) (start : Nat) (pack : Packet n),
    ScopeAt env origin a locals frames ctx → emit env Bank frames start e = some pack →
    BoundModel a pack.bounds → (∀ needed ∈ pack.needs, Meets a locals needed) →
    LocalTyping env.enums ctx e (pack.body.subst a)

private def RowSoundAt {n : Nat} (env : Env) (origin : BoundedRoot) (Bank : Nat) (a : Assignment n)
    (e : List (Nat × Expr)) : Prop :=
  ∀ (frames : List (Frame n)) (locals : List Demand) (ctx : List Binding) (start : Nat) (pack : RowPacket n),
    ScopeAt env origin a locals frames ctx → emitRows env Bank frames start e = some pack →
    BoundModel a pack.bounds → (∀ needed ∈ pack.needs, Meets a locals needed) →
    FieldsTyping env.enums ctx e (pack.shape.subst a)

private def ArmsSoundAt {n : Nat} (env : Env) (origin : BoundedRoot) (bank : Nat) (a : Assignment n)
    (arms : List (Pattern × Expr)) : Prop :=
  ∀ (frames : List (Frame n)) (locals : List Demand) (ctx : List Binding)
    (mode : Option Nat) (root : Ty (Fin n) .producer) (start : Nat) (pack : Packet n),
    ScopeAt env origin a locals frames ctx →
    emitArms env bank frames mode root start arms = some pack →
    BoundModel a pack.bounds → (∀ needed ∈ pack.needs, Meets a locals needed) →
    ArmsTyping env.enums ctx (caseInput mode (root.subst a)) arms (pack.body.subst a)

private theorem case_sound {n : Nat} (env : Env) (origin : BoundedRoot) (bank : Nat) (a : Assignment n)
    (source : Expr) (arms : List (Pattern × Expr))
    (sourceProof : SoundAt env origin bank a source) (armsProof : ArmsSoundAt env origin bank a arms)
    (frames : List (Frame n)) (locals : List Demand) (ctx : List Binding) (start : Nat) (pack : Packet n)
    (scope : ScopeAt env origin a locals frames ctx)
    (found : (do
      let mode ← caseHead env arms
      let root ← emit env bank frames start source
      let children ← emitArms env bank frames mode root.body (start+width bank source) arms
      some (casePacket mode root children)) = some pack)
    (hs : BoundModel a pack.bounds) (needs : ∀ d ∈ pack.needs, Meets a locals d) :
    LocalTyping env.enums ctx (.caseE source arms) (pack.body.subst a) := by
  cases fam : caseHead env arms with
  | none => simp [fam] at found
  | some mode =>
    cases src : emit env bank frames start source with
    | none => simp [fam,src] at found
    | some lhs =>
      cases each : emitArms env bank frames mode lhs.body (start+width bank source) arms with
      | none => simp [fam,src,each] at found
      | some children =>
        simp [fam,src,each] at found
        subst pack
        cases mode with
        | none =>
          obtain ⟨noTags,nonempty⟩ := caseHead_default env arms fam
          have base := sourceProof frames locals ctx start lhs scope src
            (fun b h => hs b (List.mem_append_left _ h))
            (fun d h => needs d (List.mem_append_left _ h))
          have checked := armsProof frames locals ctx none lhs.body _ children scope each
            (fun b h => hs b (List.mem_append_right _ h))
            (fun d h => needs d (List.mem_append_right _ h))
          apply LocalTyping.caseE base nonempty _ checked
          cases arms with
          | nil => exact False.elim (nonempty rfl)
          | cons hd tl =>
            rcases hd with ⟨pat,body⟩
            rcases default_pat noTags (body := body) List.mem_cons_self with rfl | rfl
            · exact Or.inl ⟨(.bind,body),List.mem_cons_self,rfl⟩
            · exact Or.inl ⟨(.wildcard,body),List.mem_cons_self,rfl⟩
        | some family =>
          have base := sourceProof frames locals ctx start lhs scope src
            (fun b h => hs b (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
            (fun d h => needs d (List.mem_append_left _ h))
          have narrows : Subtype (lhs.body.subst a) (.nominal family) := hs _ List.mem_cons_self
          exact ClosedCase.localTypingOfArms env ctx source family arms _ (caseHead_nominal env arms family fam)
            (LocalTyping.subsume base narrows) (armsProof frames locals ctx (some family) lhs.body _ children scope each
              (fun b h => hs b (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
              (fun d h => needs d (List.mem_append_right _ h)))

/-- Original bodies are typed in the exact mixed binding stack. A computed
let retains the typing of its RHS even when the result is unused. -/
theorem emit_sound_with {n : Nat} (env : Env) (origin : BoundedRoot)
    (declared : origin.Sound env) (Bank : Nat) (a : Assignment n)
    (ok : Intro.Compatible a) (expr : Expr) : SoundAt env origin Bank a expr := by
  apply Expr.rec (motive_1 := SoundAt env origin Bank a) (motive_2 := RowSoundAt env origin Bank a)
    (motive_3 := fun arms =>
      (∀ item, item ∈ arms → SoundAt env origin Bank a item.2) ∧ ArmsSoundAt env origin Bank a arms)
    (motive_4 := fun p => SoundAt env origin Bank a p.2)
    (motive_5 := fun p => SoundAt env origin Bank a p.2) (t := expr)
  all_goals try (intros; exact True.intro)
  case lit =>
    intro v frames locals ctx start pack _ found _ _
    simp [emit] at found
    subst pack
    cases v <;> exact LocalTyping.lit
  case var =>
    intro i frames locals ctx start pack scope returned held needs
    cases selected : frames[i]? with
    | some frame =>
      cases frame with
      | mono t =>
        simp [emit,selected] at returned
        subst pack
        exact LocalTyping.var (scope.mono_read i t selected) BindingTyping.mono
      | captured count j =>
        by_cases room : start<n
        · simp [emit,selected,room] at returned
          subst pack
          let key : Fin n := ⟨start,room⟩
          obtain ⟨rhs,saved,savedIx,owner,look,positive,shape,physical,ownerFound⟩ :=
            scope.captured_read i count j selected
          obtain ⟨input,found,demanded⟩ := needs (j,.param key) List.mem_cons_self
          have same := Option.some.inj (ownerFound.symm.trans found)
          subst input
          have source : LocalTyping env.enums saved (.var savedIx) (a .producer key) :=
            LocalTyping.var physical (BindingTyping.parameter (fun c k q seen => demanded c k q (ok key c k q seen)))
          have typed := CapturedConstant.raisedVariable env.enums count saved savedIx (a .producer key) source
          have readBack : BindingTyping env.enums (.poly rhs saved)
              (CapturedConstant.constantType count (a .producer key)) := by
            rw [shape]
            exact BindingTyping.poly typed
          change LocalTyping env.enums ctx (.var _) ((CapturedConstant.constantType count (.param key)).subst a)
          rw [CapturedConstant.constantSubst]
          exact LocalTyping.var look readBack
        · simp [emit,selected,room] at returned
      | encoded sig =>
        by_cases room : start+sig.parameters≤n ∧ sig.parameters≤Bank
        · simp [emit,selected,room] at returned
          subst pack
          obtain ⟨rhs,saved,look,enc⟩ := scope.encoded_read i sig selected
          exact LocalTyping.var look (BindingTyping.poly
            (ClosedValues.sound env rhs sig saved enc _ (signature_instance a ok sig start room.1)))
        · simp [emit,selected,room] at returned
      | bounded rhsScheme =>
        by_cases room : start+rhsScheme.parameters≤n ∧ rhsScheme.parameters≤Bank
        · simp [emit,selected,room] at returned
          subst pack
          obtain ⟨rhs,licensed,look⟩ := scope.bounded_read i rhsScheme selected
          exact LocalTyping.var look (BindingTyping.poly
            (declared rhs rhsScheme licensed _ (bounded_instance rhsScheme start room.1 a ok held)))
        · simp [emit,selected,room] at returned
      | input j =>
        by_cases room : start<n
        · simp [emit,selected,room] at returned
          subst pack
          let key : Fin n := ⟨start,room⟩
          obtain ⟨input,found,satisfies⟩ := needs (j,.param key) List.mem_cons_self
          exact LocalTyping.var (scope.input_read i j input selected found) (BindingTyping.parameter
            (fun c k q seen => satisfies c k q (ok key c k q seen)))
        · simp [emit,selected,room] at returned
    | none =>
      have atEnv := scope.ambient_read i selected
      cases found : env.locals[i-frames.length]? with
      | none => simp [emit,selected,found] at returned
      | some signature =>
        by_cases room : start+signature.parameters≤n
        · simp [emit,selected,found,room] at returned
          subst pack
          have bind : ctx[i]? = some (.signature signature) := by simpa [found] using atEnv
          exact LocalTyping.var bind (BindingTyping.signature (signature_instance a ok signature start room))
        · simp [emit,selected,found,room] at returned
  case lam =>
    intro body ih frames locals ctx start pack scope found hs needs
    cases compiled : emit env Bank (pushInput frames) start body with
    | none => simp [emit,compiled] at found
    | some inner =>
      simp [emit,compiled] at found
      subst pack
      exact LocalTyping.lam (ih (pushInput frames) ((meet (here inner.needs)).subst a::locals) _ start inner
        (scope.lambda _) compiled hs (Lexical.enterBinder a locals inner.needs needs))
  case letE =>
    intro rhs body lhsIH bodyIH frames locals ctx start pack scope read hs needs
    by_cases val : rhs.isValue = true
    · cases recoded : valueFrame env Bank frames rhs with
      | none => simp [emit,val,recoded] at read
      | some closure =>
        have next : emit env Bank (closure::frames) start body = some pack :=
          by simpa [emit,val,recoded] using read
        obtain ⟨deeper,⟨u,inhabited⟩⟩ := scope.adjoinValue rhs closure recoded
        exact LocalTyping.letValue val inhabited (bodyIH _ locals _ start pack deeper next hs needs)
    · cases first : emit env Bank frames start rhs with
      | none => simp [emit,val,first] at read
      | some source =>
        cases second : emit env Bank (.mono source.body::frames) (start+width Bank rhs) body with
        | none => simp [emit,val,first,second] at read
        | some result =>
          simp [emit,val,first,second] at read
          subst pack
          exact LocalTyping.letMono
            (lhsIH frames locals ctx start source scope first
              (fun c mem => hs c (List.mem_append_left _ mem))
              (fun need mem => needs need (List.mem_append_left _ mem)))
            (bodyIH _ locals _ _ result (.computed scope) second
              (fun c mem => hs c (List.mem_append_right _ mem))
              (fun need mem => needs need (List.mem_append_right _ mem)))
  case record =>
    intro fields ih frames locals ctx start pack scope read hs needs
    cases built : emitRows env Bank frames start fields with
    | none => simp [emit,built] at read
    | some row =>
      simp [emit,built] at read
      subst pack
      exact LocalTyping.record (ih frames locals ctx start row scope built hs needs)
  case field =>
    intro source label ih frames locals ctx start pack scope read hs needs
    by_cases room : start<n
    · cases found : emit env Bank frames (start+1) source with
      | none => simp [emit,room,found] at read
      | some prior =>
        simp [emit,room,found] at read
        subst pack
        have smaller : Subtype (prior.body.subst a) (.record (.cons label (a .producer ⟨start,room⟩) .nil)) :=
          hs _ List.mem_cons_self
        exact LocalTyping.field (LocalTyping.subsume
          (ih frames locals ctx (start+1) prior scope found (fun b hb => hs b (List.mem_cons_of_mem _ hb)) needs) smaller)
    · simp [emit,room] at read
  case app =>
    intro f e fIH eIH frames locals ctx start pack scope got hs needs
    by_cases room : start+1<n
    · let ik : Fin n := ⟨start,by omega⟩
      let pk : Fin n := ⟨start+1,room⟩
      cases left : emit env Bank frames (start+2) f with
      | none => simp [emit,room,left] at got
      | some head =>
        cases mode : demandRoot frames e with
        | some pair =>
          rcases pair with ⟨i,j⟩
          have eq : call head ik pk [] [(j,FieldDemand.pull e (.param ik))] = pack := by
            simpa [emit,room,left,mode,ik,pk] using got
          subst pack
          obtain ⟨input,found,demanded⟩ := needs (j,FieldDemand.pull e (.param ik)) List.mem_cons_self
          have fTyped := LocalTyping.subsume
            (fIH frames locals ctx (start+2) head scope left (Lexical.fnBounds hs)
              (fun pair h => needs pair (List.mem_append_right _ h)))
            (Lexical.headSubtype a head ik pk _ _ hs)
          apply LocalTyping.app fTyped
          apply (FieldDemand.check_root_iff _ _ _ _).mpr
          obtain ⟨root,which⟩ := demandRoot_shape mode
          rw [root]
          apply LocalTyping.var (scope.input_read i j input which found)
          apply BindingTyping.parameter
          intro c k q h
          apply demanded c k q
          simpa only [FieldDemand.pull_subst,Ty.subst] using h
        | none =>
          by_cases safe : tailInput (frames.map Frame.isInput) e = true
          · simp [emit,room,left,mode,safe] at got
          · cases right : emit env Bank frames (start+2+width Bank f) e with
            | none => simp [emit,room,left,mode,safe,right] at got
            | some arg =>
              have eq : call head ik pk (.accepts arg.body (.param ik)::arg.bounds) arg.needs = pack := by
                simpa [emit,room,left,mode,safe,right,ik,pk] using got
              subst pack
              have fTyped := LocalTyping.subsume
                (fIH frames locals ctx (start+2) head scope left (Lexical.fnBounds hs)
                  (fun pair h => needs pair (List.mem_append_right _ h)))
                (Lexical.headSubtype a head ik pk _ _ hs)
              have aTyped := eIH frames locals ctx (start+2+width Bank f) arg scope right
                (fun b mem => Lexical.otherBounds hs b (List.mem_cons_of_mem _ mem))
                (fun pair h => needs pair (List.mem_append_left _ h))
              have fits : Accepts CastTable.empty (arg.body.subst a) (a .demand ik) :=
                Lexical.otherBounds hs _ List.mem_cons_self
              exact LocalTyping.app fTyped (LocalTyping.check aTyped fits)
    · simp [emit,room] at got
  case caseE =>
    intro source arms scrutineeIH armsIH frames locals ctx start pack scope got hs needs
    cases arms with
    | nil => exact case_sound env origin Bank a source [] scrutineeIH armsIH.2 frames locals ctx start pack scope got hs needs
    | cons head tail =>
      cases tail with
      | cons more rest =>
        rcases head with ⟨pat,body⟩
        cases pat <;> exact case_sound env origin Bank a source _ scrutineeIH armsIH.2 frames locals ctx start pack scope got hs needs
      | nil =>
        rcases head with ⟨pat,body⟩
        have bodyIH : SoundAt env origin Bank a body := armsIH.1 (pat,body) List.mem_cons_self
        cases pat with
        | ctor f t k =>
          exact case_sound env origin Bank a source _ scrutineeIH armsIH.2 frames locals ctx start pack scope got hs needs
        | wildcard =>
          cases lhs : emit env Bank frames start source with
          | none => simp [emit,lhs] at got
          | some right =>
            cases rhs : emit env Bank frames (start+width Bank source) body with
            | none => simp [emit,lhs,rhs] at got
            | some arm =>
              simp [emit,lhs,rhs] at got
              subst pack
              exact DefaultCase.wildcard
                (scrutineeIH frames locals ctx start right scope lhs
                  (fun b h => hs b (List.mem_append_left _ h))
                  (fun d h => needs d (List.mem_append_left _ h)))
                (bodyIH frames locals ctx _ arm scope rhs
                  (fun b h => hs b (List.mem_append_right _ h))
                  (fun d h => needs d (List.mem_append_right _ h)))
        | bind =>
          cases lhs : emit env Bank frames start source with
          | none => simp [emit,lhs] at got
          | some right =>
            cases rhs : emit env Bank (.mono right.body::frames) (start+width Bank source) body with
            | none => simp [emit,lhs,rhs] at got
            | some arm =>
              simp [emit,lhs,rhs] at got
              subst pack
              exact DefaultCase.bind
                (scrutineeIH frames locals ctx start right scope lhs
                  (fun b h => hs b (List.mem_append_left _ h))
                  (fun d h => needs d (List.mem_append_left _ h)))
                (bodyIH (.mono right.body::frames) locals (.mono (right.body.subst a)::ctx)
                  _ arm (.computed scope) rhs
                  (fun b h => hs b (List.mem_append_right _ h))
                  (fun d h => needs d (List.mem_append_right _ h)))
  case ctor =>
    intro family tag frames locals ctx start pack scope built _ _
    cases found : MonomorphicCtor.code env family tag with
    | none => simp [emit,found] at built
    | some ty =>
      simp [emit,found] at built
      subst pack
      change LocalTyping env.enums ctx (.ctor family tag) ((MonomorphicCtor.liftClosed ty).subst a)
      rw [MonomorphicCtor.subst_lift_closed]
      exact MonomorphicCtor.code_typed env family tag ty found ctx
  case nil =>
    intro frames locals ctx start row scope got _ _
    simp [emitRows] at got
    subst row
    exact FieldsTyping.nil
  case cons =>
    intro pair tail headIH tailIH frames locals ctx start row scope got hs needs
    rcases pair with ⟨label,e⟩
    cases front : emit env Bank frames start e with
    | none => simp [emitRows,front] at got
    | some head =>
      cases back : emitRows env Bank frames (start+width Bank e) tail with
      | none => simp [emitRows,front,back] at got
      | some rest =>
        simp [emitRows,front,back] at got
        subst row
        exact FieldsTyping.cons
          (headIH frames locals ctx start head scope front
            (fun b hb => hs b (List.mem_append_left _ hb)) (fun need used => needs need (List.mem_append_left _ used)))
          (tailIH frames locals ctx (start+width Bank e) rest scope back
            (fun b hb => hs b (List.mem_append_right _ hb)) (fun need used => needs need (List.mem_append_right _ used)))
  case mk => intro _ _ ih; exact ih
  case nil =>
    refine ⟨fun item absent => by simp at absent,?_⟩
    intro frames locals ctx mode root start pack scope hit hs needs
    simp [emitArms] at hit
    subst pack
    exact ArmsTyping.nil
  case cons =>
    intro head tail atHead atTail
    constructor
    · intro item member
      rcases List.mem_cons.mp member with rfl | later
      · exact atHead
      · exact atTail.1 item later
    · intro frames locals ctx mode root start pack scope hit hs needs
      rcases head with ⟨pattern,body⟩
      cases coded : armCodes env mode pattern with
      | none => simp [emitArms,coded] at hit
      | some codes =>
        let prep := codeFrames root codes ++ frames
        cases pos : emit env Bank prep start body with
        | none => simp [emitArms,coded,prep,pos] at hit
        | some front =>
          cases rest : emitArms env Bank frames mode root (start+width Bank body) tail with
          | none => simp [emitArms,coded,rest] at hit
          | some back =>
            simp [emitArms,coded,prep,pos,rest] at hit
            subst pack
            have first := atHead prep locals _ start front (scope.codes root codes) pos
              (fun c h => hs c (List.mem_append_left _ h)) (fun d h => needs d (List.mem_append_left _ h))
            have later := atTail.2 frames locals ctx mode root _ back scope rest
              (fun c h => hs c (List.mem_append_right _ h)) (fun d h => needs d (List.mem_append_right _ h))
            have upL : Subtype (front.body.subst a) ((unionArms front back).body.subst a) :=
              fun c d h => ((Order.accepts_union_iff _ _ _ _).mp h).1
            have upR : Subtype (back.body.subst a) ((unionArms front back).body.subst a) :=
              fun c d h => ((Order.accepts_union_iff _ _ _ _).mp h).2
            exact ArmsTyping.cons (armCodes_matches env mode pattern (root.subst a) codes coded)
              (LocalTyping.subsume first upL) (DefaultCase.arms_subsume later upR)
  case mk => intro _ _ ih; exact ih
  all_goals simp [SoundAt,emit]

theorem emit_sound {n : Nat} (env : Env) (Bank : Nat) (a : Assignment n)
    (ok : Intro.Compatible a) (expr : Expr) : SoundAt env none Bank a expr :=
  emit_sound_with env none (BoundedRoot.Sound.empty env) Bank a ok expr

end Yulang.Goal.MixedMono
