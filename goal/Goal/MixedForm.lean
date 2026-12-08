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
computed lets, plus record/field/lambda/application syntax. -/
mutual
  def Plain (ambient : Nat) (flags : List Bool) : Expr → Prop
    | .var i => i<flags.length+ambient
    | .lit _ => True
    | .lam body => Plain ambient (true::flags) body
    | .letE rhs body => rhs.isValue = false ∧ Plain ambient flags rhs ∧ Plain ambient (false::flags) body
    | .app fn arg => Plain ambient flags fn ∧
        (directInput flags arg = true ∨ (tailInput flags arg = false ∧ Plain ambient flags arg))
    | .record fields => PlainRows ambient flags fields
    | .field e _ => Plain ambient flags e
    | _ => False
  termination_by structural e => e

  def PlainRows (ambient : Nat) (flags : List Bool) : List (Nat × Expr) → Prop
    | [] => True
    | (_,term)::tail => Plain ambient flags term ∧ PlainRows ambient flags tail
  termination_by structural fields => fields
end

def FrameRoom {n : Nat} (bank : Nat) (frames : List (Frame n)) : Prop :=
  ∀ s, Frame.encoded s ∈ frames → s.parameters≤bank

theorem pushFlags {n : Nat} (frames : List (Frame n)) :
    (pushInput frames).map Frame.isInput = true::frames.map Frame.isInput := by
  simp only [pushInput,List.map_cons,Frame.isInput,List.map_map]
  congr 1
  apply List.map_congr_left
  intro f _
  cases f <;> rfl

theorem frameRoomInput {n : Nat} {bank : Nat} {frames : List (Frame n)} (good : FrameRoom bank frames) :
    FrameRoom bank (pushInput frames) := by
  intro sig seen
  rcases List.mem_cons.mp seen with impossible | tail
  · cases impossible
  · obtain ⟨t,h,piece⟩ := List.mem_map.mp tail
    cases t with
    | input k => cases piece
    | mono v => cases piece
    | captured k j => cases piece
    | encoded base =>
      change Frame.encoded base = Frame.encoded sig at piece
      cases piece
      exact good sig h

theorem frameRoomMono {n : Nat} {bank : Nat} {frames : List (Frame n)} (good : FrameRoom bank frames)
    (ty : Ty (Fin n) .producer) : FrameRoom bank (.mono ty::frames) := by
  intro sig seen
  rcases List.mem_cons.mp seen with impossible | tail
  · cases impossible
  · exact good sig tail

private def EmissionAt (env : Env) (bank n : Nat) (term : Expr) : Prop :=
  ∀ (frames : List (Frame n)) (start : Nat), start+width bank term ≤ n →
    FrameRoom bank frames → Plain env.locals.length (frames.map Frame.isInput) term →
    ∃ pack : Packet n, emit env bank frames start term = some pack

private def RowEmissionAt (env : Env) (bank n : Nat) (term : List (Nat × Expr)) : Prop :=
  ∀ (frames : List (Frame n)) (start : Nat), start+widths bank term ≤ n →
    FrameRoom bank frames → PlainRows env.locals.length (frames.map Frame.isInput) term →
    ∃ pack : RowPacket n, emitRows env bank frames start term = some pack

/-- Front-end existence is separate from finite-type witness search. Once
there is enough space, every term in the stated form emits a packet. -/
theorem emit_plain (env : Env) (bank n : Nat) (capacity : ∀ s ∈ env.locals, s.parameters≤bank)
    (term : Expr) : EmissionAt env bank n term := by
  apply Expr.rec (motive_1 := EmissionAt env bank n) (motive_2 := RowEmissionAt env bank n)
    (motive_3 := fun _ => True) (motive_4 := fun h => EmissionAt env bank n h.2)
    (motive_5 := fun _ => True) (t := term)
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
        have cap := coherent sig (List.mem_of_getElem? selected)
        have room : start+sig.parameters≤n ∧ sig.parameters≤bank := ⟨by omega,cap⟩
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
    have child : Plain env.locals.length ((pushInput frames).map Frame.isInput) body := by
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
  all_goals simp [EmissionAt,Plain]

theorem source_has_packet (env : Env) (source : Expr) (form : Plain env.locals.length [] source) :
    ∃ pack : Packet (bodyWidth env source), emit env (bank env source) [] 0 source = some pack :=
  emit_plain env _ _ (bankEnough env source) source [] 0 (by simp)
    (by intro sig no; simp at no) form

/-- Conditional completeness of the generated finite instance family, not
the success of the executable witness procedure. The root has no deferred
lambda observations. This localizes the remaining search obligation. -/
theorem typed_plain_has_ground_model (env : Env) (source : Expr) (t : MonoTy)
    (form : Plain env.locals.length [] source) (typed : Typing env source t) :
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

end Yulang.Goal.MixedMono
