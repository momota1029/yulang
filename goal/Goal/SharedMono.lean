import Goal.LexicalWitness
import Goal.ComputedLet

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedMono

open Lexical

/- A monomorphic read uses the entire producer expression of the right-hand
packet, not one fresh instance of the right-hand scheme. Body allocation is
disjoint from the right-hand packet. Lambda capture will need a further scope
generalization; this path handles the first-order body syntax for now. -/
mutual
  def emitWith {n : Nat} (env : Env) (bank : Nat) (readSlot : Nat → Option (Packet n))
      (depth start : Nat) : Expr → Option (Packet n)
    | .lit v => some ⟨Intro.literalBody v,[],[]⟩
    | .var i =>
      if depth ≤ i then
        match i-depth with
        | 0 => readSlot start
        | j+1 =>
          match env.locals[j]? with
          | none => none
          | some sig =>
            if h : start+sig.parameters ≤ n then
              some ⟨renamedSignature sig start h,[],[]⟩
            else none
      else none
    | .lam body =>
      (emitWith env bank readSlot (depth+1) start body).map
        (fun result => ⟨.arrow .any result.body,result.bounds,result.needs⟩)
    | .record fields => (emitRowsWith env bank readSlot depth start fields).map RowPacket.asValue
    | .field source label =>
      if room : start<n then
        (emitWith env bank readSlot depth (start+1) source).map (projection label ⟨start,room⟩)
      else none
    | .app fn arg =>
      if room : start+1<n then
        let input : Fin n := ⟨start,by omega⟩
        let output : Fin n := ⟨start+1,room⟩
        match emitWith env bank readSlot depth (start+2) fn with
        | none => none
        | some f =>
          (emitWith env bank readSlot depth (start+2+slots bank fn) arg).map
            (fun a => call f input output (.accepts a.body (.param input)::a.bounds) [])
      else none
    | _ => none
  termination_by structural e => e

  def emitRowsWith {n : Nat} (env : Env) (bank : Nat) (readSlot : Nat → Option (Packet n))
      (depth start : Nat) : List (Nat × Expr) → Option (RowPacket n)
    | [] => some (rowNil n)
    | (label,e)::tail =>
      match emitWith env bank readSlot depth start e with
      | none => none
      | some value =>
        (emitRowsWith env bank readSlot depth (start+slots bank e) tail).map (rowCons label value)
  termination_by structural fields => fields
end

def monoRead {n : Nat} (anchor : Ty (Fin n) .producer) (_ : Nat) : Option (Packet n) :=
  some ⟨anchor,[],[]⟩

abbrev emit {n : Nat} (env : Env) (bank : Nat) (anchor : Ty (Fin n) .producer) :=
  emitWith env bank (monoRead anchor) 0

abbrev emitRow {n : Nat} (env : Env) (bank : Nat) (anchor : Ty (Fin n) .producer) :=
  emitRowsWith env bank (monoRead anchor) 0

def scopeWith (env : Env) (b : Binding) : List Binding :=
  b :: env.locals.map Binding.signature

def scopeScoped (env : Env) (b : Binding) (locals : List Demand) : List Binding :=
  locals.map Binding.parameter ++ scopeWith env b

theorem scopedLookup (env : Env) (b : Binding) (locals : List Demand) {i : Nat}
    (later : locals.length≤i) :
    (scopeScoped env b locals)[i]? = (scopeWith env b)[i-locals.length]? := by
  rw [scopeScoped,List.getElem?_append_right (by simpa using later),List.length_map]

abbrev scope (env : Env) (mono : MonoTy) : List Binding :=
  scopeWith env (.mono mono)

theorem lookupAmbientWith (env : Env) (b : Binding) {i : Nat} {sig : Signature}
    (entry : env.locals[i]? = some sig) :
    (scopeWith env b)[i+1]? = some (.signature sig) := by
  simp [scopeWith,entry]

theorem lookupAmbient (env : Env) (mono : MonoTy) {i : Nat} {sig : Signature}
    (entry : env.locals[i]? = some sig) :
    (scope env mono)[i+1]? = some (.signature sig) :=
  lookupAmbientWith env (.mono mono) entry

private theorem base_signature {n : Nat} (a : Assignment n) (ok : Intro.Compatible a)
    (sig : Signature) (start : Nat) (room : start+sig.parameters≤n) :
    sig.Instance ((renamedSignature sig start room).subst a) := by
  let key : Fin sig.parameters → Fin n := fun i => ⟨start+i.val,by have h := i.isLt; omega⟩
  refine ⟨fun p i => a p (key i),fun i => ok (key i),by simp,?_⟩
  exact (Apply.subst_rename key a (sig.body.toTy .producer)).symm

abbrev BoundModel {n : Nat} (a : Assignment n) (bounds : List (Bound (Fin n))) : Prop :=
  ∀ b ∈ bounds, Apply.Holds a b

theorem emitWith_sound (env : Env) (bank : Nat) {n : Nat} (readSlot : Nat → Option (Packet n))
    (binding : Binding) (a : Assignment n) (ok : Intro.Compatible a)
    (slotSound : ∀ start packet, readSlot start = some packet → BoundModel a packet.bounds →
      BindingTyping env.enums binding (packet.body.subst a))
    (expr : Expr) :
    ∀ (locals : List Demand) start pack, emitWith env bank readSlot locals.length start expr = some pack → BoundModel a pack.bounds →
      LocalTyping env.enums (scopeScoped env binding locals) expr (pack.body.subst a) := by
  apply Expr.rec
    (motive_1 := fun e => ∀ (locals : List Demand) start pack, emitWith env bank readSlot locals.length start e = some pack →
      BoundModel a pack.bounds → LocalTyping env.enums (scopeScoped env binding locals) e (pack.body.subst a))
    (motive_2 := fun fields => ∀ (locals : List Demand) start rows, emitRowsWith env bank readSlot locals.length start fields = some rows →
      BoundModel a rows.bounds → FieldsTyping env.enums (scopeScoped env binding locals) fields (rows.shape.subst a))
    (motive_3 := fun _ => True)
    (motive_4 := fun pair => ∀ (locals : List Demand) start pack, emitWith env bank readSlot locals.length start pair.2 = some pack →
      BoundModel a pack.bounds → LocalTyping env.enums (scopeScoped env binding locals) pair.2 (pack.body.subst a))
    (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  case lit =>
    intro v locals start pack read _
    simp [emitWith] at read
    subst pack
    cases v <;> exact LocalTyping.lit
  case var =>
    intro i locals start pack read hs
    by_cases later : locals.length≤i
    · have located := scopedLookup env binding locals later
      cases relative : i-locals.length with
      | zero =>
        simp [emitWith,later,relative] at read
        exact LocalTyping.var (by simpa [relative,scopeWith] using located) (slotSound start pack read hs)
      | succ index =>
        cases found : env.locals[index]? with
        | none => simp [emitWith,later,relative,found] at read
        | some sig =>
          by_cases room : start+sig.parameters≤n
          · simp [emitWith,later,relative,found,room] at read
            subst pack
            have known : (scopeScoped env binding locals)[i]? = some (.signature sig) := by
              rw [located,relative]
              exact lookupAmbientWith env binding found
            exact LocalTyping.var known (BindingTyping.signature (base_signature a ok sig start room))
          · simp [emitWith,later,relative,found,room] at read
    · simp [emitWith,later] at read
  case lam =>
    intro body ih locals start pack read hs
    cases generated : emitWith env bank readSlot (locals.length+1) start body with
    | none => simp [emitWith,generated] at read
    | some inner =>
      simp [emitWith,generated] at read
      subst pack
      exact LocalTyping.lam (ih (.any::locals) start inner generated hs)
  case record =>
    intro fields ih locals start pack read hs
    cases built : emitRowsWith env bank readSlot locals.length start fields with
    | none => simp [emitWith,built] at read
    | some row =>
      simp [emitWith,built] at read
      subst pack
      exact LocalTyping.record (ih locals start row built hs)
  case field =>
    intro source label ih locals start pack read hs
    by_cases room : start<n
    · cases found : emitWith env bank readSlot locals.length (start+1) source with
      | none => simp [emitWith,room,found] at read
      | some prior =>
        simp [emitWith,room,found] at read
        subst pack
        have smaller : Subtype (prior.body.subst a) (.record (.cons label (a .producer ⟨start,room⟩) .nil)) :=
          hs _ List.mem_cons_self
        exact LocalTyping.field (LocalTyping.subsume
          (ih locals (start+1) prior found (fun b hb => hs b (List.mem_cons_of_mem _ hb))) smaller)
    · simp [emitWith,room] at read
  case app =>
    intro f e fIH eIH locals start pack got hs
    by_cases room : start+1<n
    · let ik : Fin n := ⟨start,by omega⟩
      let ok : Fin n := ⟨start+1,room⟩
      cases left : emitWith env bank readSlot locals.length (start+2) f with
      | none => simp [emitWith,room,left] at got
      | some head =>
        cases right : emitWith env bank readSlot locals.length (start+2+slots bank f) e with
        | none => simp [emitWith,room,left,right] at got
        | some arg =>
          have Eq : call head ik ok (.accepts arg.body (.param ik)::arg.bounds) [] = pack := by
            simpa [emitWith,room,left,right,ik,ok] using got
          subst pack
          have headTy := fIH locals (start+2) head left (fun b mem =>
            hs b (List.mem_cons_of_mem _ (List.mem_append_left _ mem)))
          have argTy := eIH locals (start+2+slots bank f) arg right (fun b mem =>
            hs b (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ mem))))
          have arrow : Subtype (head.body.subst a) (.arrow (a .demand ik) (a .producer ok)) :=
            hs _ List.mem_cons_self
          have fits : Accepts CastTable.empty (arg.body.subst a) (a .demand ik) :=
            hs _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          exact LocalTyping.app (LocalTyping.subsume headTy arrow) (LocalTyping.check argTy fits)
    · simp [emitWith,room] at got
  case nil =>
    intro locals start row got _
    simp [emitRowsWith] at got
    subst row
    exact FieldsTyping.nil
  case cons =>
    intro pair tail headIH tailIH locals start row got hs
    rcases pair with ⟨label,e⟩
    cases front : emitWith env bank readSlot locals.length start e with
    | none => simp [emitRowsWith,front] at got
    | some head =>
      cases back : emitRowsWith env bank readSlot locals.length (start+slots bank e) tail with
      | none => simp [emitRowsWith,front,back] at got
      | some rest =>
        simp [emitRowsWith,front,back] at got
        subst row
        exact FieldsTyping.cons (headIH locals start head front (fun b hb => hs b (List.mem_append_left _ hb)))
          (tailIH locals (start+slots bank e) rest back (fun b hb => hs b (List.mem_append_right _ hb)))
  case mk =>
    intro label e ih
    exact ih
  all_goals intros; simp [emitWith] at *

theorem emit_sound (env : Env) (bank : Nat) {n : Nat} (anchor : Ty (Fin n) .producer)
    (a : Assignment n) (ok : Intro.Compatible a) (expr : Expr) :
    ∀ start pack, emit env bank anchor start expr = some pack → BoundModel a pack.bounds →
      LocalTyping env.enums (scope env (anchor.subst a)) expr (pack.body.subst a) := by
  apply emitWith_sound env bank (monoRead anchor) (.mono (anchor.subst a)) a ok ?_ expr []
  intro start packet got _
  simp [monoRead] at got
  subst packet
  exact BindingTyping.mono

abbrev width (env : Env) (body : Expr) := slots (Intro.signatureCapacity env.locals) body
abbrev count (env : Env) (rhs : Scheme) (body : Expr) := rhs.parameters + width env body

def anchor (env : Env) (rhs : Scheme) (body : Expr) : Ty (Fin (count env rhs body)) .producer :=
  rhs.body.subst (fun _ i => .param (Apply.leftIndex (width env body) i))

abbrev build (env : Env) (rhs : Scheme) (body : Expr) (packet : Packet (count env rhs body)) : Scheme :=
  ⟨count env rhs body,rhs.bounds.map (Apply.mapBound (Apply.leftIndex (width env body))) ++ packet.bounds,packet.body⟩

def run (env : Env) (rhs : Scheme) (body : Expr) : Option Scheme :=
  match emit env (Intro.signatureCapacity env.locals) (anchor env rhs body) rhs.parameters body with
  | none => none
  | some packet =>
    let result := build env rhs body packet
    if LexicalWitness.hasWitness result then some result else none

theorem run_shape (env : Env) (rhs : Scheme) (body : Expr) (result : Scheme)
    (found : run env rhs body = some result) :
    ∃ packet, emit env (Intro.signatureCapacity env.locals) (anchor env rhs body) rhs.parameters body = some packet ∧
      result = build env rhs body packet ∧ LexicalWitness.hasWitness result = true := by
  unfold run at found
  cases got : emit env (Intro.signatureCapacity env.locals) (anchor env rhs body) rhs.parameters body with
  | none => simp [got] at found
  | some packet =>
    by_cases good : LexicalWitness.hasWitness (build env rhs body packet) = true
    · simp [got,good] at found
      subst result
      exact ⟨packet,rfl,rfl,good⟩
    · simp [got,good] at found

theorem fork_instance (env : Env) (rhs : Scheme) (body : Expr) (packet : Packet (count env rhs body))
    (result : MonoTy) (valid : (build env rhs body packet).Instance result) :
    ∃ a : Assignment (count env rhs body),
      Intro.Compatible a ∧ rhs.Instance ((anchor env rhs body).subst a) ∧
      BoundModel a packet.bounds ∧ result = packet.body.subst a := by
  obtain ⟨a,good,all,rfl⟩ := valid
  let map := Apply.leftIndex (n := rhs.parameters) (width env body)
  have full : BoundModel a (build env rhs body packet).bounds := fun b h => by cases b <;> exact all _ h
  refine ⟨a,good,?_,fun b hb => full b (List.mem_append_right _ hb),rfl⟩
  change rhs.Instance ((rhs.body.subst (fun _ i => .param (map i))).subst a)
  rw [Apply.subst_rename]
  refine ⟨fun p i => a p (map i),fun i => good (map i),?_,rfl⟩
  intro b mem
  have satisfied := (Apply.holds_mapBound map a b).mp
    (full _ (List.mem_append_left _ (List.mem_map_of_mem mem)))
  cases b <;> exact satisfied

theorem run_sound (env : Env) (rhs : Scheme) (body : Expr) (result : Scheme)
    (found : run env rhs body = some result) :
    (∃ t, result.Instance t) ∧ ∀ t, result.Instance t →
      ∃ u, rhs.Instance u ∧ LocalTyping env.enums (scope env u) body t := by
  obtain ⟨packet,read,rfl,witness⟩ := run_shape env rhs body result found
  refine ⟨LexicalWitness.witnessed _ witness,?_⟩
  intro t h
  obtain ⟨a,ok,rhsInst,held,rfl⟩ := fork_instance env rhs body packet t h
  exact ⟨_,rhsInst,emit_sound env _ _ a ok body _ _ read held⟩

end Yulang.Goal.SharedMono

