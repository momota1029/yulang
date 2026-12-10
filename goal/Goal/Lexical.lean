import Goal.Apply
import Goal.FunctionOrder
import Goal.FieldDemand

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.Lexical

abbrev Need (n : Nat) := Nat × Ty (Fin n) .demand

/-- Besides the result and ordinary bounds, a subtree records the demands
of each local binder it actually reads. Binder indices are lexical de Bruijn
indices, not identities of inference metavariables. -/
structure Packet (n : Nat) where
  body : Ty (Fin n) .producer
  bounds : List (Bound (Fin n))
  needs : List (Need n)

structure RowPacket (n : Nat) where
  shape : RecordTy (Fin n) .producer
  bounds : List (Bound (Fin n))
  needs : List (Need n)

def RowPacket.asValue {n : Nat} (r : RowPacket n) : Packet n :=
  ⟨.record r.shape,r.bounds,r.needs⟩

def rowNil (n : Nat) : RowPacket n := ⟨.nil,[],[]⟩

def rowCons {n : Nat} (label : Nat) (value : Packet n) (rest : RowPacket n) : RowPacket n :=
  ⟨.cons label value.body rest.shape,value.bounds ++ rest.bounds,value.needs ++ rest.needs⟩

def here {n : Nat} (needs : List (Need n)) : List (Ty (Fin n) .demand) :=
  needs.filterMap (fun
    | (0,d) => some d
    | (_+1,_) => none)

def outer {n : Nat} (needs : List (Need n)) : List (Need n) :=
  needs.filterMap (fun
    | (0,_) => none
    | (j+1,d) => some (j,d))

def meet {n : Nat} : List (Ty (Fin n) .demand) → Ty (Fin n) .demand
  | [] => .any
  | [d] => d
  | d :: e :: tail => .inter d (meet (e :: tail))

def localIndex (depth : Nat) : Expr → Option Nat
  | .var i => if i < depth then some i else none
  | _ => none

theorem localIndex_spec {depth : Nat} {expr : Expr} {i : Nat}
    (found : localIndex depth expr = some i) : expr = .var i ∧ i < depth := by
  cases expr with
  | var j =>
    by_cases h : j < depth
    · have equal : j = i := by simpa [localIndex,h] using found
      subst i
      exact ⟨rfl,h⟩
    · simp [localIndex,h] at found
  | _ => simp [localIndex] at found

/-- A projection chain rooted in a lexical binder may be checked by passing
the folded record demand directly to that binder, without synthesizing it.
Other negative projections remain outside this lexical entry. -/
def isProjection : Expr → Bool
  | .field _ _ => true
  | _ => false

def localPath (depth : Nat) (e : Expr) : Option Nat :=
  localIndex depth (FieldDemand.root e)

/-- A projection spine not rooted in a local binder has a producer
anchor. Let roots are not emitted by this syntax-directed pass. -/
def producerArgumentRoot (depth : Nat) (e : Expr) : Bool :=
  match FieldDemand.root e with
  | .var i => decide (depth ≤ i)
  | .letE _ _ => false
  | _ => true

def unsupportedArg (depth : Nat) (e : Expr) : Bool :=
  (localPath depth e).isNone && !(producerArgumentRoot depth e)

theorem localPath_spec {depth : Nat} {e : Expr} {i : Nat}
    (got : localPath depth e = some i) : FieldDemand.root e = .var i ∧ i < depth :=
  localIndex_spec got

theorem anchored_arg_of_none {depth : Nat} {e : Expr} (h : localPath depth e = none)
    (ok : unsupportedArg depth e = false) : producerArgumentRoot depth e = true := by
  simpa [unsupportedArg,h] using ok

mutual
  def slots (bank : Nat) : Expr → Nat
    | .var _ => max 1 bank
    | .lam body => slots bank body
    | .record fields => slotsRow bank fields
    | .field source _ => 1 + slots bank source
    | .app fn arg => 2 + slots bank fn + slots bank arg
    | _ => 0
  termination_by structural e => e
  def slotsRow (bank : Nat) : List (Nat × Expr) → Nat
    | [] => 0
    | (_,expr)::tail => slots bank expr + slotsRow bank tail
  termination_by structural fields => fields
end

def renamedSignature {n : Nat} (sig : Signature) (start : Nat)
    (fits : start + sig.parameters ≤ n) : Ty (Fin n) .producer :=
  (sig.body.toTy .producer).subst (fun _ i =>
    .param ⟨start+i.val, by have k := i.isLt; omega⟩)

def call {n : Nat} (fn : Packet n) (input output : Fin n)
    (argumentBounds : List (Bound (Fin n))) (argumentNeeds : List (Need n)) : Packet n :=
  ⟨.param output, .subtype fn.body (.arrow (.param input) (.param output)) ::
    fn.bounds ++ argumentBounds, argumentNeeds ++ fn.needs⟩

def projection {n : Nat} (label : Nat) (result : Fin n) (source : Packet n) : Packet n :=
  ⟨.param result,
    .subtype source.body (.record (.cons label (.param result) .nil)) :: source.bounds,
    source.needs⟩

/- Syntax-directed finite constraint generation. This function does not
decide finite satisfiability. In particular a returned packet is not itself
an inference success. Both occurrences in `λx. x x` refer to the same binder
and every positive read has its own type metavariable. -/
mutual
  def emit (locals : List Signature) (bank n depth next : Nat) :
      Expr → Option (Packet n)
    | .lit literal => some ⟨Intro.literalBody literal,[],[]⟩
    | .var i =>
      if i < depth then
        if room : next < n then
          let key : Fin n := ⟨next,room⟩
          some ⟨.param key,[],[(i,.param key)]⟩
        else none
      else
        match locals[i-depth]? with
        | none => none
        | some sig =>
          if fits : next + sig.parameters ≤ n then
            some ⟨renamedSignature sig next fits,[],[]⟩
          else none
    | .lam e =>
      (emit locals bank n (depth+1) next e).map
        (fun pack => ⟨.arrow (meet (here pack.needs)) pack.body, pack.bounds, outer pack.needs⟩)
    | .record fields => (emitRow locals bank n depth next fields).map RowPacket.asValue
    | .field source label =>
      if fit : next < n then
        (emit locals bank n depth (next+1) source).map (projection label ⟨next,fit⟩)
      else none
    | .app ef ea =>
      if unsupportedArg depth ea then none else
        if fits : next+1 < n then
          let input : Fin n := ⟨next,by omega⟩
          let output : Fin n := ⟨next+1,fits⟩
          match emit locals bank n depth (next+2) ef with
          | none => none
          | some fn =>
            match localPath depth ea with
            | some i => some (call fn input output [] [(i,FieldDemand.pull ea (.param input))])
            | none =>
              (emit locals bank n depth (next+2+slots bank ef) ea).map
                (fun arg => call fn input output (.accepts arg.body (.param input) :: arg.bounds) arg.needs)
        else none
    | _ => none
  termination_by structural e => e

  def emitRow (locals : List Signature) (bank n depth start : Nat) :
      List (Nat × Expr) → Option (RowPacket n)
    | [] => some (rowNil n)
    | (label,expr)::tail =>
      match emit locals bank n depth start expr with
      | none => none
      | some value =>
        (emitRow locals bank n depth (start+slots bank expr) tail).map (rowCons label value)
  termination_by structural fields => fields
end

def deferredRoot : Expr → Bool
  | .field _ _ | .record _ => true
  | _ => false

/-- Allocate one closed packet from the syntax, independently of the
public policy for dispatching top-level records and projections. -/
def generateCore (env : Env) (expr : Expr) : Option Scheme :=
  let bank := Intro.signatureCapacity env.locals
  let n := slots bank expr
  match emit env.locals bank n 0 0 expr with
  | some pack =>
    if pack.needs.isEmpty then some ⟨n,pack.bounds,pack.body⟩ else none
  | none => none

/-- Preserve the actual composition entry's choice of returned scheme.
Both entries now refer to the same underlying constraint generation. -/
def generate (env : Env) (expr : Expr) : Option Scheme :=
  if deferredRoot expr then none else generateCore env expr

theorem generate_eq_core (env : Env) (expr : Expr) (usesLexical : deferredRoot expr = false) :
    generate env expr = generateCore env expr := by
  simp [generate,usesLexical]

abbrev Assignment (n : Nat) := (p : Polarity) → Fin n → Ty Empty p

def Meets {n : Nat} (a : Assignment n) (locals : List Demand) (pair : Need n) : Prop :=
  ∃ available, locals[pair.1]? = some available ∧
    ∀ (casts : CastTable) (k : Nat) (q : Probe),
      q.holdsAt casts k (pair.2.subst a) → q.holdsAt casts k available

private theorem observeMeet {n : Nat} (a : Assignment n) (casts : CastTable) (k : Nat) (q : Probe)
    (values : List (Ty (Fin n) .demand)) (d : Ty (Fin n) .demand) (used : d ∈ values)
    (observed : q.holdsAt casts k (d.subst a)) :
    q.holdsAt casts k ((meet values).subst a) := by
  induction values with
  | nil => simp at used
  | cons val rest ih =>
    cases rest with
    | nil =>
      have same := List.mem_singleton.mp used
      subst val
      exact observed
    | cons other tail =>
      have goal := (Order.demand_inter_probes casts (val.subst a)
        ((meet (other::tail)).subst a) k q).mpr
      rcases List.mem_cons.mp used with same | more
      · subst val
        exact goal (.inl observed)
      · exact goal (.inr (ih more))

theorem enterBinder {n : Nat} (a : Assignment n) (locals : List Demand)
    (needs : List (Need n))
    (earlier : ∀ pair ∈ outer needs, Meets a locals pair) :
    ∀ pair ∈ needs, Meets a ((meet (here needs)).subst a :: locals) pair := by
  intro pair used
  obtain ⟨i,d⟩ := pair
  cases i with
  | zero =>
    have mem : d ∈ here needs :=
      List.mem_filterMap.mpr ⟨(0,d),used,rfl⟩
    exact ⟨_,rfl,fun casts k q seen => observeMeet a casts k q _ d mem seen⟩
  | succ index =>
    have survived : (index,d) ∈ outer needs :=
      List.mem_filterMap.mpr ⟨(index+1,d),used,rfl⟩
    obtain ⟨inp, hit, h⟩ := earlier (index,d) survived
    exact ⟨inp,hit,h⟩

def context (env : Env) (inputs : List Demand) : List Binding :=
  inputs.map Binding.parameter ++ env.locals.map Binding.signature

theorem lookupLocal (env : Env) {locals : List Demand} {i : Nat} {d : Demand}
    (h : locals[i]? = some d) : (context env locals)[i]? = some (.parameter d) := by
  have lt : i < locals.length := (List.getElem?_eq_some_iff.mp h).1
  rw [context, List.getElem?_append_left (by simpa using lt), List.getElem?_map, h]
  rfl

theorem lookupOuter (env : Env) (locals : List Demand) {i : Nat} {sig : Signature}
    (outside : ¬i < locals.length) (h : env.locals[i-locals.length]? = some sig) :
    (context env locals)[i]? = some (.signature sig) := by
  rw [context, List.getElem?_append_right (by simpa using Nat.le_of_not_gt outside), List.length_map,
    List.getElem?_map,h]
  rfl

private theorem readSignature {n : Nat} (a : Assignment n) (good : Intro.Compatible a)
    (sig : Signature) (offset : Nat) (fits : offset + sig.parameters ≤ n) :
    sig.Instance ((renamedSignature sig offset fits).subst a) := by
  let map : Fin sig.parameters → Fin n := fun i => ⟨offset+i.val,by have ht := i.isLt; omega⟩
  refine ⟨fun p i => a p (map i), fun i => good (map i), by simp, ?_⟩
  exact (Apply.subst_rename map a (sig.body.toTy .producer)).symm


theorem headSubtype {n : Nat} (a : Assignment n) (fn : Packet n) (input output : Fin n)
    (more : List (Bound (Fin n))) (need : List (Need n))
    (held : ∀ b ∈ (call fn input output more need).bounds, Apply.Holds a b) :
    Subtype (fn.body.subst a) (.arrow (a .demand input) (a .producer output)) := by
  have learned := held (.subtype fn.body (.arrow (.param input) (.param output))) List.mem_cons_self
  exact learned

theorem fnBounds {n : Nat} {a : Assignment n} {fn : Packet n} {input output : Fin n}
    {more : List (Bound (Fin n))} {need : List (Need n)}
    (held : ∀ b ∈ (call fn input output more need).bounds, Apply.Holds a b) :
    ∀ b ∈ fn.bounds, Apply.Holds a b :=
  fun b mem => held b (List.mem_cons_of_mem _ (List.mem_append_left _ mem))

theorem otherBounds {n : Nat} {a : Assignment n} {fn : Packet n} {input output : Fin n}
    {more : List (Bound (Fin n))} {need : List (Need n)}
    (held : ∀ b ∈ (call fn input output more need).bounds, Apply.Holds a b) :
    ∀ b ∈ more, Apply.Holds a b :=
  fun b mem => held b (List.mem_cons_of_mem _ (List.mem_append_right _ mem))

/-- From every assignment satisfying its finite constraints and lexical
input demands, obtain a derivation in the unchanged independent judgement.
This is generation soundness, not a decision procedure for satisfiability. -/
private theorem emit_sound_both (env : Env) {bank n : Nat} (a : Assignment n) (coherent : Intro.Compatible a)
    (expr : Expr) :
    ∀ (locals : List Demand) next (pack : Packet n),
      emit env.locals bank n locals.length next expr = some pack →
      (∀ b ∈ pack.bounds, Apply.Holds a b) →
      (∀ pair ∈ pack.needs, Meets a locals pair) →
        LocalTyping env.enums (context env locals) expr (pack.body.subst a) := by
  apply Expr.rec (motive_1 := fun e =>
    ∀ locals next (pack : Packet n), emit env.locals bank n locals.length next e = some pack →
      (∀ b ∈ pack.bounds, Apply.Holds a b) →
      (∀ pair ∈ pack.needs, Meets a locals pair) →
      LocalTyping env.enums (context env locals) e (pack.body.subst a))
    (motive_2 := fun fields =>
      ∀ locals next (row : RowPacket n), emitRow env.locals bank n locals.length next fields = some row →
        (∀ b ∈ row.bounds, Apply.Holds a b) →
        (∀ pair ∈ row.needs, Meets a locals pair) →
          FieldsTyping env.enums (context env locals) fields (row.shape.subst a))
    (motive_3 := fun _ => True)
    (motive_4 := fun pair =>
      ∀ locals next (pack : Packet n), emit env.locals bank n locals.length next pair.2 = some pack →
        (∀ b ∈ pack.bounds, Apply.Holds a b) →
        (∀ pair ∈ pack.needs, Meets a locals pair) →
          LocalTyping env.enums (context env locals) pair.2 (pack.body.subst a))
    (motive_5 := fun _ => True) (t := expr)
  all_goals try (intros; exact True.intro)
  case lit =>
    intro l locals next pack actual _ _
    simp [emit] at actual
    subst pack
    cases l <;> exact LocalTyping.lit
  case var =>
    intro i locals next pack actual _ requirements
    by_cases loc : i < locals.length
    · by_cases room : next < n
      · simp [emit,loc,room] at actual
        subst pack
        let j : Fin n := ⟨next,room⟩
        obtain ⟨d,at_i,guarantee⟩ := requirements (i,.param j) List.mem_cons_self
        exact LocalTyping.var (lookupLocal env at_i) (BindingTyping.parameter
          (fun casts depth q proof =>
            guarantee casts depth q (coherent j casts depth q proof)))
      · simp [emit,loc,room] at actual
    · cases found : env.locals[i-locals.length]? with
      | none => simp [emit,loc,found] at actual
      | some sig =>
        by_cases room : next + sig.parameters ≤ n
        · simp [emit,loc,found,room] at actual
          subst pack
          exact LocalTyping.var (lookupOuter env locals loc found)
            (BindingTyping.signature (readSignature a coherent sig next room))
        · simp [emit,loc,found,room] at actual
  case lam =>
    intro body ih locals next pack actual held requirements
    cases stage : emit env.locals bank n (locals.length+1) next body with
    | none => simp [emit,stage] at actual
    | some inner =>
      simp [emit,stage] at actual
      subst pack
      exact LocalTyping.lam (ih ((meet (here inner.needs)).subst a :: locals) next inner
        stage held (enterBinder a locals inner.needs requirements))
  case field =>
    intro source label ih locals next pack actual bounded needs
    by_cases room : next < n
    · cases got : emit env.locals bank n locals.length (next+1) source with
      | none => simp [emit,room,got] at actual
      | some prior =>
        simp [emit,room,got] at actual
        subst pack
        have sourceTyped := ih locals (next+1) prior got
          (fun b mem => bounded b (List.mem_cons_of_mem _ mem)) needs
        have fits : Subtype (prior.body.subst a)
            (.record (.cons label (a .producer ⟨next,room⟩) .nil)) :=
          bounded _ List.mem_cons_self
        exact LocalTyping.field (LocalTyping.subsume sourceTyped fits)
    · simp [emit,room] at actual
  case app =>
    intro ef ea leftIH rightIH locals next pack actual held requirements
    by_cases skip : unsupportedArg locals.length ea = true
    · simp [emit,skip] at actual
    · by_cases room : next + 1 < n
      · let input : Fin n := ⟨next,by omega⟩
        let output : Fin n := ⟨next+1,room⟩
        cases status : emit env.locals bank n locals.length (next+2) ef with
        | none => simp [emit,skip,room,status] at actual
        | some left =>
          cases mode : localPath locals.length ea with
          | some i =>
            have actual' : call left input output [] [(i,FieldDemand.pull ea (.param input))] = pack := by
              simpa [emit,skip,room,status,mode,input,output] using actual
            subst pack
            obtain ⟨_,whereIs,demanded⟩ :=
              requirements (i,FieldDemand.pull ea (.param input)) List.mem_cons_self
            have callHead := LocalTyping.subsume
              (leftIH locals (next+2) left status (fnBounds held)
                (fun pair h => requirements pair (List.mem_append_right _ h)))
              (headSubtype a left input output _ _ held)
            apply LocalTyping.app callHead
            apply (FieldDemand.check_root_iff _ _ _ _).mpr
            rw [(localPath_spec mode).1]
            apply LocalTyping.var (lookupLocal env whereIs)
            apply BindingTyping.parameter
            intro casts k q h
            apply demanded casts k q
            simpa only [FieldDemand.pull_subst,Ty.subst] using h
          | none =>
            cases read : emit env.locals bank n locals.length (next+2+slots bank ef) ea with
            | none => simp [emit,skip,room,status,mode,read] at actual
            | some arg =>
              have actual' : call left input output
                  (.accepts arg.body (.param input) :: arg.bounds) arg.needs = pack := by
                simpa [emit,skip,room,status,mode,read,input,output] using actual
              subst pack
              have callHead := LocalTyping.subsume
                (leftIH locals (next+2) left status (fnBounds held)
                  (fun pair h => requirements pair (List.mem_append_right _ h)))
                (headSubtype a left input output _ _ held)
              have positive := rightIH locals (next+2+slots bank ef) arg read
                (fun b mem => otherBounds held b (List.mem_cons_of_mem _ mem))
                (fun pair h => requirements pair (List.mem_append_left _ h))
              have fit : Accepts CastTable.empty (arg.body.subst a) (a .demand input) :=
                otherBounds held _ List.mem_cons_self
              exact LocalTyping.app callHead (LocalTyping.check positive fit)
      · simp [emit,skip,room] at actual
  case record =>
    intro fields ih locals next pack actual checked uses
    cases built : emitRow env.locals bank n locals.length next fields with
    | none => simp [emit,built] at actual
    | some row =>
      simp [emit,built] at actual
      subst pack
      exact LocalTyping.record (ih locals next row built checked uses)
  case nil =>
    intro locals start row built _ _
    simp [emitRow] at built
    subst row
    exact FieldsTyping.nil
  case cons =>
    intro pair tail leftIH rightIH locals start row actual checked uses
    rcases pair with ⟨label,value⟩
    cases first : emit env.locals bank n locals.length start value with
    | none => simp [emitRow,first] at actual
    | some head =>
      cases rest : emitRow env.locals bank n locals.length (start+slots bank value) tail with
      | none => simp [emitRow,first,rest] at actual
      | some rows =>
        simp [emitRow,first,rest] at actual
        subst row
        have headTyped := leftIH locals start head first
          (fun b yes => checked b (List.mem_append_left _ yes))
          (fun p yes => uses p (List.mem_append_left _ yes))
        have tailTyped := rightIH locals (start+slots bank value) rows rest
          (fun b yes => checked b (List.mem_append_right _ yes))
          (fun p yes => uses p (List.mem_append_right _ yes))
        exact FieldsTyping.cons headTyped tailTyped
  case mk => intro label value ih; exact ih
  all_goals intros; simp [emit] at *

theorem emit_sound (env : Env) {bank n : Nat} (a : Assignment n) (coherent : Intro.Compatible a)
    (expr : Expr) (locals : List Demand) (next : Nat) (pack : Packet n)
    (hit : emit env.locals bank n locals.length next expr = some pack)
    (known : ∀ b ∈ pack.bounds, Apply.Holds a b)
    (needs : ∀ pair ∈ pack.needs, Meets a locals pair) :
    LocalTyping env.enums (context env locals) expr (pack.body.subst a) :=
  emit_sound_both env a coherent expr locals next pack hit known needs

/-- At the root no lexical requirements may escape. The emitter alone
gives soundness, including records and projections routed elsewhere by
the public entry. -/
theorem generated_core_sound (env : Env) (expr : Expr) (scheme : Scheme)
    (hit : generateCore env expr = some scheme) (t : MonoTy) (model : scheme.Instance t) :
    Typing env expr t := by
  unfold generateCore at hit
  cases stage : emit env.locals (Intro.signatureCapacity env.locals)
      (slots (Intro.signatureCapacity env.locals) expr) 0 0 expr with
  | none => simp [stage] at hit
  | some pack =>
    by_cases closed : pack.needs.isEmpty = true
    · simp [stage,closed] at hit
      subst scheme
      obtain ⟨a,good,held,rfl⟩ := model
      have none : pack.needs = [] := List.isEmpty_iff.mp closed
      exact emit_sound env a good expr [] 0 pack stage
        (fun b mem => by cases b <;> exact held _ mem)
        (fun pair mem => (by simp [none] at mem))
    · simp [stage,closed] at hit

theorem generated_sound (env : Env) (expr : Expr) (scheme : Scheme)
    (hit : generate env expr = some scheme) (t : MonoTy) (model : scheme.Instance t) :
    Typing env expr t := by
  cases routed : deferredRoot expr with
  | true => simp [generate,routed] at hit
  | false => exact generated_core_sound env expr scheme ((generate_eq_core _ _ routed).symm.trans hit) t model

end Yulang.Goal.Lexical
