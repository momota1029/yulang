import Goal.Apply
import Goal.FunctionOrder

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

/-- Slots are allocated by exact source subtree widths. Repeated references
to an ambient signature receive distinct blocks. A local negative occurrence
uses an existing demand and need not allocate a new variable. -/
def slots (bank : Nat) : Expr → Nat
  | .var _ => max 1 bank
  | .lam body => slots bank body
  | .app fn arg => 2 + slots bank fn + slots bank arg
  | _ => 0

def renamedSignature {n : Nat} (sig : Signature) (start : Nat)
    (fits : start + sig.parameters ≤ n) : Ty (Fin n) .producer :=
  (sig.body.toTy .producer).subst (fun _ i =>
    .param ⟨start+i.val, by have k := i.isLt; omega⟩)

def call {n : Nat} (fn : Packet n) (input output : Fin n)
    (argumentBounds : List (Bound (Fin n))) (argumentNeeds : List (Need n)) : Packet n :=
  ⟨.param output, .subtype fn.body (.arrow (.param input) (.param output)) ::
    fn.bounds ++ argumentBounds, argumentNeeds ++ fn.needs⟩

/-- Syntax-directed finite constraint generation. This function does not
decide finite satisfiability. In particular a returned packet is not itself
an inference success. Both occurrences in `λx. x x` refer to the same binder
and every positive read has its own type metavariable. -/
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
  | .app ef ea =>
    if fits : next+1 < n then
      let input : Fin n := ⟨next,by omega⟩
      let output : Fin n := ⟨next+1,fits⟩
      match emit locals bank n depth (next+2) ef with
      | none => none
      | some fn =>
        match localIndex depth ea with
        | some i => some (call fn input output [] [(i,.param input)])
        | none =>
          (emit locals bank n depth (next+2+slots bank ef) ea).map
            (fun arg => call fn input output (.accepts arg.body (.param input) :: arg.bounds) arg.needs)
    else none
  | _ => none

def generate (env : Env) (expr : Expr) : Option Scheme :=
  let bank := Intro.signatureCapacity env.locals
  let n := slots bank expr
  match emit env.locals bank n 0 0 expr with
  | some pack =>
    if pack.needs.isEmpty then some ⟨n,pack.bounds,pack.body⟩ else none
  | none => none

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

private theorem enterBinder {n : Nat} (a : Assignment n) (locals : List Demand)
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

private def context (env : Env) (inputs : List Demand) : List Binding :=
  inputs.map Binding.parameter ++ env.locals.map Binding.signature

private theorem lookupLocal (env : Env) {locals : List Demand} {i : Nat} {d : Demand}
    (h : locals[i]? = some d) : (context env locals)[i]? = some (.parameter d) := by
  have lt : i < locals.length := (List.getElem?_eq_some_iff.mp h).1
  rw [context, List.getElem?_append_left (by simpa using lt), List.getElem?_map, h]
  rfl

private theorem lookupOuter (env : Env) (locals : List Demand) {i : Nat} {sig : Signature}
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


private theorem headSubtype {n : Nat} (a : Assignment n) (fn : Packet n) (input output : Fin n)
    (more : List (Bound (Fin n))) (need : List (Need n))
    (held : ∀ b ∈ (call fn input output more need).bounds, Apply.Holds a b) :
    Subtype (fn.body.subst a) (.arrow (a .demand input) (a .producer output)) := by
  have learned := held (.subtype fn.body (.arrow (.param input) (.param output))) List.mem_cons_self
  exact learned

private theorem fnBounds {n : Nat} {a : Assignment n} {fn : Packet n} {input output : Fin n}
    {more : List (Bound (Fin n))} {need : List (Need n)}
    (held : ∀ b ∈ (call fn input output more need).bounds, Apply.Holds a b) :
    ∀ b ∈ fn.bounds, Apply.Holds a b :=
  fun b mem => held b (List.mem_cons_of_mem _ (List.mem_append_left _ mem))

private theorem otherBounds {n : Nat} {a : Assignment n} {fn : Packet n} {input output : Fin n}
    {more : List (Bound (Fin n))} {need : List (Need n)}
    (held : ∀ b ∈ (call fn input output more need).bounds, Apply.Holds a b) :
    ∀ b ∈ more, Apply.Holds a b :=
  fun b mem => held b (List.mem_cons_of_mem _ (List.mem_append_right _ mem))

/-- From every assignment satisfying its finite constraints and lexical
input demands, obtain a derivation in the unchanged independent judgement.
This is generation soundness, not a decision procedure for satisfiability. -/
theorem emit_sound (env : Env) {bank n : Nat} (a : Assignment n) (coherent : Intro.Compatible a)
    (expr : Expr) (locals : List Demand) (next : Nat) (pack : Packet n)
    (hit : emit env.locals bank n locals.length next expr = some pack)
    (known : ∀ b ∈ pack.bounds, Apply.Holds a b)
    (needs : ∀ pair ∈ pack.needs, Meets a locals pair) :
    LocalTyping env.enums (context env locals) expr (pack.body.subst a) := by
  revert locals next pack
  apply Expr.rec (motive_1 := fun e =>
    ∀ locals next (pack : Packet n), emit env.locals bank n locals.length next e = some pack →
      (∀ b ∈ pack.bounds, Apply.Holds a b) →
      (∀ pair ∈ pack.needs, Meets a locals pair) →
      LocalTyping env.enums (context env locals) e (pack.body.subst a))
    (motive_2 := fun _ => True) (motive_3 := fun _ => True)
    (motive_4 := fun _ => True) (motive_5 := fun _ => True) (t := expr)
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
  case app =>
    intro ef ea leftIH rightIH locals next pack actual held requirements
    by_cases room : next + 1 < n
    · let input : Fin n := ⟨next,by omega⟩
      let output : Fin n := ⟨next+1,room⟩
      cases status : emit env.locals bank n locals.length (next+2) ef with
      | none => simp [emit,room,status] at actual
      | some left =>
        cases mode : localIndex locals.length ea with
        | some i =>
          have actual' : call left input output [] [(i,.param input)] = pack := by
            simpa [emit,room,status,mode,input,output] using actual
          subst pack
          obtain ⟨_,whereIs,demanded⟩ :=
            requirements (i,.param input) List.mem_cons_self
          have callHead := LocalTyping.subsume
            (leftIH locals (next+2) left status (fnBounds held)
              (fun pair h => requirements pair (List.mem_append_right _ h)))
            (headSubtype a left input output _ _ held)
          obtain ⟨rfl,_⟩ := localIndex_spec mode
          exact LocalTyping.app callHead
            (LocalTyping.var (lookupLocal env whereIs) (BindingTyping.parameter demanded))
        | none =>
          cases read : emit env.locals bank n locals.length (next+2+slots bank ef) ea with
          | none => simp [emit,room,status,mode,read] at actual
          | some arg =>
            have actual' : call left input output
                (.accepts arg.body (.param input) :: arg.bounds) arg.needs = pack := by
              simpa [emit,room,status,mode,read,input,output] using actual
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
    · simp [emit,room] at actual
  all_goals intros; simp [emit] at *

/-- At the root no lexical requirements may escape. All models of the
generated scheme are sound, including models using arrow subsumption. -/
theorem generated_sound (env : Env) (expr : Expr) (scheme : Scheme)
    (hit : generate env expr = some scheme) (t : MonoTy) (model : scheme.Instance t) :
    Typing env expr t := by
  unfold generate at hit
  dsimp only at hit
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

end Yulang.Goal.Lexical
