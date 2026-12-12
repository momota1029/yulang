import Fresh.EffectOpenSyntax
import Fresh.EffectStackRun

/-! A resolved handler whose arms return unary functions. Local 0 is
    the argument, local 1 is the captured value or payload. Slot 0 in
    an operation arm is the unwrapped continuation. The input domain
    stays open until the caller supplies its constraint. -/
namespace Fresh.Effect.Branch.Escape
open Open
variable {n : Nat}

structure Rule (n : Nat) where
  target : Mark n
  literal : Option Bool
  body : Term n

structure Source (n : Nat) where
  action : Term n
  permit : Permission
  rules : List (Rule n)
  normal : Term n

structure Signature (n : Nat) where
  now : Events n
  later : Summary n

structure Scheme (n : Nat) where
  now : Events n
  body : Open.Plan n

def Rule.domain (r : Rule n) : Domain :=
  match r.literal with
  | none => booleans
  | some b => [.bit b]

def Rule.accepts (r : Rule n) (o : Mark n) (x : Nat) :=
  decide (r.target = o) && (r.literal.isNone || r.literal == some (x != 0))

def residual (rs : List (Rule n)) (row : Events n) : Events n :=
  row.filter fun o => !(rs.any fun r => decide (r.target = o) && r.literal.isNone)

def normalCtx (s : Summary n) (d : Domain) : Ctx n := ⟨[d,s.vals],[]⟩

def Rule.ctx (r : Rule n) (s : Summary n) (d : Domain) : Ctx n :=
  ⟨[d,r.domain],[s]⟩

inductive Arms (s : Summary n) (d : Domain) : List (Rule n) → Summary n → Prop where
  | nil : Arms s d [] .empty
  | cons {r : Rule n} {rs h t} :
    r.body.Typing (r.ctx s d) h → Arms s d rs t → Arms s d (r::rs) (h.merge t)

def Source.Typing (x : Source n) (d : Domain) (out : Signature n) :=
  (∀ r ∈ x.rules, x.permit.allows r.target.key = true) ∧
  ∃ s a b, x.action.Typing {} s ∧ x.normal.Typing (normalCtx s d) a ∧
    Arms s d x.rules b ∧ out = ⟨residual x.rules s.row, a.merge b⟩

def known (s : Summary n) : Result n :=
  ⟨.fixed s.vals,.fixed (s.row.map fun o => ⟨o,[]⟩)⟩

def inputs (d : Domain) : Open.Assignment n := ⟨fun _ => d,fun _ => []⟩

def normalFrame (s : Summary n) : Frame n := ⟨[.var 0,.fixed s.vals],[]⟩

def Rule.frame (r : Rule n) (s : Summary n) : Frame n :=
  ⟨[.var 0,.fixed r.domain],[known s]⟩

def clauses (s : Summary n) : List (Rule n) → Open.Plan n
  | [] => .empty
  | r::rs => (Open.plan r.body (r.frame s)).pair (clauses s rs) Result.merge

def Source.infer (x : Source n) : Option (Scheme n) := do
  guard (x.rules.all fun r => x.permit.allows r.target.key)
  let s ← x.action.infer {}
  let body := (Open.plan x.normal (normalFrame s)).pair (clauses s x.rules) Result.merge
  return ⟨residual x.rules s.row,body⟩

def Scheme.atDomain (p : Scheme n) (d) :=
  (p.body.close (inputs d)).map fun b => Signature.mk p.now b

theorem frame_read (s : Summary n) (d) (r : Rule n) :
    (r.frame s).read (inputs d) = r.ctx s d := by
  simp [Rule.frame,Rule.ctx,Frame.read,known,Result.read,Ty.read,Eff.erase,Eff.read,inputs,
    List.map_map,Function.comp_def]

theorem clauses_exact (s : Summary n) (d rs b) :
    (clauses s rs).close (inputs d) = some b ↔ Arms s d rs b := by
  induction rs generalizing b with
  | nil =>
    constructor
    · intro eq; cases eq; exact .nil
    · intro h; cases h; rfl
  | cons r rs ih =>
    rw [clauses,Open.Plan.merge,Open.specialize,frame_read]
    simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff,Term.exact,ih]
    constructor
    · rintro ⟨_,ht,_,rest,rfl⟩; exact .cons ht rest
    · intro h; cases h; exact ⟨_,by assumption,_,by assumption,rfl⟩

theorem infer_exact (x : Source n) (d out) :
    (∃ p, x.infer = some p ∧ p.atDomain d = some out) ↔ x.Typing d out := by
  simp only [Source.infer,Source.Typing,guard,List.all_eq_true]
  split
  next yes =>
    rw [and_iff_right yes]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,← Term.exact]
    cases eq : x.action.infer {} with
    | none => simp
    | some s =>
      have e : (normalFrame s).read (inputs d) = normalCtx s d := rfl
      simp
      rw [Scheme.atDomain,Open.Plan.merge,Open.specialize,e]
      simp only [Option.map_eq_some_iff,Option.bind_eq_some_iff,clauses_exact]
      constructor
      · rintro ⟨_,⟨_,a,_,b,rfl⟩,rfl⟩; exact ⟨_,a,_,b,rfl⟩
      · rintro ⟨_,a,_,b,rfl⟩; exact ⟨_,⟨_,a,_,b,rfl⟩,rfl⟩
  next no =>
    apply iff_of_false _ (fun h => no h.1)
    rintro ⟨_,bad,_⟩
    cases bad

end Fresh.Effect.Branch.Escape
