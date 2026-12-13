import Fresh.UnionBatch
import Fresh.UnionNumber

/-! Resolved first-order expressions. Numbers name centers, not types.
    Within a recursive component calls share input and output centers.
    Outside it, each use instantiates the projected interval. -/
namespace Fresh.Interval.UnionFlow

inductive Op where
  | add | sub | mul | div | eq | less | greater | append
  | rational (op : Number.Arithmetic)
  | real (op : Number.Arithmetic)
  deriving DecidableEq, Repr

def Op.input : Op → Base
  | .rational _ => .rat
  | .real _ => .float
  | .append => .str
  | _ => .int

def Op.output : Op → Base
  | .eq | .less | .greater | .rational .eq | .rational .less | .rational .greater
  | .real .eq | .real .less | .real .greater => .bool
  | .rational _ | .div => .rat
  | .real _ => .float
  | .append => .str
  | _ => .int

/-- A call needed for typing an entire case, even when this constructor
    cannot be chosen at this site. A nullary arm gets a private dummy bit. -/
structure ArmUse where
  target : Nat
  param : Nat
  nullary : Bool
  deriving Repr

/-- A list whose elements have already been evaluated into consecutive
    scalar locals. An alias shares both the range and its element values. -/
structure ListSpan where
  start : Nat
  count : Nat
  deriving Repr, DecidableEq

def ListSpan.slots (r : ListSpan) := List.range' r.start r.count

/-- The element type must cover every slot, including those not chosen
    by a particular index. The condition does not depend on the alphabet. -/
def ListSpan.Fits {α : Type} (r : ListSpan) (ns : List Nat) (s : Env α) (t : Ty α) :=
  ∀ j ∈ r.slots, j ∈ ns ∧ Sub (s j) t

inductive Expr where
  | lit (x : Nat) (v : Value)
  | action (x : Nat) (block : Action)
  | read (x : Nat)
  | bind (x : Nat) (rhs body : Expr)
  | call (x target : Nat) (arg : Expr)
  | binary (x : Nat) (op : Op) (a b : Expr)
  | branch (x : Nat) (test yes no : Expr)
  | index (x : Nat) (span : ListSpan) (arg : Expr)
  | ascribe (x : Nat) (types : List Base) (arg : Expr)
  | display (x : Nat) (arg : Expr)
  | abort (x : Nat) (message : Expr)
  | cover (x : Nat) (arms : List ArmUse) (body : Expr)
  deriving Repr

def Expr.slot : Expr → Nat
  | .lit x _ | .action x _ | .read x | .call x .. | .binary x .. | .branch x ..
  | .index x .. | .ascribe x .. | .display x _ | .abort x _ | .cover x .. => x
  | .bind _ _ b => b.slot

inductive Target where
  | localFn (arg result : Nat)
  | imported (scheme : Scheme Base)
  | missing

abbrev Table := Nat → Target
abbrev Accept := Nat → Ty Base → Ty Base → Prop

def accepts (t : Table) (s : Env Base) (f : Nat) (a b : Ty Base) : Prop :=
  match t f with
  | .localFn i j => Sub a (s i) ∧ Sub (s j) b
  | .imported q => q.Offers a b
  | .missing => False

def atom (b : Base) : Ty Base := fun a => a = b

def listed {α : Type} (ks : List α) : Ty α := fun k => k ∈ ks

def ArmUse.Check (u : ArmUse) (use : Accept) (s : Env Base) (x : Nat) :=
  (u.nullary = true → s u.param .bool) ∧ use u.target (s u.param) (s x)

def Typed (use : Accept) (s : Env Base) : List Nat → Expr → Prop
  | _, .lit x v => s x v.kind
  | _, .action x block => block.Admits (s x)
  | ns, .read i => i ∈ ns
  | ns, .bind i a b => Typed use s ns a ∧ Sub (s a.slot) (s i) ∧ Typed use s (i::ns) b
  | ns, .call x f a => Typed use s ns a ∧ use f (s a.slot) (s x)
  | ns, .binary x op a b => Typed use s ns a ∧ Typed use s ns b ∧
    Sub (s a.slot) (fun k => k.below op.input) ∧ Sub (s b.slot) (fun k => k.below op.input) ∧ s x op.output
  | ns, .branch x c a b => Typed use s ns c ∧ Sub (s c.slot) (atom .bool) ∧
    Typed use s ns a ∧ Typed use s ns b ∧ Sub (join (s a.slot) (s b.slot)) (s x)
  | ns, .index x r a => Typed use s ns a ∧ Sub (s a.slot) (atom .int) ∧ r.Fits ns s (s x)
  | ns, .ascribe x ks a => Typed use s ns a ∧
    Sub (s a.slot) (admitted ks) ∧ Sub (listed ks) (s x)
  | ns, .display x a => Typed use s ns a ∧ s x .str
  | ns, .abort x a => Typed use s ns a ∧ Sub (s a.slot) (atom .str) ∧ s x = never
  | ns, .cover x us a => Typed use s ns a ∧ Sub (s a.slot) (s x) ∧ ∀ u ∈ us, u.Check use s x

def atoms := Base.names
theorem all (a : Base) : a ∈ atoms := by cases a <;> decide

abbrev Graph := System Base

def seed (i : Nat) (a : Base) (g : Graph) : Graph := {g with seeds := (i,a)::g.seeds}
def edge (i j : Nat) (g : Graph) : Graph := {g with edges := (i,j)::g.edges}
def limit (i : Nat) (f : Base → Bool) (g : Graph) : Graph :=
  {g with bans := ((atoms.filter fun a => !f a).map fun a => (i,a)) ++ g.bans}
def need (i : Nat) (a : Base) := limit i (fun k => decide (k = a))
def numeric (i : Nat) (a : Base) := limit i (Base.principal a)
def bottom (i : Nat) := limit i (fun _ => false)
def invalid (g : Graph) := seed 0 .bool (bottom 0 g)

def request (t : Target) (x y : Nat) (g : Graph) : Graph :=
  match t with
  | .localFn i j => edge x i (edge j y g)
  | .imported q =>
    let m := limit x q.upper (if q.copy then edge x y g else g)
    {m with seeds := ((atoms.filter q.lower).map fun a => (y,a)) ++ m.seeds}
  | .missing => invalid g

def addAction (i : Nat) (block : Action) (g : Graph) : Graph :=
  match block.infer with
  | none => invalid g
  | some u => {g with seeds := ((atoms.filter u).map fun a => (i,a)) ++ g.seeds}

/-- A value annotation checks the inferred argument, then publishes
    its declared type even when the argument never returns (§4.2). -/
def annotate (i x : Nat) (ks : List Base) (g : Graph) : Graph :=
  limit i (fun a => ks.any (Base.below a)) {g with seeds := (ks.map (x, ·)) ++ g.seeds}

def armRequests (t : Table) (x : Nat) : List ArmUse → Graph → Graph
  | [], g => g
  | u :: us, g =>
    let tail := armRequests t x us g
    request (t u.target) u.param x (if u.nullary then seed u.param .bool tail else tail)

def slotEdges (ns : List Nat) (x : Nat) : List Nat → Graph → Graph
  | [], g => g
  | j::js, g => if j ∈ ns then edge j x (slotEdges ns x js g) else invalid g

def generate (t : Table) : List Nat → Expr → Graph → Graph
  | _, .lit i v, g => seed i v.kind g
  | _, .action i x, g => addAction i x g
  | ns, .read i, g => if i ∈ ns then g else invalid g
  | ns, .bind i a b, g =>
    generate t ns a (edge a.slot i (generate t (i::ns) b g))
  | ns, .call x f a, g => generate t ns a (request (t f) a.slot x g)
  | ns, .binary x op a b, g =>
    generate t ns a (generate t ns b (numeric a.slot op.input (numeric b.slot op.input
      (seed x op.output g))))
  | ns, .branch x c a b, g =>
    generate t ns c (need c.slot .bool (generate t ns a (generate t ns b
      (edge a.slot x (edge b.slot x g)))))
  | ns, .index x r a, g => generate t ns a (need a.slot .int (slotEdges ns x r.slots g))
  | ns, .ascribe x ks a, g => generate t ns a (annotate a.slot x ks g)
  | ns, .display x a, g => generate t ns a (seed x .str g)
  | ns, .abort x a, g => generate t ns a (need a.slot .str (bottom x g))
  | ns, .cover x us a, g => generate t ns a (edge a.slot x (armRequests t x us g))

variable (g : Graph) (s : Env Base)

theorem models (g : Graph) : Models g s ↔
    (∀ x ∈ g.seeds, s x.1 x.2) ∧ (∀ e ∈ g.edges, Sub (s e.1) (s e.2)) ∧
    (∀ x ∈ g.bans, ¬s x.1 x.2) :=
  ⟨fun h => ⟨h.seed,h.step,h.cap⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

theorem seed_eq (i a) : Models (seed i a g) s ↔ s i a ∧ Models g s := by
  simp only [seed,models,List.forall_mem_cons,and_assoc]

theorem edge_eq (i j) : Models (edge i j g) s ↔ Sub (s i) (s j) ∧ Models g s := by
  simp only [edge,models,List.forall_mem_cons,and_assoc,and_left_comm]

theorem limit_eq (i f) :
    Models (limit i f g) s ↔ (∀ a, s i a → f a = true) ∧ Models g s := by
  have eq : (∀ a, f a = false → ¬s i a) ↔ ∀ a, s i a → f a = true := by
    exact ⟨fun h a m => by cases e : f a; exact False.elim (h a e m); rfl,
      fun h a n m => by have := h a m; rw [n] at this; contradiction⟩
  simp only [limit,models,List.forall_mem_append,List.forall_mem_map,List.mem_filter,
    all,true_and,Bool.not_eq_true',eq,and_left_comm]

theorem need_eq (i a) : Models (need i a g) s ↔ Sub (s i) (atom a) ∧ Models g s := by
  simp only [need,limit_eq,decide_eq_true_eq,Sub,atom]

theorem numeric_eq (i a) : Models (numeric i a g) s ↔
    Sub (s i) (fun k => k.below a) ∧ Models g s := limit_eq ..

theorem bottom_eq (i) : Models (bottom i g) s ↔ s i = never ∧ Models g s := by
  rw [bottom,limit_eq]
  apply and_congr_left'
  exact ⟨fun h => funext fun a => propext ⟨fun m => by have := h a m; contradiction,
    False.elim⟩,fun e => by simp [e,never]⟩

theorem impossible : ¬Models (invalid g) s := by
  simp only [invalid,seed_eq,bottom_eq]
  rintro ⟨m,h,_⟩
  rw [h] at m
  contradiction

theorem addAction_eq (i x) :
    Models (addAction i x g) s ↔ x.Admits (s i) ∧ Models g s := by
  rw [Action.exact,addAction]
  cases x.infer with
  | none => exact iff_of_false (impossible g s) (by rintro ⟨⟨_,h,_⟩,_⟩; contradiction)
  | some u =>
    simp only [models,List.forall_mem_append,List.forall_mem_map,List.mem_filter,
      all,true_and,Option.some.injEq,exists_eq_left',and_assoc]

theorem request_eq (t f i j) :
    Models (request (t f) i j g) s ↔ accepts t s f (s i) (s j) ∧ Models g s := by
  unfold accepts request
  cases t f with
  | missing => simp [impossible]
  | localFn => simp only [edge_eq,and_assoc]
  | imported q =>
    have prepend (r : Graph) : Models {r with seeds :=
        ((atoms.filter q.lower).map fun a => (j,a)) ++ r.seeds} s ↔
        (∀ a, q.lower a = true → s j a) ∧ Models r s := by
      simp only [models,List.forall_mem_append,List.forall_mem_map,List.mem_filter,
        all,true_and,and_assoc]
    simp only [prepend,limit_eq,Scheme.Offers]
    cases q.copy <;> simp [edge_eq,and_assoc,and_left_comm,and_comm]

theorem join_eq (a b r : Ty Base) : Sub (join a b) r ↔ Sub a r ∧ Sub b r :=
  ⟨fun h => ⟨fun k x => h k (.inl x),fun k x => h k (.inr x)⟩,
    fun ⟨l,r⟩ k m => m.elim (l k) (r k)⟩

theorem annotate_eq (i x ks) :
    Models (annotate i x ks g) s ↔
    Sub (s i) (admitted ks) ∧ Sub (listed ks) (s x) ∧ Models g s := by
  rw [annotate,limit_eq]
  simp only [models,List.forall_mem_append,List.forall_mem_map,
    admitted,listed,Sub,and_assoc]

theorem armRequests_eq (t x us) :
    Models (armRequests t x us g) s ↔ (∀ u ∈ us, u.Check (accepts t s) s x) ∧ Models g s := by
  induction us with
  | nil => simp [armRequests]
  | cons u us ih =>
    cases h : u.nullary <;>
      simp [armRequests,request_eq,h,seed_eq,ih,ArmUse.Check,and_assoc,and_left_comm,and_comm]

theorem slotEdges_eq (ns x js) :
    Models (slotEdges ns x js g) s ↔
      (∀ j ∈ js, j ∈ ns ∧ Sub (s j) (s x)) ∧ Models g s := by
  induction js with
  | nil => simp [slotEdges]
  | cons j js ih =>
    by_cases h : j ∈ ns <;> simp [slotEdges,h,impossible,edge_eq,ih,and_assoc]

theorem generate_exact (t ns e) :
    Models (generate t ns e g) s ↔ Typed (accepts t s) s ns e ∧ Models g s := by
  induction e generalizing ns g with
  | read i => by_cases h : i ∈ ns <;> simp [h,generate,Typed,impossible]
  | _ => simp only [generate,Typed, *,ListSpan.Fits,slotEdges_eq,annotate_eq,seed_eq,addAction_eq,edge_eq,need_eq,numeric_eq,request_eq,armRequests_eq,bottom_eq,join_eq,and_assoc]

end Fresh.Interval.UnionFlow
