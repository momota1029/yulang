import Fresh.ScriptFieldMatch
import Fresh.ScriptClauseProgram

/-! §3b.3, §5.2–5.5. Compile each record arm to a clause row. A refutable
    field test acts as a guard, even without an explicit guard expression.
    Bindings flow from the match into both expressions, without recomputing
    any defaults when the guard succeeds. -/
namespace Fresh.Effect.Packet.FieldMatch
open ScriptRows ScriptRows.Clauses ScriptRows.OpenRecord
variable {F V Γ A B : Type} {n : Nat}

structure Store (F V : Type) where
  required : Key → F → Bool
  read : Key → Nat → F → Option V
  present : ∀ o x f, required o f = true → (read o x f).isSome = true

structure Arm (F V Γ A B : Type) where
  key : Key
  fields : List (Field F V Γ)
  guard : Option (Term Nat A Γ Bool)
  body : Term Nat A Γ B
  port : Nat

namespace Arm
variable (a : Arm F V Γ A B)

def uses : Uses :=
  (Uses.mk (a.fields.flatMap Field.effects) false).merge
    (a.body.scan.merge ((a.guard.map Term.scan).getD ⟨[],false⟩))

def total (req : Key → F → Bool) :=
  a.fields.all (Field.total (req a.key)) && a.guard.isNone

def clause (req : Key → F → Bool) : Clause :=
  ⟨a.key,.total,if a.total req then none else some a.port,a.port,a.uses.sites a.port⟩

def select (s : Store F V) (env : Γ) (x : Nat) (k : Kont n A) (next : Trace n B) :=
  (run (s.read a.key x) a.fields env).bind fun result => result.elim next fun bound =>
    match a.guard with
    | none => a.body.run k bound
    | some g => (g.run k bound).bind fun yes => if yes then a.body.run k bound else next

theorem selected (s : Store F V) (env : Γ) (x : Nat) (k : Kont n A) (next : Trace n B)
    (row : Row n) (safe : a.uses.Safe row k)
    (miss : a.total s.required = false → next.Fits row (fun _ => True)) :
    (a.select s env x k next).Fits row (fun _ => True) := by
  obtain ⟨defaults,rest⟩ := (Uses.split ..).mp safe
  obtain ⟨body,guard⟩ := (Uses.split ..).mp rest
  unfold select
  apply dispatch _ _ (s.present a.key x) _ _ _ _ _ _ defaults.1
  · intro bound
    have ok := a.body.sound row k body bound
    cases eq : a.guard with
    | none => exact ok
    | some g =>
      rw [eq] at guard
      have test := g.sound row k guard bound
      have other := miss (by simp [total,eq])
      have branches : ∀ b : Bool, True →
          (if b then a.body.run k bound else next).Fits row (fun _ => True) :=
        fun b _ => by cases b; exact other; exact ok
      exact (test.bind branches).mono (fun _ h => h.elim id id) (fun _ => id)
  · intro no
    exact miss (by simp [total,no])

end Arm

structure Handler (F V Γ A B : Type) where
  store : Store F V
  action : Term Empty Empty Γ A
  value : Term Empty Empty (Γ × A) B
  arms : List (Arm F V Γ A B)
  start : Nat
  normal : Nat
  result : Nat

namespace Handler
variable (p : Handler F V Γ A B)

def clauses (as : List (Arm F V Γ A B)) :=
  as.map fun a => a.clause p.store.required

def table : Table := ⟨p.start,p.normal,p.clauses p.arms,p.result⟩

def seeds :=
  p.action.scan.seeds p.start ++ p.value.scan.seeds p.normal ++
    p.arms.flatMap fun a => a.uses.seeds a.port

def choose (env : Γ) (o : Mark n) (x : Nat) (k : Kont n A) (miss : Trace n B) :
    List (Arm F V Γ A B) → Trace n B
  | [] => miss
  | a::as =>
    let next := choose env o x k miss as
    if o = raw a.key then a.select p.store env x k next else next

def handle (env : Γ) : Trace n A → Trace n B
  | .ret v => p.value.eval (env,v)
  | .ask o x k => p.choose env o x k (.ask o x fun y => handle env (k y)) p.arms

def run (env : Γ) : Trace n B := p.handle env (p.action.eval env)

theorem invisible (env : Γ) (o : Mark n) (x : Nat) (k : Kont n A)
    (hidden : ∀ a ∈ p.arms, o ≠ raw a.key) :
    p.handle env (.ask o x k) = .ask o x (fun y => p.handle env (k y)) := by
  suffices ∀ as : List (Arm F V Γ A B), (∀ a ∈ as, o ≠ raw a.key) →
      ∀ miss, p.choose env o x k miss as = miss by
    rw [handle,this _ hidden]
  intro as
  induction as with
  | nil => intro _ _; rfl
  | cons a as ih =>
    intro no miss
    simp [choose,no a (.head _),ih (fun b m => no b (.tail _ m))]

theorem choose_bound (env : Γ) {r : Nat → Row n} (rows : p.table.Holds r)
    (seeds : SeedsAt p.seeds r) (o : Mark n) (x : Nat) (k : Kont n A) (miss : Trace n B)
    (ok : ∀ y, (k y).Fits (r p.start) (fun _ => True))
    (as : List (Arm F V Γ A B)) (sub : ∀ a ∈ as, a ∈ p.arms)
    (fallback : Pass (p.clauses as) o → miss.Fits (r p.result) (fun _ => True)) :
    (p.choose env o x k miss as).Fits (r p.result) (fun _ => True) := by
  induction as with
  | nil => exact fallback (by simp [Pass,clauses])
  | cons a as ih =>
    have mem := sub a (.head _)
    have tail (skip : a.total p.store.required = true → o ≠ raw a.key) :
        (p.choose env o x k miss as).Fits (r p.result) (fun _ => True) := by
      apply ih (fun b m => sub b (.tail _ m))
      intro pass
      apply fallback
      rw [clauses,List.map_cons,Pass,List.forall_mem_cons]
      refine ⟨fun _ h => skip ?_,pass⟩
      cases eq : a.total p.store.required <;> simp [Arm.clause,eq] at h ⊢
    rw [choose]
    split
    · rename_i hit
      have atArm := rows.2.2 (a.clause p.store.required)
        (List.mem_map.mpr ⟨a,mem,rfl⟩)
      have localSeeds : SeedsAt (a.uses.seeds a.port) r := seeds.sub fun _ m =>
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,mem,m⟩)
      have localSafe : a.uses.Safe (r a.port) k := Uses.safe localSeeds fun j m y =>
        (ok y).mono (atArm.2.2 j m) (fun _ => id)
      apply a.selected
      · exact ⟨fun key m => atArm.1 _ (localSafe.1 key m),
          fun calls y => (localSafe.2 calls y).mono atArm.1 (fun _ => id)⟩
      · exact fun no => tail (by simp [no])
    · rename_i no
      exact tail fun _ => no

theorem sound (env : Γ) {r : Nat → Row n} (rows : p.table.Holds r) (seeds : SeedsAt p.seeds r) :
    (p.run env).Fits (r p.result) (fun _ => True) := by
  have action : (p.action.eval env).Fits (r p.start) (fun _ => True) :=
    p.action.evaluated env (seeds.sub fun _ m =>
      List.mem_append_left _ (List.mem_append_left _ m))
  unfold run
  generalize p.action.eval env = input at action ⊢
  induction input with
  | ret v =>
    have ok : (p.value.eval (env,v)).Fits (r p.normal) (fun _ => True) :=
      p.value.evaluated _ (seeds.sub fun _ m =>
        List.mem_append_left _ (List.mem_append_right _ m))
    exact ok.mono rows.2.1 (fun _ => id)
  | ask o x k ih =>
    rw [handle]
    apply p.choose_bound env rows seeds _ _ _ _ action.2 _ (fun _ => id)
    exact fun pass => ⟨rows.1 o action.1 pass,fun y => ih y (action.2 y)⟩

variable {α κ : Type} [DecidableEq α] [DecidableEq κ] (ts : List Table) (base : Context α)
    (e : Form κ) (need : Products.Layout κ) (src : OpenRecord.Input κ)
    (allow : Atom → Permission) (ρ : Atom → Row n)

def attach : Context α :=
  { base with observe := p.result, rows := { base.rows with seeds := p.seeds ++ base.rows.seeds } }

def infer := Clauses.infer (p.table :: ts) (p.attach base) e need src allow

theorem inferred {x y : Interval.UnionFlow.Ty α} {upper : Row n} {report : Report α}
    (localOp : ∀ o, (allow (.operation o)).allows o = true)
    (declared : ∀ o, ρ (.operation o) (raw o))
    (built : p.infer ts base e need src allow = some report)
    (offer : report.Offers x y ρ upper) (env : Γ) :
    (p.run env).Fits (fun z => upper (release z)) (fun _ => True) := by
  let g := graph (p.table :: ts) (p.attach base) e need src
  have seeds : SeedsAt p.seeds (g.trace allow ρ) := by
    intro i key m
    have seed : (i,Atom.operation key) ∈ g.seeds := List.mem_append_left _ m
    have ok := (g.admissible allow ρ).1 i (.operation key) seed _ (declared key)
    rwa [(admit_raw ..).mpr ⟨rfl,localOp key⟩] at ok
  obtain ⟨holds,upperBound⟩ := projected _ _ _ _ _ _ ρ built offer p.table (.head _) rfl
  exact (p.sound env holds seeds).mono upperBound (fun _ => id)

def operations := (p.infer ts base e need src allow).map fun r => Program.residualKeys r.rows

theorem bound {keys : List Key}
    (localOp : ∀ o, (allow (.operation o)).allows o = true)
    (built : p.operations ts base e need src allow = some keys) (env : Γ) :
    (p.run (n := n+1) env).Fits (fun z => ∃ k ∈ keys, release z = raw k) (fun _ => True) := by
  obtain ⟨report,found,rfl⟩ := Option.map_eq_some_iff.mp built
  obtain ⟨_,_,upper⟩ := Program.localOffer (n := n) _ _ _ _ _ _ found
  exact p.inferred ts base e need src allow Program.localRows localOp (fun _ => rfl) found upper env

theorem closed
    (localOp : ∀ o, (allow (.operation o)).allows o = true)
    (built : p.operations ts base e need src allow = some []) (env : Γ) :
    ∃ v, p.run (n := n+1) env = .ret v := by
  have safe := p.bound (n := n) ts base e need src allow localOp built env
  cases h : p.run (n := n+1) env with
  | ret v => exact ⟨v,rfl⟩
  | ask o x k =>
    rw [h] at safe
    obtain ⟨_,m,_⟩ := safe.1
    contradiction

end Handler

/-- Each sender may choose a different field order, width and filler. -/
structure Storage (F V : Type) where
  width : Key → Nat → Nat
  layout : ∀ o x, Layout F (width o x)
  valid : ∀ o x, Valid (layout o x)
  pad : Key → Nat → F → V

def Store.packed (s : Store F V) (l : Storage F V) : Store F V where
  required := s.required
  read o x := decode (l.layout o x) (pack (l.layout o x) (freeze (l.pad o x) (s.read o x)))
  present o x := by rw [restored (l.valid o x)]; exact s.present o x

theorem Store.roundtrip (s : Store F V) (l : Storage F V) : s.packed l = s := by
  have same : (fun o x =>
      decode (l.layout o x) (pack (l.layout o x) (freeze (l.pad o x) (s.read o x)))) = s.read :=
    funext fun o => funext fun x => restored (l.valid o x) _ _
  unfold packed
  congr

theorem Handler.compiled (p : Handler F V Γ A B) (l : Storage F V) (env : Γ) :
    ({p with store := p.store.packed l}).run (n := n) env = p.run env := by
  rw [Store.roundtrip]

end Fresh.Effect.Packet.FieldMatch
