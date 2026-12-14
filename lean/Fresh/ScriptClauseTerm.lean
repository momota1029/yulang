import Fresh.ScriptClauseInference

/-! §5.2–5.5. Generate the operation seeds and resumption edges from
    typed expressions. D is Empty outside a clause and Nat inside it.
    A is the result of the unhandled action, even in a guard. -/
namespace Fresh.Effect.ScriptRows.Clauses
variable {n : Nat} {D A Γ B : Type}

inductive Term (D A : Type) : Type → Type → Type 1 where
  | pure {Γ B : Type} (f : Γ → B) : Term D A Γ B
  | send {Γ : Type} (key : Key) (payload : Γ → Nat) : Term D A Γ Nat
  | resume {Γ : Type} (reply : Γ → D) : Term D A Γ A
  | bind {Γ B C : Type} (first : Term D A Γ B) (next : Term D A (Γ × B) C) : Term D A Γ C
  | branch {Γ B : Type} (test : Γ → Bool) (yes no : Term D A Γ B) : Term D A Γ B

structure Uses where
  keys : List Key
  calls : Bool

def Uses.merge (a b : Uses) : Uses :=
  ⟨a.keys ++ b.keys, a.calls || b.calls⟩

def Term.scan {Γ B : Type} : Term D A Γ B → Uses
  | .pure _ => ⟨[], false⟩
  | .send o _ => ⟨[o], false⟩
  | .resume _ => ⟨[], true⟩
  | .bind l r => l.scan.merge r.scan
  | .branch _ l r => l.scan.merge r.scan

def Term.run {Γ B : Type} (k : D → Trace n A) : Term D A Γ B → Γ → Trace n B
  | .pure f, env => .ret (f env)
  | .send o f, env => .ask (raw o) (f env) .ret
  | .resume reply, env => k (reply env)
  | .bind l r, env => (l.run k env).bind fun x => r.run k (env,x)
  | .branch test l r, env => if test env then l.run k env else r.run k env

def Uses.Safe (u : Uses) (r : Row n) (k : D → Trace n A) :=
  (∀ key ∈ u.keys, r (raw key)) ∧
  (u.calls = true → ∀ x, (k x).Fits r (fun _ => True))

theorem Uses.split (l r : Uses) (s : Row n) (k : D → Trace n A) :
    (l.merge r).Safe s k ↔ l.Safe s k ∧ r.Safe s k := by
  simp only [Safe,merge,List.forall_mem_append,Bool.or_eq_true,or_imp]
  exact and_and_and_comm

theorem Term.sound (e : Term D A Γ B) (r : Row n) (k : D → Trace n A)
    (ok : e.scan.Safe r k) (env : Γ) :
    (e.run k env).Fits r (fun _ => True) := by
  induction e with
  | pure => trivial
  | send o => exact ⟨ok.1 o (.head _),fun _ => trivial⟩
  | resume f => exact ok.2 rfl (f env)
  | bind l r il ir =>
    obtain ⟨a,b⟩ := (Uses.split ..).mp ok
    rw [run]
    exact ((il a env).bind (fun x _ => ir b (env,x))).mono
      (fun _ h => h.elim id id) (fun _ => id)
  | branch f l r il ir =>
    obtain ⟨a,b⟩ := (Uses.split ..).mp ok
    rw [run]
    split
    · exact il a env
    · exact ir b env

def Uses.seeds (u : Uses) (i : Nat) := u.keys.map fun k => (i,Atom.operation k)
def Uses.sites (u : Uses) (i : Nat) := if u.calls then [i] else []

def SeedsAt (seeds : List (Nat × Atom)) (r : Nat → Row n) :=
  ∀ i key, (i,Atom.operation key) ∈ seeds → r i (raw key)

theorem SeedsAt.sub {l l' : List (Nat × Atom)} {r : Nat → Row n}
    (h : SeedsAt l r) (incl : ∀ x ∈ l', x ∈ l) : SeedsAt l' r :=
  fun i key m => h i key (incl _ m)

theorem Uses.safe {r : Nat → Row n} {u : Uses} {i : Nat}
    (seeds : SeedsAt (u.seeds i) r) {k : D → Trace n A}
    (sites : ∀ j ∈ u.sites i, ∀ y, (k y).Fits (r j) (fun _ => True)) :
    u.Safe (r i) k := by
  refine ⟨fun o m => seeds i o (List.mem_map.mpr ⟨o,m,rfl⟩),?_⟩
  exact fun yes => sites i (by simp [Uses.sites,yes])

def Term.eval (e : Term Empty A Γ B) (env : Γ) : Trace n B :=
  e.run Empty.elim env

theorem Term.evaluated (e : Term Empty A Γ B) (env : Γ) {r : Nat → Row n} {i}
    (seeds : SeedsAt (e.scan.seeds i) r) :
    (e.eval env).Fits (r i) (fun _ => True) :=
  e.sound _ _ (Uses.safe seeds fun _ _ y => y.elim) _

end Fresh.Effect.ScriptRows.Clauses
