import Fresh.ScriptArmEffects

/-! §§5.2–5.4. All tests and the selected body see the same raw
    continuation. A miss forwards the request and reinstates the
    search for subsequent requests when the outside handler resumes. -/
namespace Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards
open Yulang.Directed Yulang.SignatureRequests

variable {K A R X : Type} {n : Nat} {sig : Signature K}

structure Limit where
  emits : Nat
  shots : Nat
  deriving Repr

def Limit.test (g yes no : Limit) : Limit :=
  ⟨g.emits + max yes.emits no.emits, g.shots + max yes.shots no.shots⟩

/-- An arm and its guard return different types but both see an
    action returning A. -/
inductive Work (n : Nat) (sig : Signature K) (R A X : Type) where
  | done (x : X)
  | emit (o : Occurrence n K) (p : sig.Payload o.key)
      (next : sig.Response o.key → Work n sig R A X)
  | shot (again : Bool) (r : R) (next : A → Work n sig R A X)

def Work.eval (bare again : R → Tree n sig A) : Work n sig R A X → Tree n sig X
  | .done x => .pure x
  | .emit o p k => .request o p fun x => (k x).eval bare again
  | .shot wrap r k => (if wrap then again r else bare r).bind fun v => (k v).eval bare again

def Work.finish (k : X → Body n sig R A) : Work n sig R A X → Body n sig R A
  | .done v => k v
  | .emit o p f => .emit o p fun v => (f v).finish k
  | .shot wrap r f => .shot wrap r fun v => (f v).finish k

theorem Work.compose (bare again : R → Tree n sig A) (w : Work n sig R A X)
    (k : X → Body n sig R A) :
    (w.finish k).eval bare again = (w.eval bare again).bind (fun v => (k v).eval bare again) := by
  induction w with
  | done => rfl
  | emit o p f ih => simp [eval,finish,Body.eval,Tree.bind,ih]
  | shot wrap r f ih => simp [eval,finish,Body.eval,Tree.bind_assoc,ih]

variable (cost : Occurrence n K → Nat) (install : Bool)

def Work.Bounded : Work n sig R A X → Limit → Prop
  | .done _, _ => True
  | .emit o _ k, b => cost o ≤ b.emits ∧
      ∀ x, (k x).Bounded ⟨b.emits - cost o,b.shots⟩
  | .shot wrap _ k, b => 0 < b.shots ∧ (wrap = true → install = true) ∧
      ∀ x, (k x).Bounded ⟨b.emits,b.shots-1⟩

def Enough (multi live : Bool) (s : Nat) := multi = true ∧ live = true ∨ s ≤ live.toNat

theorem Enough.mono {multi live : Bool} {a b : Nat} (ok : Enough multi live b)
    (le : a ≤ b) : Enough multi live a :=
  ok.imp_right (Nat.le_trans le)

theorem Enough.active {multi live : Bool} {s : Nat} (ok : Enough multi live s)
    (pos : 0 < s) : live = true := by
  rcases ok with both | le
  · exact both.2
  cases live with
  | true => rfl
  | false => exact False.elim (Nat.not_le_of_lt pos le)

theorem Work.thenBound (w : Work n sig R A X) (b : Limit) (valid : w.Bounded cost install b)
    (multi : Bool) (next : X → Body n sig R A) (tail : Limit)
    (rest : ∀ x m live, tail.emits ≤ m → Enough multi live tail.shots →
      (next x).Valid cost multi install m live)
    (m : Nat) (live : Bool) (le : b.emits + tail.emits ≤ m)
    (ok : Enough multi live (b.shots + tail.shots)) :
    (w.finish next).Valid cost multi install m live := by
  induction w generalizing b m live with
  | done x =>
    exact rest x m live (by omega) (ok.mono (by omega))
  | emit o p k ih =>
    obtain ⟨paid,more⟩ := valid
    exact ⟨by omega,fun x => ih x _ (more x) _ live (by dsimp; omega) ok⟩
  | shot wrap r k ih =>
    obtain ⟨used,permit,more⟩ := valid
    have active := ok.active (by omega)
    refine ⟨active,permit,fun x => ih x _ (more x) _ multi le ?_⟩
    subst live
    cases multi with
    | true => exact .inl ⟨rfl,rfl⟩
    | false =>
      have lim : b.shots + tail.shots ≤ 1 := ok.resolve_left (fun h => Bool.noConfusion h.1)
      right
      change b.shots - 1 + tail.shots ≤ 0
      omega

structure Part (n : Nat) (sig : Signature K) (R A X : Type) where
  work : Work n sig R A X
  limit : Limit

/-- A table is indexed by key. A payload mismatch skips the test.
    A total unguarded clause cuts off the remaining alternatives. -/
inductive Table (n : Nat) (sig : Signature K) (R A : Type) where
  | miss
  | total (body : Part n sig R A A)
  | test (matchesPayload : Bool) (guard : Part n sig R A Bool)
      (body : Part n sig R A A) (rest : Table n sig R A)

def Table.limit : Table n sig R A → Limit
  | .miss => ⟨0,1⟩
  | .total b => b.limit
  | .test _ g b rest => g.limit.test b.limit rest.limit

def Table.Valid : Table n sig R A → Prop
  | .miss => install = true
  | .total b => b.work.Bounded cost install b.limit
  | .test _ g b rest => g.work.Bounded cost install g.limit ∧
      b.work.Bounded cost install b.limit ∧ rest.Valid

def Table.lower (miss : Body n sig R A) : Table n sig R A → Body n sig R A
  | .miss => miss
  | .total b => b.work.finish .done
  | .test hit g b rest =>
    if hit then g.work.finish (fun pass => if pass then b.work.finish .done else rest.lower miss)
    else rest.lower miss

def Table.dispatch (bare again : R → Tree n sig A) (miss : Tree n sig A) :
    Table n sig R A → Tree n sig A
  | .miss => miss
  | .total b => b.work.eval bare again
  | .test hit g b rest =>
    if hit then (g.work.eval bare again).bind fun pass =>
      if pass then b.work.eval bare again else rest.dispatch bare again miss
    else rest.dispatch bare again miss

theorem Table.correct (bare again : R → Tree n sig A) (miss : Body n sig R A)
    (t : Table n sig R A) :
    (t.lower miss).eval bare again = t.dispatch bare again (miss.eval bare again) := by
  induction t with
  | miss => rfl
  | total => simp [lower,dispatch,Work.compose,Body.eval]
  | test hit g b rest ih =>
    cases hit
    · exact ih
    simp only [lower,dispatch,ite_true,Work.compose]
    congr 1
    funext pass
    cases pass
    · exact ih
    simp [Work.compose,Body.eval]

theorem Part.bound (b : Part n sig R A A) (valid : b.work.Bounded cost install b.limit)
    (multi : Bool) (m : Nat) (live : Bool) (le : b.limit.emits ≤ m)
    (ok : Enough multi live b.limit.shots) :
    (b.work.finish .done).Valid cost multi install m live :=
  b.work.thenBound cost install b.limit valid multi .done ⟨0,0⟩
    (fun _ _ _ _ _ => trivial) m live le ok

theorem Table.bound (multi : Bool) (miss : Body n sig R A)
    (fallback : install = true → ∀ m live, Enough multi live 1 →
      miss.Valid cost multi install m live)
    (t : Table n sig R A) (valid : t.Valid cost install)
    (m : Nat) (live : Bool) (le : t.limit.emits ≤ m)
    (ok : Enough multi live t.limit.shots) :
    (t.lower miss).Valid cost multi install m live := by
  induction t generalizing m live with
  | miss => exact fallback valid _ _ ok
  | total b => exact b.bound cost install valid multi m live le ok
  | test hit g b rest ih =>
    obtain ⟨test,body,tail⟩ := valid
    simp only [limit,Limit.test] at ok le
    cases hit
    · exact ih tail m live (by omega) (ok.mono (by omega))
    apply Work.thenBound cost install g.work _ test multi _
      ⟨max b.limit.emits rest.limit.emits, max b.limit.shots rest.limit.shots⟩ _ _ _ le ok
    intro pass m' live' le' ok'
    dsimp only at le' ok'
    cases pass
    · exact ih tail m' live' (by omega) (ok'.mono (by omega))
    · exact b.bound cost install body multi m' live' (by omega) (ok'.mono (by omega))

def forward (op : K) (p : sig.Payload op) : Body n sig (sig.Response op) A :=
  .emit (raw op) p fun x => .shot true x .done

theorem forwarded (op : K) (p : sig.Payload op)
    (bare again : sig.Response op → Tree n sig A) :
    (forward op p).eval bare again = .request (raw op) p again := by
  simp [forward,Body.eval]

variable [DecidableEq K]

structure Search (n : Nat) (sig : Signature K) (A : Type) extends Policy K where
  reinstall : Bool
  cases : (op : K) → sig.Payload op → Table n sig (sig.Response op) A

def Search.handler (s : Search n sig A) : Effects.Handler n sig A where
  toPolicy := s.toPolicy
  reinstall := s.reinstall
  body op p := (s.cases op p).lower (forward op p)

def Search.Valid (s : Search n sig A) (b : Nat) := ∀ op ∈ s.keys, ∀ p,
  (s.cases op p).Valid cost s.reinstall ∧ cost (raw op) = 0 ∧
  (s.cases op p).limit.emits ≤ b ∧ (1 < (s.cases op p).limit.shots → op ∈ s.multi)

theorem Search.arms (s : Search n sig A) (b : Nat) (ok : s.Valid cost b) :
    Local cost s.handler b := by
  intro op mem p
  obtain ⟨good,free,paid,shots⟩ := ok op mem p
  refine Table.bound cost s.reinstall _ _ ?_ _ good _ _ paid ?_
  · intro yes _ live available
    exact ⟨by rw [free]; omega,fun x => ⟨available.active (by decide),fun _ => yes,fun _ => trivial⟩⟩
  · by_cases high : 1 < (s.cases op p).limit.shots
    · exact .inl ⟨decide_eq_true (shots high),rfl⟩
    exact .inr (Nat.le_of_not_gt high)

theorem Search.shallow (s : Search n sig A) (t : Tree n sig A) :
    run s.handler t = t.shallowHandle s.keys .pure (fun o _ p k =>
      let again := fun x => run s.handler (k x)
      (s.cases o.key p).dispatch k again (.request (raw o.key) p again)) := by
  rw [Effects.shallow]
  congr 1
  funext o _ p k
  exact (Table.correct k _ (forward o.key p) (s.cases o.key p)).trans
    (by rw [forwarded])

theorem Search.checked (s : Search n sig A) (b : Nat) (ok : s.Valid cost b)
    (pin pout : Graph) (xin xout : List (Nat × Nat)) (i j : Nat)
    (inOK : check pin xin = true) (outOK : check pout xout = true)
    (ss : List Stage)
    (covers : min 2 (charge false ss + bill s.reinstall (solved pin xin i) b)
      ≤ solved pout xout j)
    {t : Tree n sig A} (action : Ordered s.toPolicy cost ss t)
    (visits : Fits (entry s.handler) t (solved pin xin i)) :
    Fits cost (run s.handler t) (solved pout xout j) :=
  (Effects.checked cost s.handler pin pout xin xout i j inOK outOK ss b covers
    (s.arms cost b ok) action visits).1

end Fresh.ScriptSuffix.Multiplicity.Replay.Shots.Effects.Guards
