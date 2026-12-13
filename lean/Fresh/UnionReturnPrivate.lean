import Fresh.UnionReturnCells

/-! Emit just the Bool specialization of each initializer. Private
    references in the input must have the literal dummy argument.
    This is a check on the resolved IR, not a restriction on payloads. -/
namespace Fresh.Interval.UnionFlow.Returns.Cells
open Specialize (key requests)
open Capture (addr)

def dummy : Expr → Bool
  | .lit _ (.bit false) => true
  | _ => false

def scalarCalls (js : List Nat) : Expr → Bool
  | .lit .. | .read .. | .action .. => true
  | .call _ i a => if i ∈ js then dummy a else scalarCalls js a
  | .bind _ a b | .binary _ _ a b => scalarCalls js a && scalarCalls js b
  | .branch _ c a b => scalarCalls js c && scalarCalls js a && scalarCalls js b
  | .index _ _ a | .display _ a | .ascribe _ _ a | .abort _ a | .cover _ _ a => scalarCalls js a

def calls (js : List Nat) : Term → Bool
  | .read .. | .make _ _ _ none => true
  | .make _ _ _ (some e) | .scalar e | .abort _ e => scalarCalls js e
  | .jump _ i a => if i ∈ js then dummy a else scalarCalls js a
  | .bind a b => calls js a && calls js b
  | .branch _ c a b => scalarCalls js c && calls js a && calls js b
  | .cases _ _ fs a _ => fs.toList.all (fun i => decide (i ∉ js)) && calls js a
  | .absurd _ a => calls js a

def Legal (m : Module) (js : List Nat) := ∀ i ∈ m.names, calls js (m.defs i).body = true

def Kept (js : List Nat) (i : Nat) (a : Base) := i ∉ js ∨ a = .bool
def Same (js : List Nat) (f g : Exec) := ∀ i (v : Value), Kept js i v.kind → f i v = g i v

variable {js : List Nat} {f g : Exec}

theorem literal {a} (h : dummy a = true) (r s) : eval r s a = .ok (.bit false) := by
  unfold dummy at h
  split at h
  · rfl
  contradiction

theorem Same.publicCall (eq : Same js f g) {i} (pub : i ∉ js) : f i = g i :=
  funext fun v => eq i v (.inl pub)

theorem Same.scalar (eq : Same js f g) (s) {a} (ok : scalarCalls js a = true) :
    eval (scalarsOf f) s a = eval (scalarsOf g) s a := by
  induction a generalizing s with
  | lit | action | read => rfl
  | call x i a ih =>
    rw [scalarCalls] at ok
    split at ok
    · simp only [eval,literal ok,Outcome.bind,scalarsOf,eq i (.bit false) (.inr rfl)]
    next pub =>
      have h : scalarsOf f i = scalarsOf g i := by funext v; simp only [scalarsOf,eq.publicCall pub]
      rw [eval,eval,ih s ok,h]
  | bind _ a b ia ib | binary _ _ a b ia ib =>
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ok
    simp only [eval,ia _ l,ib _ r]
  | branch _ _ _ _ ic ia ib =>
    simp only [scalarCalls,Bool.and_eq_true] at ok
    simp only [eval,ic _ ok.1.1,ia _ ok.1.2,ib _ ok.2]
  | index _ _ _ ih | display _ _ ih | ascribe _ _ _ ih | abort _ _ ih | cover _ _ _ ih =>
    simp only [eval,ih s ok]

theorem Same.term (eq : Same js f g) (s) {a} (ok : calls js a = true) :
    evaluate f s a = evaluate g s a := by
  induction a generalizing s with
  | read => rfl
  | scalar e | abort _ e => simp only [evaluate,expr,eq.scalar _ (a := e) ok]
  | make x o t e =>
    cases e with
    | none => rfl
    | some e => simp only [evaluate,expr,eq.scalar _ (a := e) ok]
  | absurd _ _ ih => exact ih s ok
  | jump _ i e =>
    rw [calls] at ok
    split at ok
    · simp only [evaluate,expr,literal ok,next,eq i (.bit false) (.inr rfl)]
    next pub => simp only [evaluate,expr,eq.scalar _ ok,eq.publicCall pub]
  | bind _ _ ia ib =>
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ok
    simp only [evaluate,ia _ l,ib _ r]
  | branch _ c _ _ ia ib =>
    simp only [calls,Bool.and_eq_true] at ok
    simp only [evaluate,expr,eq.scalar _ ok.1.1,ia _ ok.1.2,ib _ ok.2]
  | cases _ o fs _ _ ih =>
    simp only [calls,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    have same : Heads.Same f g fs.toList := fun i mem => eq.publicCall (ok.1 i mem)
    simp only [evaluate,ih _ ok.2,Heads.dispatch_eq (o := o) same]


def select (js : List Nat) (p : Nat × Base) := decide (p.1 ∉ js ∨ p.2 = .bool)

def emitImage (m : Module) (js : List Nat) (b : Bank) :=
  assemble m.catalog b m.defs ((requests m.names.eraseDups).filter (select js))

theorem lookup (m js b i a) :
    (load (emitImage m js b)).read (key i a) =
      if i ∉ js ∨ a = .bool then (load (build m b)).read (key i a) else none := by
  simp only [emitImage,Returns.fetch,List.mem_filter,select,decide_eq_true_eq,request_mem,
    List.mem_eraseDups,lookup_entry]
  by_cases h : i ∉ js ∨ a = .bool <;> simp [h]

theorem pruned {m} (legal : Legal m js) (b h n) :
    Same js (vm (load (emitImage m js b)) h n) (vm (load (build m b)) h n) := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro i v k
    have same : Same js (intercept h (vm (load (emitImage m js b)) h n))
        (intercept h (vm (load (build m b)) h n)) := by
      intro j w take
      simp only [intercept,ih j w take]
    unfold Kept at k
    simp only [vm,step,lookup,ite_eq_left k,lookup_entry]
    split
    · rfl
    next e hit =>
      split at hit
      next mem =>
        simp only [body_eq hit,lowered]
        exact same.term _ (legal i mem)
      contradiction

theorem startup_eq {m i} {v : Value} (legal : Legal m js) (b n) (k : Kept js i v.kind)
    (h pending) :
    startup (loaded (load (emitImage m js b)) n) i v h pending =
      startup (loaded (load (build m b)) n) i v h pending := by
  induction pending generalizing h with
  | nil => exact pruned legal b h n i v k
  | cons j rest ih =>
    rw [startup,startup]
    unfold loaded
    rw [pruned legal b h n j (.bit false) (.inr rfl)]
    exact congrArg (Result.bind _) (funext fun x => ih _)

theorem reduced {p : Heads.Source} {s b} (least : Heads.Least p.Rules s)
    (ok : analyze (p.lower s) = some b) (jobs) :
    p.Sized (emitImage (p.lower s) jobs b) := by
  have uniq := (Scc.Program.distinct (p.allowance s) p.names).1
  have subset := List.filter_sublist (p := select jobs) (l := requests p.names.eraseDups)
  have sum {xs ys : List Nat} (sub : xs.Sublist ys) : xs.sum ≤ ys.sum := by
    induction sub with
    | slnil => exact Nat.le_refl _
    | cons _ _ ih => exact Nat.le_trans ih (by simp)
    | cons_cons _ _ ih => simp only [List.sum_cons]; exact Nat.add_le_add_left ih _
  obtain ⟨width,count⟩ := Specialize.request_weights (p.allowance s) p.names.eraseDups
  refine ⟨assembled_keys _ _ _ ((Specialize.request_unique uniq).sublist subset),
    Nat.le_trans (List.length_filterMap_le ..) (Nat.le_trans subset.length_le (Nat.le_of_eq count)),s,least,?_⟩
  exact Nat.le_trans (assembled_words _ (p.entry_size least.1 ok) _)
    (Nat.le_trans (sum (subset.map (fun x => p.allowance s x.1))) (Nat.le_of_eq width))

end Fresh.Interval.UnionFlow.Returns.Cells
