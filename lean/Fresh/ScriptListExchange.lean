import Fresh.ScriptStateRows

/-! §5.2–5.5. A list-valued operation has distinct payload and reply
    types. Each shot gets the original payload. Bare shots forward the
    suffix, installed shots recursively handle it. -/
namespace Fresh.Effect.ScriptRows.Exchange
open CollectorCheck
variable {n : Nat} {A B C : Type}

/-- Operations in this fragment exchange lists of A for lists of B.
    The final list has its own element type C. -/
inductive Tree (n : Nat) (A B C : Type) where
  | ret (xs : List C)
  | ask (o : Mark n) (xs : List A) (k : List B → Tree n A B C)

namespace Tree

def Fits (row : Row n) (P : C → Prop) : Tree n A B C → Prop
  | .ret xs => ∀ x ∈ xs, P x
  | .ask o _ k => row o ∧ ∀ ys, (k ys).Fits row P

def append (t u : Tree n A B C) : Tree n A B C :=
  match t with
  | .ret xs => prepend xs u
  | .ask o xs k => .ask o xs fun ys => (k ys).append u
where
  prepend (xs : List C) : Tree n A B C → Tree n A B C
    | .ret ys => .ret (xs ++ ys)
    | .ask o zs k => .ask o zs fun ys => prepend xs (k ys)

theorem append_iff (t u : Tree n A B C) (row : Row n) (P : C → Prop) :
    (t.append u).Fits row P ↔ t.Fits row P ∧ u.Fits row P := by
  induction t with
  | ret xs =>
    rw [append]
    induction u with
    | ret => exact List.forall_mem_append
    | ask o zs k ih =>
      simp only [append.prepend,Fits] at *
      exact ⟨fun h => ⟨((ih []).mp (h.2 [])).1,h.1,fun ys => ((ih ys).mp (h.2 ys)).2⟩,
        fun h => ⟨h.2.1,fun ys => (ih ys).mpr ⟨h.1,h.2.2 ys⟩⟩⟩
  | ask o xs k ih =>
    rw [append,Fits,Fits]
    exact ⟨fun h => ⟨⟨h.1,fun ys => ((ih ys).mp (h.2 ys)).1⟩,((ih []).mp (h.2 [])).2⟩,
      fun h => ⟨h.1.1,fun ys => (ih ys).mpr ⟨h.1.2 ys,h.2⟩⟩⟩

end Tree

inductive Step (A B : Type) where
  | resume (install : Bool) (reply : List A → List B)
  | send (op : Pair) (payload : List A → List A)

def eval (xs : List A) (k again : List B → Tree n A B C) :
    List (Step A B) → Tree n A B C
  | [] => .ret []
  | .send op f :: tail => .ask (raw (key op)) (f xs) fun _ => eval xs k again tail
  | .resume b f :: tail =>
      (if b then again (f xs) else k (f xs)).append (eval xs k again tail)

def bare : Step A B → Bool
  | .resume false _ => true
  | _ => false

def sends : Step A B → Option Key
  | .send op _ => some (key op)
  | _ => none

variable (target : Pair) (body : List (Step A B)) (r : StateRows.Report)

/-- Match in the scope of the handler. A miss preserves the signed
    caller mark and keeps the handler on the forwarded continuation. -/
def run (mask : Permission) : Tree n A B C → Tree n A B C
  | .ret xs => .ret xs
  | .ask o xs k =>
    if admit mask o = raw (key target) then
      eval xs k (fun ys => run mask (k ys)) body
    else .ask o xs fun ys => run mask (k ys)

def check := r.check && r.mask.allows (key target) &&
  CollectorCheck.Report.agrees (r.excluded.map key)
    (if body.any bare then [] else [key target]) &&
  CollectorCheck.Report.agrees (r.emitted.map key) (body.filterMap sends)

def Reachable (input : Row n) := body.filterMap sends ≠ [] → input (raw (key target))

def Covers (input output : Row n) (P Q : C → Prop) :=
  ∀ t, Tree.Fits input P t → Tree.Fits output Q (run target body r.mask t)

private theorem inspect (xs : List A) (k again : List B → Tree n A B C)
    (row : Row n) (P : C → Prop) (h : (eval xs k again body).Fits row P) :
    (body.any bare → ∃ ys, (k ys).Fits row P) ∧
    ∀ op ∈ body.filterMap sends, row (raw op) := by
  induction body with
  | nil => simp
  | cons s rest ih =>
    cases s with
    | send op f =>
      obtain ⟨b,e⟩ := ih (h.2 [])
      simp only [List.any_cons,bare,Bool.false_or,List.filterMap_cons,sends,List.forall_mem_cons]
      exact ⟨b,h.1,e⟩
    | resume wrapped f =>
      rw [eval,Tree.append_iff] at h
      obtain ⟨b,e⟩ := ih h.2
      cases wrapped
      · exact ⟨fun _ => ⟨f xs,h.1⟩,e⟩
      · simpa only [List.any_cons,bare,Bool.false_or,List.filterMap_cons,sends] using
          And.intro b e

private theorem eval_ok (xs : List A) (k again : List B → Tree n A B C)
    (row : Row n) (P : C → Prop)
    (localOp : ∀ op ∈ body.filterMap sends, row (raw op))
    (shallow : body.any bare → ∀ ys, (k ys).Fits row P)
    (deep : ∀ ys, (again ys).Fits row P) : (eval xs k again body).Fits row P := by
  induction body with
  | nil => exact fun _ m => nomatch m
  | cons s rest ih =>
    cases s with
    | send op f =>
      simp only [List.filterMap_cons,sends,List.forall_mem_cons] at localOp
      exact ⟨localOp.1,fun _ => ih localOp.2 (by simpa [bare] using shallow)⟩
    | resume wrapped f =>
      rw [eval,Tree.append_iff]
      refine ⟨?_,ih localOp (fun b => shallow (by simp [b]))⟩
      cases wrapped
      · exact shallow (by simp [bare]) _
      · exact deep _

/-- Forwarded paths always contribute. Local sends can occur only
    if the target itself is visible at this boundary. -/
def possible (input : Row n) : Row n := fun o =>
  (input o ∧ ∀ k ∈ r.excluded.map key, o ≠ raw k) ∨
  (input (raw (key target)) ∧ ∃ k ∈ r.emitted.map key, o = raw k)

private theorem sufficient (ok : check target body r = true) (input output : Row n)
    (P Q : C → Prop) (sub : ∀ x, P x → Q x)
    (upper : ∀ o, possible target r input o → output o) :
    Covers target body r input output P Q := by
  simp only [check,Bool.and_eq_true,CollectorCheck.Report.agrees_iff] at ok
  intro t ht
  induction t with
  | ret xs => exact fun x m => sub x (ht x m)
  | ask o xs k ih =>
    rw [run]
    split
    · rename_i hit
      apply eval_ok
      · have visible : input (raw (key target)) := ((admit_raw ..).mp hit).1 ▸ ht.1
        exact fun op m => upper _ (.inr ⟨visible,op,(ok.2 op).mpr m,rfl⟩)
      · intro b ys
        suffices ∀ u : Tree n A B C, u.Fits input P → u.Fits output Q from this _ (ht.2 ys)
        intro u hu
        induction u with
        | ret vs => exact fun x m => sub x (hu x m)
        | ask e _ _ tail =>
          exact ⟨upper _ (.inl ⟨hu.1,fun a m => by
            have := (ok.1.2 a).mp m
            simp [b] at this⟩),fun v => tail v (hu.2 v)⟩
      · exact fun ys => ih ys (ht.2 ys)
    · rename_i miss
      refine ⟨upper _ (.inl ⟨ht.1,?_⟩),fun ys => ih ys (ht.2 ys)⟩
      intro a m e
      have := (ok.1.2 a).mp m
      split at this
      · contradiction
      · have same := List.mem_singleton.mp this
        subst a
        exact miss ((admit_raw ..).mpr ⟨e,ok.1.1.2⟩)

/-- A repeated target witnesses the bare path. Singleton returns
    witness the value bound without ever entering the handler. -/
theorem exact (ok : check target body r = true) (input output : Row n)
    (P Q : C → Prop) :
    Covers target body r input output P Q ↔
      (∀ x, P x → Q x) ∧ ∀ o, possible target r input o → output o := by
  refine ⟨?_,fun h => sufficient target body r ok input output P Q h.1 h.2⟩
  intro all
  simp only [check,Bool.and_eq_true,CollectorCheck.Report.agrees_iff] at ok
  have caught (t : Tree n A B C) (ht : t.Fits input P) (m : input (raw (key target))) :
      (eval [] (fun _ => t) (fun _ => run target body r.mask t) body).Fits output Q := by
    have h := all (.ask (raw (key target)) [] fun _ => t) ⟨m,fun _ => ht⟩
    rwa [run,ite_eq_left ((admit_raw ..).mpr ⟨rfl,ok.1.1.2⟩)] at h
  refine ⟨fun x h => all (.ret [x]) (by simpa [Tree.Fits]) x (.head _),?_⟩
  rintro o (⟨m,keep⟩ | ⟨visible,op,emitted,rfl⟩)
  · by_cases hit : admit r.mask o = raw (key target)
    · have eq := ((admit_raw ..).mp hit).1
      have b : body.any bare = true := by
        by_cases no : body.any bare = true
        · exact no
        apply False.elim
        exact keep _ ((ok.1.2 _).mpr (by simp [no])) eq
      let t : Tree n A B C := .ask o [] fun _ => .ret []
      have h := caught t ⟨m,fun _ _ mem => nomatch mem⟩ (eq ▸ m)
      obtain ⟨_,v⟩ := (inspect body _ _ _ _ _ h).1 b
      exact v.1
    · have h := all (.ask o [] fun _ => .ret []) ⟨m,fun _ _ mem => nomatch mem⟩
      rw [run,ite_eq_right hit] at h
      exact h.1
  · have m := (ok.2 op).mp emitted
    have h := caught (.ret []) (fun _ mem => nomatch mem) visible
    exact (inspect body _ _ _ _ _ h).2 op m

theorem sound (ok : check target body r = true) (input output : Row n)
    (P Q : C → Prop) (sub : ∀ x, P x → Q x)
    (upper : ∀ o, r.forced r.result input o → output o) :
    Covers target body r input output P Q := by
  apply sufficient target body r ok input output P Q sub
  simp only [check,Bool.and_eq_true] at ok
  rw [r.exact ok.1.1.1] at upper
  exact fun o h => upper o (h.imp_right And.right)

theorem principal (ok : check target body r = true) (input output : Row n)
    (P Q : C → Prop) (reach : Reachable target body input) :
    Covers target body r input output P Q ↔
      (∀ x, P x → Q x) ∧ ∀ o, r.forced r.result input o → output o := by
  refine ⟨?_,fun h => sound target body r ok input output P Q h.1 h.2⟩
  rw [exact target body r ok]
  simp only [check,Bool.and_eq_true,CollectorCheck.Report.agrees_iff] at ok
  rw [r.exact ok.1.1.1]
  rintro ⟨sub,h⟩
  refine ⟨sub,?_⟩
  rintro o (kept | ⟨op,m,rfl⟩)
  · exact h _ (.inl kept)
  · exact h _ (.inr ⟨reach (List.ne_nil_of_mem ((ok.2 op).mp m)),op,m,rfl⟩)

/-- An absent or protected target leaves the entire computation intact.
    An arm-local send in the open scheme may then be an overestimate. -/
theorem untouched (input : Row n) (P : C → Prop)
    (absent : ¬input (raw (key target))) (t : Tree n A B C) (ht : t.Fits input P) :
    run target body r.mask t = t := by
  induction t with
  | ret => rfl
  | ask o xs k ih =>
    have miss : admit r.mask o ≠ raw (key target) := by
      intro hit
      exact absent (((admit_raw ..).mp hit).1 ▸ ht.1)
    rw [run,ite_eq_right miss]
    exact congrArg (Tree.ask o xs) (funext fun ys => ih ys (ht.2 ys))

def rawRow (keys : List Key) : Row n := fun o => ∃ k ∈ keys, o = raw k

def specialize (input : List Key) :=
  input.filter (fun k => !decide (k ∈ r.excluded.map key)) ++ r.emitted.map key

/-- A concrete call reports a finite set of unprotected keys. Check it
    against all solutions of the open graph, independently of key order. -/
theorem activation (ok : r.check = true) (input output : List Key)
    (same : CollectorCheck.Report.agrees (specialize r input) output = true) :
    r.forced r.result (rawRow (n := n) input) = rawRow output := by
  rw [r.exact ok]
  funext o
  apply propext
  simp only [StateRows.Report.projected,rawRow,← (CollectorCheck.Report.agrees_iff ..).mp same,
    specialize,List.mem_append,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · rintro (⟨⟨k,m,rfl⟩,keep⟩ | ⟨k,m,rfl⟩)
    · exact ⟨k,.inl ⟨m,fun h => keep k h rfl⟩,rfl⟩
    · exact ⟨k,.inr m,rfl⟩
  · rintro ⟨k,(⟨m,no⟩ | m),rfl⟩
    · exact .inl ⟨⟨k,m,rfl⟩, fun j h eq => no ((show k = j from congrArg Mark.key eq).symm ▸ h)⟩
    · exact .inr ⟨k,m,rfl⟩

/-- For a call that can reach the arm, the exported set of keys is
    precisely the least bound on every possible execution of the call. -/
theorem call (ok : check target body r = true) (input results : List Key)
    (hit : key target ∈ input)
    (same : CollectorCheck.Report.agrees (specialize r input) results = true)
    (output : Row n) (P Q : C → Prop) :
    Covers target body r (rawRow input) output P Q ↔
      (∀ x, P x → Q x) ∧ ∀ o, rawRow results o → output o := by
  have graph : r.check = true := by
    simp only [check,Bool.and_eq_true] at ok
    exact ok.1.1.1
  rw [principal target body r ok _ _ _ _ (fun _ => ⟨_,hit,rfl⟩), activation r graph input results same]

end Fresh.Effect.ScriptRows.Exchange
