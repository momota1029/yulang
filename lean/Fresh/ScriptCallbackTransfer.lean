import Fresh.ScriptCallbackState

/-! §5.4. A function can come back to its original parameter with fewer
    permissions. The selected tag, not the parameter, identifies the
    original captured value and the permissions still available. -/
namespace Fresh.Effect.ScriptRows.CallbackState.Routing
open ScriptPermission

structure Entry where
  tag : Nat
  origin : Nat
  mask : Permission

structure Edge where
  src : Nat
  dst : Nat
  grant : Permission
  choices : List (Nat × Nat)

structure Table where
  ports : List (Nat × List Nat)
  entries : List Entry
  edges : List Edge

def same : Permission → Permission → Bool
  | .glob, .glob | .hidden, .hidden => true
  | .only a, .only b => a == b
  | _, _ => false

theorem same_eq {a b : Permission} (h : same a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [same]

namespace Table
variable (r : Table)

def tags (i : Nat) := (r.ports.lookup i).getD []
def entry (t : Nat) := r.entries.find? fun v => v.tag == t

def checkTag (e : Edge) (t : Nat) : Bool := Id.run do
  let some a := r.entry t | return false
  let some u := e.choices.lookup t | return false
  let some b := r.entry u | return false
  return decide (u ∈ r.tags e.dst) && a.origin == b.origin && same b.mask (meet a.mask e.grant)

def check := r.edges.all fun e => (r.tags e.src).all (r.checkTag e)

theorem step (ok : r.check = true) (e : Edge) (used : e ∈ r.edges)
    (t : Nat) (a : Entry) (member : t ∈ r.tags e.src) (old : r.entry t = some a) :
    ∃ u b, e.choices.lookup t = some u ∧ u ∈ r.tags e.dst ∧ r.entry u = some b ∧
      b.origin = a.origin ∧ b.mask = meet a.mask e.grant := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok e used) t member
  cases pick : e.choices.lookup t with
  | none => simp [checkTag,old,pick] at h
  | some u =>
    cases next : r.entry u with
    | none => simp [checkTag,old,pick,next] at h
    | some b =>
      simp [checkTag,old,pick,next] at h
      exact ⟨u,b,rfl,h.1.1,next,h.1.2.symm,same_eq h.2⟩

def run : Nat → List Edge → Option Nat
  | t, [] => some t
  | t, e::es => (e.choices.lookup t).bind fun u => run u es

inductive Path : Nat → List Edge → Nat → Prop
  | nil (i) : Path i [] i
  | cons {e es j} : e ∈ r.edges → Path e.dst es j → Path e.src (e::es) j

theorem dispatch (ok : r.check = true) {i j : Nat} {es : List Edge}
    (path : r.Path i es j) (t : Nat) (a : Entry)
    (member : t ∈ r.tags i) (old : r.entry t = some a) :
    ∃ u b, run t es = some u ∧ u ∈ r.tags j ∧ r.entry u = some b ∧ b.origin = a.origin ∧
      ∀ k, b.mask.allows k = true ↔ a.mask.allows k = true ∧ ∀ e ∈ es, e.grant.allows k = true := by
  induction path generalizing t a with
  | nil => exact ⟨t,a,rfl,member,old,rfl,by simp⟩
  | @cons e rest j used _ ih =>
    obtain ⟨u,b,p,q,s,id,mask⟩ := r.step ok e used t a member old
    obtain ⟨v,c,p',q',s',id',vis⟩ := ih u b q s
    refine ⟨v,c,by simp [run,p,p'],q',s',id'.trans id,fun k => ?_⟩
    rw [vis,mask,meet_allows]
    simp [and_assoc]

/-- Apply the same subtraction to the selected variant as to an
    uncompressed sequence of signed crossings. -/
theorem residual {n : Nat} (ok : r.check = true) {i j : Nat} {es : List Edge}
    (path : r.Path i es j) (t : Nat) (a : Entry) (member : t ∈ r.tags i)
    (old : r.entry t = some a) (d : Source) (x : Mark n) :
    ∃ u b, run t es = some u ∧ r.entry u = some b ∧ b.origin = a.origin ∧
      (d.survives b.mask x ↔ ∀ k ∈ d.keys, x = raw k →
        ¬(a.mask.allows k = true ∧ ∀ e ∈ es, e.grant.allows k = true)) := by
  obtain ⟨u,b,p,_,q,id,vis⟩ := r.dispatch ok path t a member old
  refine ⟨u,b,p,q,id,?_⟩
  simp only [Source.survives,Source.cut,List.mem_filter,vis]
  exact ⟨fun h k hk eq allow => h k ⟨hk,allow⟩ eq,
    fun h k hk eq => h k hk.1 eq hk.2⟩

open Components

def graph : Components.Graph := r.edges.map fun e => (e.src,e.dst)

theorem extend {i j es} (p : r.Path i es j) (e : Edge) (mem : e ∈ r.edges)
    (src : j = e.src) : r.Path i (es ++ [e]) e.dst := by
  induction p with
  | nil => subst_vars; exact .cons mem (.nil _)
  | cons h _ ih => exact .cons h (ih src)

theorem trace {i j} (p : Components.Path r.graph i j) : ∃ es, r.Path i es j := by
  induction p with
  | refl => exact ⟨[],.nil _⟩
  | next _ edge ih =>
    obtain ⟨e,mem,eq⟩ := List.mem_map.mp edge
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    obtain ⟨es,steps⟩ := ih
    exact ⟨es ++ [e],b ▸ r.extend steps e mem a.symm⟩

theorem before_edge {i j es} (p : r.Path i es j) (e : Edge) (used : e ∈ es) :
    e ∈ r.edges ∧ Components.Path r.graph i e.src := by
  induction p with
  | nil => simp at used
  | @cons h tail _ mem _ ih =>
    rcases List.mem_cons.mp used with eq | rest
    · subst e; exact ⟨mem,.refl⟩
    obtain ⟨occ,path⟩ := ih rest
    have edge : Components.Path r.graph h.src h.dst :=
      .next .refl (List.mem_map.mpr ⟨h,mem,rfl⟩)
    exact ⟨occ,edge.trans path⟩

/-- In this projection every formal can be invoked in an arm. A raw
    operation escapes iff some reachable crossing denies the handler. -/
def escapes (i : Nat) (a : Entry) (k : Key) : Bool :=
  !a.mask.allows k || r.edges.any fun e =>
    decide (e.src ∈ reachable r.graph i) && !e.grant.allows k

def Emits {n : Nat} (i t : Nat) (x : Mark n) (k : Key) :=
  ∃ j es u b, r.Path i es j ∧ run t es = some u ∧ r.entry u = some b ∧
    admit b.mask x ≠ raw k

theorem exact {n : Nat} (ok : r.check = true) (i t : Nat) (a : Entry)
    (member : t ∈ r.tags i) (old : r.entry t = some a) (x : Mark n) (k : Key) :
    r.Emits i t x k ↔ x ≠ raw k ∨ r.escapes i a k = true := by
  have kept (ne : admit a.mask x ≠ raw k) : r.Emits i t x k :=
    ⟨i,[],t,a,.nil _,rfl,old,ne⟩
  constructor
  · rintro ⟨j,es,u,b,path,p,q,miss⟩
    by_cases eq : x = raw k
    · right
      obtain ⟨v,c,found,_,saved,_,vis⟩ := r.dispatch ok path t a member old
      rw [p] at found
      cases found
      rw [q] at saved
      cases saved
      cases test : r.escapes i a k with
      | true => rfl
      | false =>
        simp [escapes, List.any_eq_false,reach_exact] at test
        apply False.elim
        apply miss
        refine (admit_raw ..).mpr ⟨eq,(vis k).mpr ⟨test.1,?_⟩⟩
        intro e mem
        obtain ⟨h,p⟩ := r.before_edge path e mem
        exact test.2 e h p
    · exact .inl eq
  · rintro (ne | yes)
    · exact kept fun h => ne ((admit_raw ..).mp h).1
    simp [escapes,reach_exact] at yes
    rcases yes with denied | ⟨e,mem,h,denied⟩
    · exact kept fun h => Bool.false_ne_true (denied.symm.trans ((admit_raw ..).mp h).2)
    obtain ⟨es,path⟩ := r.trace h
    have next := r.extend path e mem rfl
    obtain ⟨u,b,p,_,q,_,vis⟩ := r.dispatch ok next t a member old
    refine ⟨_,_,u,b,next,p,q,fun h => ?_⟩
    have visible := (vis k).mp ((admit_raw ..).mp h).2
    exact Bool.false_ne_true (denied.symm.trans (visible.2 e (by simp)))
end Table
end Fresh.Effect.ScriptRows.CallbackState.Routing
