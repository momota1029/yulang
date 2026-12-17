import Yulang.ArrowPackets

/-!
Safety is required at every finite observation depth of an unbounded
machine. The index guards *both* directions of a call and a request.
A response at depth j can be any object which satisfies its type at j.
The next request may carry a closure referencing the very same operation.
Neither a finite enumeration nor stratification of signatures is used.
-/
namespace Yulang.UnifiedInference.ArrowPackets

open Directed (Occurrence Capturable raw)
open OperationalTyping (Boundary)
open InfiniteOperationalCorrespondence (CoreType CoreComp Model)
open InfiniteRowHygiene (Included emptyRow joinRow residualRow)
open OperationPackets (Interface)
open StructuralBase (Subtype)

variable {n : Nat} {Key Atom : Type}

private theorem smaller {l : Nat} {t u : CoreType n Key}
    (h : t.lookup l = some u) : sizeOf u < sizeOf t := by
  induction t with
  | record i x tail _ ih =>
    rw [StructuralBase.Ty.lookup] at h
    split at h
    · cases h; simp; omega
    · have := ih h; simp; omega
  | _ => contradiction

abbrev Test (n : Nat) (Key Atom : Type) (k : Nat) :=
  ∀ i, i < k → CoreComp n Key → Job n Key Atom → Prop

variable (M : Machine n Key Atom)

def valid {k : Nat} (lower : Test n Key Atom k) :
    CoreType n Key → Object n Key Atom → Prop
  | .base b, v => ∃ a, v = .leaf a ∧ M.tag a = b
  | .bottom, _ => False
  | .top, _ => True
  | .union x y, v => valid lower x v ∨ valid lower y v
  | .inter x y, v => valid lower x v ∧ valid lower y v
  | .pair x y, v => ∃ a b, v = .pair a b ∧ valid lower x a ∧ valid lower y b
  | .variant i x, v => ∃ a, v = .variant i a ∧ valid lower x a
  | .arrow x l y r, v => v.callable ∧ ∀ j (h : j < k) arg,
      lower j h (x,l) arg → lower j h (y,r) (call M v arg)
  | .emptyRecord, v => v.isRecord
  | .record i x tail, v => v.isRecord ∧ ∀ l u,
      (h : (StructuralBase.Ty.record i x tail).lookup l = some u) →
      ∃ w, v.lookup l = some w ∧ valid lower u w
termination_by t _ => sizeOf t
decreasing_by all_goals first | exact smaller h | decreasing_tactic

variable [DecidableEq Key] (σ : Interface n Key Atom)

private def inspect (k : Nat) (lower : Test n Key Atom (k+1)) (c : CoreComp n Key) :
    Head n Key Atom → Prop
  | .error => False
  | .abort a => M.tag a = .str
  | .step x => lower k (Nat.lt_succ_self k) c x
  | .done v => valid M lower c.1 v
  | .request m d stack =>
    c.2 m ∧ valid M (k := k) (fun j h => lower j (by omega)) (σ.input m.key) d ∧
      ∀ j (h : j ≤ k) w, valid M (k := j) (fun i hi => lower i (by omega)) (σ.output m.key) w →
        lower j (by omega) c (plug stack w)

def Safe : Nat → CoreComp n Key → Job n Key Atom → Prop
  | 0, _, _ => True
  | k+1, c, x => inspect M σ k (fun i _ => Safe i) c (next M x)
termination_by k _ _ => k

def Member (k : Nat) := valid M (k := k) (fun j _ => Safe M σ j)

variable {M σ} {k i : Nat} {c d : CoreComp n Key} {x y : Job n Key Atom}
    {v : Object n Key Atom} {a b : CoreType n Key}

theorem zero : Safe M σ 0 c x := by rw [Safe]; trivial

theorem step (h : next M x = .step y) :
    Safe M σ (k+1) c x ↔ Safe M σ k c y := by rw [Safe,h,inspect]

theorem done (h : next M x = .done v) :
    Safe M σ (k+1) c x ↔ Member M σ (k+1) c.1 v := by rw [Safe,h,inspect]; rfl

def Responds (M : Machine n Key Atom) (σ : Interface n Key Atom) (k : Nat) (c : CoreComp n Key)
    (m : Occurrence n Key) (stack : List (Frame n Key Atom)) : Prop :=
  ∀ i ≤ k, ∀ w, Member M σ i (σ.output m.key) w → Safe M σ i c (plug stack w)

theorem request {m : Occurrence n Key} {stack : List (Frame n Key Atom)}
    (h : next M x = .request m v stack) :
    Safe M σ (k+1) c x ↔ c.2 m ∧ Member M σ k (σ.input m.key) v ∧ Responds M σ k c m stack := by
  rw [Safe,h,inspect]; rfl

theorem aborted {msg : Atom} (h : next M x = .abort msg) :
    Safe M σ (k+1) c x ↔ M.tag msg = .str := by rw [Safe,h,inspect]

theorem noError (h : Safe M σ (k+1) c x) : next M x ≠ .error := by
  intro bad
  rw [Safe,bad,inspect] at h
  exact h

theorem Member.shorten (h : Member M σ k a v) (le : i ≤ k) : Member M σ i a v := by
  induction a, v using valid.induct <;> rw [Member,valid] at h ⊢
  case case1 => exact h
  case case2 => exact h
  case case3 => exact h
  case case9 => exact h
  case case4 l r => exact h.imp l r
  case case5 l r => exact ⟨l h.1,r h.2⟩
  case case6 l r =>
    obtain ⟨x,y,rfl,hx,hy⟩ := h
    exact ⟨x,y,rfl,l _ hx,r _ hy⟩
  case case7 child =>
    obtain ⟨x,rfl,value⟩ := h
    exact ⟨x,rfl,child _ value⟩
  case case8 => exact ⟨h.1, fun j lt => h.2 j (Nat.lt_of_lt_of_le lt le)⟩
  case case10 ih =>
    refine ⟨h.1, fun l u found => ?_⟩
    obtain ⟨x,hit,hx⟩ := h.2 l u found
    exact ⟨x,hit,ih l u found x hx⟩

theorem Safe.shorten (h : Safe M σ k c x) (le : i ≤ k) : Safe M σ i c x := by
  induction i generalizing k x with
  | zero => exact zero
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases atHead : next M x with
      | error => exact (noError h atHead).elim
      | abort _ => exact (aborted atHead).mpr ((aborted atHead).mp h)
      | step y => exact (step atHead).mpr (ih ((step atHead).mp h) (by omega))
      | done v => exact (done atHead).mpr (((done atHead).mp h).shorten le)
      | request m d stack =>
        obtain ⟨inRow, payload, rest⟩ := (request atHead).mp h
        exact (request atHead).mpr ⟨inRow, payload.shorten (by omega), fun j hj => rest j (by omega)⟩

private theorem widenMember
    (weaken : ∀ j < k, ∀ c d : CoreComp n Key, Inference.Comp.le (Model n Key) c d →
      ∀ x, Safe M σ j c x → Safe M σ j d x)
    (sub : Subtype Included a b) (h : Member M σ k a v) : Member M σ k b v := by
  induction sub generalizing v with
  | refl => exact h
  | trans _ _ l r => exact r (l h)
  | bottom => rw [Member,valid] at h; contradiction
  | top => rw [Member,valid]; trivial
  | unionLeft => rw [Member,valid]; exact .inl h
  | unionRight => rw [Member,valid]; exact .inr h
  | unionElim _ _ l r => rw [Member,valid] at h; exact h.elim (fun hx => l hx) (fun hy => r hy)
  | interLeft => rw [Member,valid] at h; exact h.1
  | interRight => rw [Member,valid] at h; exact h.2
  | interIntro _ _ l r => rw [Member,valid]; exact ⟨l h,r h⟩
  | pair _ _ l r =>
    rw [Member,valid] at h ⊢
    obtain ⟨x,y,rfl,hx,hy⟩ := h
    exact ⟨x,y,rfl,l hx,r hy⟩
  | variant _ child =>
    rw [Member,valid] at h ⊢
    obtain ⟨x,rfl,hx⟩ := h
    exact ⟨x,rfl,child hx⟩
  | @arrow a b l r u w m n arg input ret output _ _ =>
    rw [Member,valid] at h ⊢
    exact ⟨h.1, fun i hi x hx => weaken i hi (u,m) (w,n) ⟨ret,output⟩ _
      (h.2 i hi x (weaken i hi (a,l) (b,r) ⟨arg,input⟩ _ hx))⟩
  | record src dst fields _ ih =>
    have recd : v.isRecord := by
      cases src <;> rw [Member,valid] at h
      · exact h
      · exact h.1
    cases dst with
    | empty => rw [Member,valid]; exact recd
    | field =>
      rw [Member,valid]
      refine ⟨recd, fun label ty found => ?_⟩
      obtain ⟨u,hit⟩ := fields label ty found
      cases src with
      | empty => contradiction
      | field =>
        rw [Member,valid] at h
        obtain ⟨x,get,hx⟩ := h.2 label u hit
        exact ⟨x,get,ih label u ty hit found hx⟩

theorem Safe.widen (h : Safe M σ k c x) (sub : Inference.Comp.le (Model n Key) c d) :
    Safe M σ k d x := by
  induction k using Nat.strongRecOn generalizing c d x with
  | ind k ih =>
    cases k with
    | zero => exact zero
    | succ k =>
      cases atHead : next M x with
      | error => exact (noError h atHead).elim
      | abort _ => exact (aborted atHead).mpr ((aborted atHead).mp h)
      | step y => exact (step atHead).mpr (ih k (by omega) ((step atHead).mp h) sub)
      | done v =>
        exact (done atHead).mpr (widenMember (fun i hi _ _ le _ hx => ih i hi hx le)
          sub.1 ((done atHead).mp h))
      | request m d stack =>
        obtain ⟨inRow, payload, rest⟩ := (request atHead).mp h
        exact (request atHead).mpr ⟨sub.2 _ inRow,payload,
          fun j hj w hw => ih j (by omega) (rest j hj w hw) sub⟩

theorem Member.widen (h : Member M σ k a v) (sub : Subtype Included a b) :
    Member M σ k b v := widenMember (fun _ _ _ _ le _ hx => hx.widen le) sub h

theorem Member.value (h : Member M σ k c.1 v) : Safe M σ k c (.value v) := by
  cases k
  · exact zero
  · exact (done rfl).mpr h

variable {fr : Frame n Key Atom}

/-- A request crosses a new outer frame in one step. If forwarded, the
same frame is reinstalled *outside* the saved stack on every reply.
The transformed mark must retain its key, hence its response type. -/
theorem Safe.frame (h : Safe M σ k c x)
    (ret : ∀ i < k, ∀ v, Member M σ (i+1) c.1 v → Safe M σ i d (accept M fr v))
    (op : ∀ i < k, ∀ m payload stack, c.2 m → Member M σ i (σ.input m.key) payload →
      Responds M σ i c m stack →
      (∀ m' : Occurrence n Key, m'.key = m.key → d.2 m' →
        Safe M σ i d (.ask m' payload (fr :: stack))) →
      Safe M σ i d (route m payload stack fr)) :
    Safe M σ k d (.chain x fr) := by
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    cases k with
    | zero => exact zero
    | succ k =>
      cases head : next M x with
      | error => exact (noError h head).elim
      | abort msg =>
        exact (aborted (msg := msg) (by rw [next,head,push])).mpr ((aborted head).mp h)
      | step y =>
        rw [step (y := .chain y fr) (by rw [next,head,push])]
        exact ih k (by omega) ((step head).mp h) (fun i hi => ret i (by omega))
          (fun i hi => op i (by omega))
      | done v =>
        rw [step (y := accept M fr v) (by rw [next,head,push])]
        exact ret k (by omega) v ((done head).mp h)
      | request m payload stack =>
        obtain ⟨inRow,packet,rest⟩ := (request head).mp h
        rw [step (y := route m payload stack fr) (by rw [next,head,push])]
        refine op k (by omega) _ _ _ inRow packet rest ?_
        intro m' same mem
        cases k with
        | zero => exact zero
        | succ k =>
          refine (request (M := M) (x := .ask m' payload (fr :: stack)) rfl).mpr ⟨mem,?_,?_⟩
          · rw [same]; exact packet.shorten (by omega)
          · intro i hi w hw
            rw [same] at hw
            rw [plug_cons]
            exact ih i (by omega) (rest i (by omega) _ hw) (fun j hj => ret j (by omega))
              (fun j hj => op j (by omega))

def Forwards (fr : Frame n Key Atom) :=
  ∀ m v stack, route m v stack fr = .ask m v (fr :: stack)

theorem Safe.bind (h : Safe M σ k c x) (fwd : Forwards fr) (rows : Included c.2 d.2)
    (ret : ∀ i < k, ∀ v, Member M σ (i+1) c.1 v → Safe M σ i d (accept M fr v)) :
    Safe M σ k d (.chain x fr) := by
  apply h.frame ret
  intro i _ m v stack mem _ _ send
  rw [fwd]; exact send m rfl (rows m mem)

theorem Responds.resume {m : Occurrence n Key} {stack : List (Frame n Key Atom)}
    (h : Responds M σ k c m stack) :
    Member M σ k (.arrow (σ.output m.key) emptyRow c.1 c.2) (.resume stack) := by
  rw [Member,valid]
  refine ⟨trivial, ?_⟩
  intro j hj arg safe
  change Safe M σ j (σ.output m.key,emptyRow) arg at safe
  exact safe.bind (fr := .resume stack) (fun _ _ _ => rfl) (fun _ h => False.elim h)
    fun i hi _ ok => h i (by omega) _ (ok.shorten (by omega))

theorem emit {key : Key} (payload : Member M σ k (σ.input key) v)
    (allow : c.2 (raw key)) (sub : Subtype Included (σ.output key) c.1) :
    Safe M σ k c (.ask (raw key) v []) := by
  cases k with
  | zero => exact zero
  | succ k =>
    refine (request rfl).mpr ⟨allow,payload.shorten (by omega),?_⟩
    intro i _ reply ok
    exact Member.value (ok.widen sub)

/- All-depth safety includes every path of responses, even if the
context calls a payload before choosing how often to resume. -/
def Typed (M : Machine n Key Atom) (σ : Interface n Key Atom) (c : CoreComp n Key)
    (x : Job n Key Atom) : Prop := ∀ k, Safe M σ k c x

def Has (M : Machine n Key Atom) (σ : Interface n Key Atom) (a : CoreType n Key)
    (v : Object n Key Atom) : Prop := ∀ k, Member M σ k a v

theorem Has.call {l r : RecursiveRows.SetRow n Key}
    (fn : Has M σ (.arrow a l b r) v) (arg : Typed M σ (a,l) x) :
    Typed M σ (b,r) (call M v x) := by
  intro k
  have h := fn (k+1)
  rw [Member, valid] at h
  exact h.2 k (by omega) x (arg k)

/-- The alternative `error` is impossible. A request exposes a real
object of its declared type and an unrestricted callable resumption. -/
theorem Typed.progress (h : Typed M σ c x) :
    match next M x with
    | .error => False
    | .abort msg => M.tag msg = .str
    | .step y => Typed M σ c y
    | .done v => Has M σ c.1 v
    | .request m v stack =>
      c.2 m ∧ Has M σ (σ.input m.key) v ∧
      Has M σ (.arrow (σ.output m.key) emptyRow c.1 c.2) (.resume stack) ∧
      ∀ w, Has M σ (σ.output m.key) w → Typed M σ c (plug stack w) := by
  cases head : next M x with
  | error => exact noError (h 1) head
  | abort _ => exact (aborted head).mp (h 1)
  | step y => exact fun k => (step head).mp (h (k+1))
  | done v => exact fun k => ((done head).mp (h (k+1))).shorten (by omega)
  | request m v stack =>
    have seen (k : Nat) := (request head).mp (h (k+1))
    exact ⟨(seen 0).1, fun k => (seen k).2.1, fun k => (seen k).2.2.resume,
      fun w hw k => (seen k).2.2 k (by omega) w (hw k)⟩

/-- A path may interleave arbitrarily many external replies with
machine steps. Unused requests do not require inhabitation of the
reply type. A resumption can be used along several such paths. -/
inductive Walk (M : Machine n Key Atom) (σ : Interface n Key Atom) :
    Job n Key Atom → Job n Key Atom → Prop where
  | refl {start : Job n Key Atom} : Walk M σ start start
  | step : Walk M σ start middle → next M middle = .step finish → Walk M σ start finish
  | answer : Walk M σ start middle → next M middle = .request m packet stack →
      Has M σ (σ.output m.key) w → Walk M σ start (plug stack w)

theorem Walk.preserve (path : Walk M σ x y) (safe : Typed M σ c x) : Typed M σ c y := by
  induction path with
  | refl => exact safe
  | step _ head ih =>
    have result := ih.progress
    rw [head] at result
    exact result
  | answer _ head ok ih =>
    have result := ih.progress
    rw [head] at result
    exact result.2.2.2 _ ok

end Yulang.UnifiedInference.ArrowPackets
