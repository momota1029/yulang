import Fresh.ScriptStored
import Fresh.WeakCalls

/-! §4.7. An address identifies a binding and a position inside its
    solved type. Separate layouts for value leaves and signed rows keep
    the two namespaces disjoint. Reusing a port and tying copies in
    both directions give the same constraints on the interface. -/
namespace Fresh.Effect.ScriptRows.Shared
open Fresh.Interval.UnionFlow
open Fresh.Interval
variable {α κ : Type} [DecidableEq κ] {n : Nat}

abbrev Layout (κ : Type) := List (κ × Nat)

def slots (l : Layout κ) (k : κ) :=
  (l.filter fun p => decide (p.1 = k)).map Prod.snd

def groups (l : Layout κ) : WeakCalls.Groups :=
  (l.map Prod.fst).eraseDups.map (slots l)

def Agrees (l : Layout κ) (m : UnionFlow.Env α) :=
  ∀ k i j, (k,i) ∈ l → (k,j) ∈ l → m i = m j

theorem sharing (l : Layout κ) (m : UnionFlow.Env α) :
    WeakCalls.Shared (groups l) m ↔ Agrees l m := by
  have mem (k : κ) (i : Nat) : i ∈ slots l k ↔ (k,i) ∈ l := by
    simp [slots]
  constructor
  · intro h k i j hi hj
    have key : k ∈ (l.map Prod.fst).eraseDups :=
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(k,i),hi,rfl⟩)
    obtain ⟨v,all⟩ := h _ (List.mem_map.mpr ⟨k,key,rfl⟩)
    exact (all i ((mem ..).mpr hi)).trans (all j ((mem ..).mpr hj)).symm
  · intro h g hit
    obtain ⟨k,p,rfl⟩ := List.mem_map.mp hit
    obtain ⟨⟨a,i⟩,hi,eq⟩ := List.mem_map.mp (List.mem_eraseDups.mp p)
    change a = k at eq
    subst a
    exact ⟨m i,fun j hj => h k j i ((mem ..).mp hj) hi⟩

def link (g : Filtered) (l : Layout κ) : Filtered :=
  { g with edges := g.edges ++ (WeakCalls.ties (groups l)).flatMap fun (i,j) =>
    [⟨i,j,[]⟩,⟨j,i,[]⟩] }

theorem linked (g : Filtered) (l : Layout κ) (allow : Atom → Permission)
    (ρ : Atom → Row n) (r : Nat → Row (n+1)) :
    (link g l).Admissible allow ρ r ↔ g.Admissible allow ρ r ∧ Agrees l r := by
  rw [← sharing,WeakCalls.connected]
  constructor
  · rintro ⟨seed,step⟩
    refine ⟨⟨seed,fun e h => step e (List.mem_append.mpr (.inl h))⟩,?_⟩
    rintro ⟨i,j⟩ hit
    funext x
    apply propext
    constructor
    · exact fun h => step ⟨i,j,[]⟩ (List.mem_append.mpr (.inr
        (List.mem_flatMap.mpr ⟨(i,j),hit,.head _⟩))) x h (by simp [Edge.forwards])
    · exact fun h => step ⟨j,i,[]⟩ (List.mem_append.mpr (.inr
        (List.mem_flatMap.mpr ⟨(i,j),hit,.tail _ (.head _)⟩))) x h (by simp [Edge.forwards])
  · rintro ⟨⟨seed,step⟩,same⟩
    refine ⟨seed,?_⟩
    intro e hit
    rcases List.mem_append.mp hit with edge | tie
    · exact step _ edge
    obtain ⟨⟨i,j⟩,h,t⟩ := List.mem_flatMap.mp tie
    have eq : r i = r j := same _ h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl | rfl <;> simp [eq,Edge.forwards]

def upper (g : Filtered) (allow : Atom → Permission) (ρ : Atom → Row n) (i : Nat) : Row n :=
  fun x => ∃ s ∈ g.summary allow i, ρ s.1 x ∧ ∀ k ∈ s.2, x ≠ raw k

theorem rows (g : Filtered) (l : Layout κ) (allow : Atom → Permission)
    (ρ : Atom → Row n) (i : Nat) (x : Mark n) :
    upper (link g l) allow ρ i x ↔
    ∀ r, g.Admissible allow ρ r → Agrees l r → ∃ y, r i y ∧ release y = x := by
  simp only [upper,Filtered.summary_exact,linked,and_imp]

/-- Both endpoints of a value projection and the entire released row.
    A single assignment witnesses all the marks of the proposed bound. -/
theorem principal [DecidableEq α] (p : System α) (values rows : Layout κ)
    (g : Filtered) (allow : Atom → Permission) (ρ : Atom → Row n)
    (arg out latent : Nat) (a b : UnionFlow.Ty α) (q : Row n) :
    (UnionFlow.valid (WeakCalls.attach p (groups values)) = true ∧
     (UnionFlow.project (WeakCalls.attach p (groups values)) arg out).Offers a b ∧
     UnionFlow.Sub (upper (link g rows) allow ρ latent) q) ↔
    ∃ s r, (UnionFlow.Models p s ∧ Agrees values s) ∧ UnionFlow.Sub a (s arg) ∧ UnionFlow.Sub (s out) b ∧
      g.Admissible allow ρ r ∧ Agrees rows r ∧ ∀ y, r latent y → q (release y) := by
  constructor
  · rintro ⟨ok,bounds,effects⟩
    obtain ⟨s,⟨model,shared⟩,input,output⟩ := (WeakCalls.offers _ _ ok ..).mp bounds
    have h := (link g rows).admissible allow ρ
    obtain ⟨base,tied⟩ := (linked ..).mp h
    refine ⟨s,_,⟨model,(sharing ..).mp shared⟩,input,output,base,tied,?_⟩
    intro y mem
    exact effects _ ((Filtered.summary_exact ..).mpr fun _ adm =>
      ⟨y,(link g rows).minimal allow ρ adm _ _ mem,rfl⟩)
  · rintro ⟨s,r,⟨model,shared⟩,input,output,base,tied,restrict⟩
    have together := (sharing ..).mpr shared
    have ok := (WeakCalls.exact p (groups values)).mpr ⟨s,model,together⟩
    refine ⟨ok,(WeakCalls.offers _ _ ok ..).mpr ⟨s,⟨model,together⟩,input,output⟩,?_⟩
    intro x h
    obtain ⟨y,m,rfl⟩ := (Shared.rows ..).mp h r base tied
    exact restrict y m

/-- §7.3. One path for a computation parameter. Its own permission
    and its own handler graph determine which raw keys it consumes. -/
structure Path where
  graph : Filtered
  mask : Permission
  src : Nat
  dst : Nat

namespace Path

def cut (p : Path) := p.graph.removed p.mask p.src p.dst

def live (p : Path) := p.dst ∈ p.graph.routes (.formal 0) p.src

def survives (p : Path) (x : Mark n) :=
  p.dst ∈ p.graph.routes (Filtered.probe (admit p.mask x)) p.src

def common (first : Path) (tail : List Path) :=
  first.cut.filter fun k => tail.all fun p => decide (k ∈ p.cut)

theorem member (first : Path) (tail : List Path) (k : Key) :
    k ∈ common first tail ↔ ∀ p ∈ first :: tail, k ∈ p.cut := by
  simp only [common,List.mem_filter,List.all_eq_true,decide_eq_true_eq,List.forall_mem_cons]

private theorem witness (ps : List Path) (k : Key) (h : ¬ ∀ p ∈ ps, k ∈ p.cut) :
    ∃ p ∈ ps, k ∉ p.cut := by
  induction ps with
  | nil => exact False.elim (h (by simp))
  | cons p ps ih =>
    by_cases hit : k ∈ p.cut
    · obtain ⟨q,hq,no⟩ := ih (fun rest => h (List.forall_mem_cons.mpr ⟨hit,rest⟩))
      exact ⟨q,.tail _ hq,no⟩
    · exact ⟨p,.head _,hit⟩

/-- A raw or protected occurrence survives the common subtraction
    exactly when some live alternative transmits it. -/
theorem residual (first : Path) (tail : List Path)
    (allLive : ∀ p ∈ first :: tail, p.live) (x : Mark n) :
    (∀ k ∈ common first tail, x ≠ raw k) ↔
      ∃ p ∈ first :: tail, p.survives x := by
  constructor
  · intro keep
    by_cases all : ∀ p ∈ first :: tail, x.key ∈ p.cut
    · refine ⟨first,.head _,(Filtered.route_exact ..).mpr ⟨allLive _ (.head _),?_⟩⟩
      intro k _ eq
      exact keep x.key ((member ..).mpr all) (by rw [eq]; rfl)
    · obtain ⟨p,hp,no⟩ := witness _ _ all
      refine ⟨p,hp,(Filtered.route_exact ..).mpr ⟨allLive p hp,?_⟩⟩
      intro k hk eq
      exact no (by rw [eq]; exact hk)
  · rintro ⟨p,hp,yes⟩ k hk
    exact ((Filtered.route_exact ..).mp yes).2 k ((member ..).mp hk p hp)

end Path

/-- Closed call after module projection. The layout pairs each shared
    callback value with the result row observed on reopening it. -/
structure Report where
  result : Nat
  edges : List (Nat × Nat × List CollectorCheck.Pair)
  starts : List (Nat × CollectorCheck.Pair)
  layout : Layout Nat
  emitted : List CollectorCheck.Pair

namespace Report
open CollectorCheck
variable (r : Shared.Report)

def graph : Filtered :=
  ⟨r.starts.map (fun (i,k) => (i,.operation (key k))),
    r.edges.map fun (i,j,ks) => ⟨i,j,ks.map key⟩⟩

def projected :=
  (r.starts.filter fun (j,k) =>
    decide (r.result ∈ (link r.graph r.layout).routes (.operation (key k)) j)).map
      fun p => key p.2

def check := CollectorCheck.Report.agrees (r.emitted.map key) r.projected

def actual : Atom → Row n := Atom.eval (fun _ _ => False) (fun _ _ => False)

theorem exact (ok : r.check = true) (x : Mark n) :
    (∃ k ∈ r.emitted.map key, x = raw k) ↔
    ∀ m, r.graph.Admissible (fun _ => .glob) actual m → Agrees r.layout m →
      ∃ y, m r.result y ∧ release y = x := by
  have same := (CollectorCheck.Report.agrees_iff ..).mp ok
  let g := link r.graph r.layout
  let allow : Atom → Permission := fun _ => .glob
  have least : (∀ m, r.graph.Admissible allow actual m → Agrees r.layout m →
      ∃ y, m r.result y ∧ release y = x) ↔
      ∃ y, g.trace allow actual r.result y ∧ release y = x := by
    constructor
    · intro h
      obtain ⟨adm,agree⟩ := (linked ..).mp (g.admissible allow actual)
      exact h _ adm agree
    · rintro ⟨y,mem,eq⟩ m adm agree
      exact ⟨y,g.minimal _ _ ((linked ..).mpr ⟨adm,agree⟩) _ _ mem,eq⟩
  rw [least]
  constructor
  · rintro ⟨k,mem,rfl⟩
    obtain ⟨⟨j,p⟩,hit,rfl⟩ := List.mem_map.mp ((same _).mp mem)
    obtain ⟨start,path⟩ := List.mem_filter.mp hit
    refine ⟨_,⟨(j,.operation (key p)),List.mem_map.mpr ⟨(j,p),start,rfl⟩,
      raw (key p),rfl,rfl,?_⟩,release_admit ..⟩
    change r.result ∈ g.routes (Filtered.probe (admit .glob (raw (n := n) (key p)))) j
    rw [(admit_raw ..).mpr ⟨rfl,rfl⟩]
    simpa [Filtered.probe,raw,origin] using of_decide_eq_true path
  · rintro ⟨_,⟨s,mem,y,hy,rfl,path⟩,rfl⟩
    rw [release_admit]
    obtain ⟨⟨j,k⟩,start,rfl⟩ := List.mem_map.mp mem
    change y = raw (key k) at hy
    subst y
    refine ⟨key k,(same _).mpr (List.mem_map.mpr ⟨(j,k),List.mem_filter.mpr ⟨start,?_⟩,rfl⟩),rfl⟩
    apply decide_eq_true
    change r.result ∈ g.routes (Filtered.probe (admit .glob (raw (n := n) (key k)))) j at path
    rw [(admit_raw ..).mpr ⟨rfl,rfl⟩] at path
    simpa [Filtered.probe,raw,origin] using path

end Report
end Fresh.Effect.ScriptRows.Shared
