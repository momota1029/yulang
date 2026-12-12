import Fresh.EffectMethodWork
import Fresh.IntervalCacheGrowth

/-! §5.8b. The value and role tiers and the visible row transfers are
    inputs. A producer supplies lookup information. Only explicit row
    transfers forward its effects, since a method may handle them. -/
namespace Fresh.Effect.Dot.Feedback
open Block (Member Forced snapshot)
open Interval.Named (Term)

structure Watch where
  caller : Nat
  producer : Nat
  arg : Term
  slot : Nat
  site : Site

abbrev Hit := Nat × Nat
abbrev Pick := Watch × Hit
abbrev Probe := Watch → Option Hit

def edge (p : Pick) : Member := ⟨p.1.caller,[],[p.2.2],none⟩

def rows (ds : List Member) (ps : List Pick) := ds ++ ps.map edge

def answer (facts : List Block.Fact) (w : Watch) :=
  w.site.resolve (Site.known facts w.producer)

def probe (facts : List Block.Fact) (w : Watch) : Option Hit :=
  match answer facts w with
  | .unique (.effect p d) => some (p,d)
  | _ => none

def Lookup (ds : List Member) (f : Probe) :=
  ∀ w p d, f w = some (p,d) ↔
    w.site.Answers (fun q => Forced ds (w.producer,.known q)) (.unique (.effect p d))

theorem answer_exact (ds w v) :
    answer (snapshot ds) w = v ↔
      w.site.Answers (fun p => Forced ds (w.producer,.known p)) v := by
  apply Site.resolve_exact
  intro p
  rw [Site.known_exact,Block.snapshot_exact]

theorem probe_exact (ds) : Lookup ds (probe (snapshot ds)) := by
  intro w p d
  rw [← answer_exact,probe]
  cases answer (snapshot ds) w with
  | unique t => cases t <;> simp
  | _ => simp

theorem Lookup.unique {ds f} (h : Lookup ds f) : f = probe (snapshot ds) := by
  funext w
  apply Option.ext
  rintro ⟨p,d⟩
  exact (h w p d).trans (probe_exact ds w p d).symm

def picked (f : Probe) (ws : List Watch) : List Pick :=
  ws.filterMap fun w => (f w).map (w,·)

def waiting (f : Probe) (ws : List Watch) := ws.filter fun w => (f w).isNone

theorem partition (f ws) :
    ((picked f ws).map Prod.fst ++ waiting f ws).Perm ws := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    unfold picked waiting at *
    cases e : f w <;> simp only [List.filterMap_cons,e,Option.map_none,Option.map_some,
      List.filter_cons,Option.isNone_none,Option.isNone_some,↓reduceIte,Bool.false_eq_true,
      List.map_cons,List.cons_append]
    · exact List.perm_middle.trans (.cons _ ih)
    · exact .cons _ ih

theorem progress {f ws} (h : picked f ws ≠ []) :
    (waiting f ws).length < ws.length := by
  have eq := (partition f ws).length_eq
  simp only [List.length_append,List.length_map] at eq
  have pos := List.length_pos_iff.mpr h
  omega

structure Result where
  plan : List Pick
  rest : List Watch
  rounds : Nat

def Result.prepend (ps : List Pick) (r : Result) : Result :=
  ⟨ps ++ r.plan,r.rest,r.rounds+1⟩

/-- No uncommitted edge can justify a choice. A step is maximal:
    the same function, characterized on every site, classifies all dots. -/
inductive Resolves : List Member → List Watch → Result → Prop where
  | stop {ds ws f} : Lookup ds f → picked f ws = [] → Resolves ds ws ⟨[],ws,0⟩
  | step {ds ws f r} : Lookup ds f → picked f ws ≠ [] →
      Resolves (rows ds (picked f ws)) (waiting f ws) r →
      Resolves ds ws (r.prepend (picked f ws))

def run (ds : List Member) (ws : List Watch) : Result :=
  let f := probe (snapshot ds)
  if _h : picked f ws = [] then ⟨[],ws,0⟩
  else (run (rows ds (picked f ws)) (waiting f ws)).prepend (picked f ws)
termination_by ws.length
decreasing_by exact progress _h

theorem run_sound (ds ws) : Resolves ds ws (run ds ws) := by
  rw [run]
  split
  · exact .stop (probe_exact ds) (by assumption)
  · exact .step (probe_exact ds) (by assumption) (run_sound _ _)
termination_by ws.length
decreasing_by exact progress (by assumption)

theorem run_exact (ds ws r) : run ds ws = r ↔ Resolves ds ws r := by
  constructor
  · rintro rfl; exact run_sound _ _
  · intro h
    induction h with
    | stop ok done => rw [run,← ok.unique]; simp only [done,↓reduceDIte]
    | step ok more _ ih => rw [run,← ok.unique]; simp only [more,↓reduceDIte,ih]

end Fresh.Effect.Dot.Feedback
