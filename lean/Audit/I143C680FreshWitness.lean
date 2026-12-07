import Yulang.I143FreshWitness680

namespace Yulang.I143.C680.FreshWitnessAudit
open Yulang.I143.C679.NoFiniteProbes (tagged)
open FreshWitness (choose)

theorem numeric_cut : choose [tagged 7,tagged 2,.top,.bottom] = 8 := by cbv

theorem no_visible_tags : choose [.top,.bottom] = 0 := by cbv

theorem union_root_cut : choose [.inter (tagged 2) (.union (tagged 10) (tagged 5))] = 11 := by cbv

end Yulang.I143.C680.FreshWitnessAudit

#print axioms Yulang.I143.C680.FreshWitness.probe_stable
#print axioms Yulang.I143.C680.FreshWitness.choose_sound
#print axioms Yulang.I143.C680.FreshWitness.computed_counterexample
#print axioms Yulang.I143.C680.FreshWitness.compact_counterexample
#print axioms Yulang.I143.C680.FreshWitnessAudit.numeric_cut
#print axioms Yulang.I143.C680.FreshWitnessAudit.no_visible_tags
#print axioms Yulang.I143.C680.FreshWitnessAudit.union_root_cut
