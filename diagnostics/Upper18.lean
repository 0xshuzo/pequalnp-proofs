import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9822.Upper18
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def control : Circuit := ⟨[
  ⟨.or,[1,9]⟩,
  ⟨.or,[8,10]⟩,
  ⟨.and,[6,11]⟩,
  ⟨.or,[7,1]⟩,
  ⟨.and,[2,13]⟩,
  ⟨.or,[0,3]⟩,
  ⟨.or,[9,15]⟩,
  ⟨.and,[4,16]⟩,
  ⟨.or,[5,3]⟩,
  ⟨.and,[8,18]⟩,
  ⟨.or,[5,9]⟩,
  ⟨.and,[7,20]⟩,
  ⟨.and,[0,5]⟩,
  ⟨.or,[19,12]⟩,
  ⟨.or,[21,23]⟩,
  ⟨.or,[22,14]⟩,
  ⟨.or,[17,24]⟩,
  ⟨.or,[26,25]⟩],27⟩

def legal (g : Gate) : Bool :=
  decide (g.op = .and ∨ g.op = .or ∨ g.op = .not) && decide (g.inputs.length ≤ 2)

theorem fanin : FanInTwo control := by
  have hall : control.gates.all legal = true := by decide +kernel
  intro g hg
  have h := (List.all_eq_true.1 hall) g hg
  simpa only [legal, Bool.and_eq_true, decide_eq_true_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using h


def target (x : Fin 10 → Bool) : Bool := (x 1 && x 2) || (x 3 && x 4) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 6) || (x 2 && x 7) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 7 && x 9) || (x 6 && x 9) || (x 6 && x 8) || (x 5 && x 8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem control_correct : HasCircuitSize 10 target 18 := by
  refine ⟨control, fanin, by decide +kernel, fun x => ?_⟩
  change (((x 4 && ((x 9 || ((x 0 || (x 3 || false)) || false)) && true)) || (((x 7 && ((x 5 || (x 9 || false)) && true)) || (((x 8 && ((x 5 || (x 3 || false)) && true)) || ((x 6 && ((x 8 || ((x 1 || (x 9 || false)) || false)) && true)) || false)) || false)) || false)) || (((x 0 && (x 5 && true)) || ((x 2 && ((x 7 || (x 1 || false)) && true)) || false)) || false)) = _
  simp only [target, Bool.or_false, Bool.and_true, Bool.and_or_distrib_left, Bool.and_or_distrib_right]
  ac_rfl

end PEqualNP.Outside.L_meta_9822.Upper18
