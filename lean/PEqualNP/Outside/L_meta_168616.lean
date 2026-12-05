import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168616

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [12, 2]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168616

theorem PEqualNP.Outside.L_meta_168616 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348130682256290032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_168616.circ, PEqualNP.Outside.L_meta_168616.fan, ?_⟩
  decide
