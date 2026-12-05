import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164933

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [3, 2]⟩, ⟨GateOp.and, [4, 1]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.and, [2, 0]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164933

theorem PEqualNP.Outside.L_meta_164933 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16764826225845248160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_164933.circ, PEqualNP.Outside.L_meta_164933.fan, ?_⟩
  decide
