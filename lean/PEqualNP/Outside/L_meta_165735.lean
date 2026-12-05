import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165735

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [4, 2]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165735

theorem PEqualNP.Outside.L_meta_165735 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4543920089913573183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_165735.circ, PEqualNP.Outside.L_meta_165735.fan, ?_⟩
  decide
