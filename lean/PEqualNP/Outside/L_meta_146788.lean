import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146788

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.or, [5, 2]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146788

theorem PEqualNP.Outside.L_meta_146788 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446669014861067187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_146788.circ, PEqualNP.Outside.L_meta_146788.fan, ?_⟩
  decide
