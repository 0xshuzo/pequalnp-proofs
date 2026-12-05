import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150010

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150010

theorem PEqualNP.Outside.L_meta_150010 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757448032089800704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_150010.circ, PEqualNP.Outside.L_meta_150010.fan, ?_⟩
  decide
