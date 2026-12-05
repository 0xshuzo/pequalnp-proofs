import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151453
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [0, 3]⟩, ⟨GateOp.and, [5, 2]⟩, ⟨GateOp.not, [7]⟩,
  ⟨GateOp.and, [3, 1]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [9, 8]⟩, ⟨GateOp.or, [6, 11]⟩,
  ⟨GateOp.and, [12, 10]⟩], 13⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h <;> subst h <;> simp

end PEqualNP.Outside.L_meta_151453

theorem PEqualNP.Outside.L_meta_151453 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (288234775339090944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_151453.C0, PEqualNP.Outside.L_meta_151453.fan, by decide +kernel, ?_⟩
  set_option maxRecDepth 16000 in
  decide +kernel
