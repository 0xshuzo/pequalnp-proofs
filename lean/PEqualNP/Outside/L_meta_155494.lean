import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155494
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [5, 1]⟩, ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.or, [5, 7]⟩,
  ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.not, [10]⟩,
  ⟨GateOp.and, [12, 11]⟩], 13⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h <;> subst h <;> simp

end PEqualNP.Outside.L_meta_155494

theorem PEqualNP.Outside.L_meta_155494 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281471540788992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_155494.C0, PEqualNP.Outside.L_meta_155494.fan, by decide +kernel, ?_⟩
  set_option maxRecDepth 16000 in
  decide +kernel
