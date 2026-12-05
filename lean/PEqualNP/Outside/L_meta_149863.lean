import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149863
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [7, 0]⟩,
  ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.and, [10, 4]⟩], 11⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h <;> subst h <;> simp

end PEqualNP.Outside.L_meta_149863

theorem PEqualNP.Outside.L_meta_149863 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723071912746614784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_149863.C0, PEqualNP.Outside.L_meta_149863.fan, by decide +kernel, ?_⟩
  set_option maxRecDepth 16000 in
  decide +kernel
