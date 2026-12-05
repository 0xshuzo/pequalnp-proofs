import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165824
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [0, 2]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [7, 6]⟩,
  ⟨GateOp.not, [5]⟩, ⟨GateOp.and, [9, 8]⟩], 10⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h <;> subst h <;> simp

end PEqualNP.Outside.L_meta_165824

theorem PEqualNP.Outside.L_meta_165824 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4288716960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_165824.C0, PEqualNP.Outside.L_meta_165824.fan, by decide +kernel, ?_⟩
  set_option maxRecDepth 16000 in
  decide +kernel
