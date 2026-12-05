import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154062
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 1]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [0, 7]⟩,
  ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.not, [9]⟩], 10⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h <;> subst h <;> simp

end PEqualNP.Outside.L_meta_154062

theorem PEqualNP.Outside.L_meta_154062 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13792484315430961 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_154062.C0, PEqualNP.Outside.L_meta_154062.fan, by decide +kernel, ?_⟩
  set_option maxRecDepth 16000 in
  decide +kernel
