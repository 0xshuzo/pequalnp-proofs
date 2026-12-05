import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167005
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [1, 4]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.and, [2, 0]⟩,
  ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [6, 9]⟩], 10⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h <;> subst h <;> simp

end PEqualNP.Outside.L_meta_167005

theorem PEqualNP.Outside.L_meta_167005 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9280792934264602624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_167005.C0, PEqualNP.Outside.L_meta_167005.fan, by decide +kernel, ?_⟩
  set_option maxRecDepth 16000 in
  decide +kernel
