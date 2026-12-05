import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156321
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [3, 0]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [7, 2]⟩,
  ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.and, [9, 5]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [11, 3]⟩], 12⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h <;> subst h <;> simp

end PEqualNP.Outside.L_meta_156321

theorem PEqualNP.Outside.L_meta_156321 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18397484857551814400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_156321.C0, PEqualNP.Outside.L_meta_156321.fan, by decide +kernel, ?_⟩
  set_option maxRecDepth 16000 in
  decide +kernel
