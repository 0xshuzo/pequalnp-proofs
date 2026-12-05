import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156819
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [1, 4]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.not, [0]⟩,
  ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [1, 11]⟩,
  ⟨GateOp.or, [12, 0]⟩], 13⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h <;> subst h <;> simp

end PEqualNP.Outside.L_meta_156819

theorem PEqualNP.Outside.L_meta_156819 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12298955574437915374 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_156819.C0, PEqualNP.Outside.L_meta_156819.fan, by decide +kernel, ?_⟩
  set_option maxRecDepth 16000 in
  decide +kernel
