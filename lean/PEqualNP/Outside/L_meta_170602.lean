import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170602
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [7, 0]⟩,
  ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.not, [10]⟩], 11⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h <;> subst h <;> simp

end PEqualNP.Outside.L_meta_170602

theorem PEqualNP.Outside.L_meta_170602 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_170602.C0, PEqualNP.Outside.L_meta_170602.fan, by decide +kernel, ?_⟩
  set_option maxRecDepth 16000 in
  decide +kernel
