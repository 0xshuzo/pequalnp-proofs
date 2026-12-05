import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167624
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.not, [5]⟩,
  ⟨GateOp.and, [8, 7]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.or, [6, 10]⟩], 11⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h <;> subst h <;> simp

end PEqualNP.Outside.L_meta_167624

theorem PEqualNP.Outside.L_meta_167624 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348817032557491 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_167624.C0, PEqualNP.Outside.L_meta_167624.fan, by decide +kernel, ?_⟩
  set_option maxRecDepth 16000 in
  decide +kernel
