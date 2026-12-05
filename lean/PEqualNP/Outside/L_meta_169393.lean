import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169393
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [7, 0]⟩,
  ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.or, [11, 6]⟩,
  ⟨GateOp.and, [12, 1]⟩], 13⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h <;> subst h <;> simp

end PEqualNP.Outside.L_meta_169393

theorem PEqualNP.Outside.L_meta_169393 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14469090115958114508 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_169393.C0, PEqualNP.Outside.L_meta_169393.fan, by decide +kernel, ?_⟩
  set_option maxRecDepth 16000 in
  decide +kernel
