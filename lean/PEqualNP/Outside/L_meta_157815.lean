import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157815
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [2, 0]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.not, [7]⟩,
  ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [9, 5]⟩], 10⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h <;> subst h <;> simp

end PEqualNP.Outside.L_meta_157815

theorem PEqualNP.Outside.L_meta_157815 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463006754734080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_157815.C0, PEqualNP.Outside.L_meta_157815.fan, by decide +kernel, ?_⟩
  set_option maxRecDepth 16000 in
  decide +kernel
