import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170446_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [11, 9]⟩], 12⟩
end PEqualNP.Outside.L_meta_170446_aux

open PEqualNP.Outside.L_meta_170446_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170446 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15047600388135178451 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
