import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152461_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩], 11⟩
end PEqualNP.Outside.L_meta_152461_aux

open PEqualNP.Outside.L_meta_152461_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_152461 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4593600973070385087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
