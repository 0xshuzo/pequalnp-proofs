import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144864_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_144864_aux

open PEqualNP.Outside.L_meta_144864_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144864 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524617976256607027 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
