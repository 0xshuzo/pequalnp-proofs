import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144892_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_144892_aux

open PEqualNP.Outside.L_meta_144892_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144892 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086035219578880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
