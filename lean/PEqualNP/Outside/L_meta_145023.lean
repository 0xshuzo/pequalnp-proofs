import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145023_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_145023_aux

open PEqualNP.Outside.L_meta_145023_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145023 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56295854348697800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
