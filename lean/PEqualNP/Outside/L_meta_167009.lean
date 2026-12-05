import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167009_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [9, 8]⟩], 10⟩
end PEqualNP.Outside.L_meta_167009_aux

open PEqualNP.Outside.L_meta_167009_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_167009 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14468024912528850944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
