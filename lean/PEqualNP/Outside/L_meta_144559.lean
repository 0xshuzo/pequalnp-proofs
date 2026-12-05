import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144559_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [1, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_144559_aux

open PEqualNP.Outside.L_meta_144559_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144559 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973571339666640844 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
