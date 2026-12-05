import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151033_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_151033_aux

open PEqualNP.Outside.L_meta_151033_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_151033 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681804458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
