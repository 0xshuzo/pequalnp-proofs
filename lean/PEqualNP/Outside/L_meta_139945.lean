import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139945_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_139945_aux

open PEqualNP.Outside.L_meta_139945_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_139945 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674937300212514816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
