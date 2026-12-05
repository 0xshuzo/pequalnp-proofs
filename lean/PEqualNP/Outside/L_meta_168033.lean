import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168033_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_168033_aux

open PEqualNP.Outside.L_meta_168033_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_168033 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919307674849698884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
