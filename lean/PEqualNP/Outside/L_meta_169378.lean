import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169378_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [9, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_169378_aux

open PEqualNP.Outside.L_meta_169378_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_169378 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12316968950749331456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
