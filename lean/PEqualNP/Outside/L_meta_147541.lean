import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147541_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_147541_aux

open PEqualNP.Outside.L_meta_147541_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_147541 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446612501681375317 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
