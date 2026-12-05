import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170203_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [11, 8]⟩], 12⟩
end PEqualNP.Outside.L_meta_170203_aux

open PEqualNP.Outside.L_meta_170203_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170203 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17158901638690286080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
