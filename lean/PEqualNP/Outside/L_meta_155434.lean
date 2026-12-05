import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155434_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩
end PEqualNP.Outside.L_meta_155434_aux

open PEqualNP.Outside.L_meta_155434_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_155434 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700865045641215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
