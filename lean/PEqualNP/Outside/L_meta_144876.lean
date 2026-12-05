import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144876_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.not, [12]⟩], 13⟩
end PEqualNP.Outside.L_meta_144876_aux

open PEqualNP.Outside.L_meta_144876_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144876 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9851619892199423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
