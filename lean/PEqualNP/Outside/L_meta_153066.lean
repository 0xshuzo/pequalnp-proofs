import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153066_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_153066_aux

open PEqualNP.Outside.L_meta_153066_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153066 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5497994425093901516 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
