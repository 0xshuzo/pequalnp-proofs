import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169566_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩
end PEqualNP.Outside.L_meta_169566_aux

open PEqualNP.Outside.L_meta_169566_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_169566 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2341626061634084991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
