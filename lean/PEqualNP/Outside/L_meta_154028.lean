import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154028_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_154028_aux

open PEqualNP.Outside.L_meta_154028_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_154028 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967130002030399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
