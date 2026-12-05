import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144872_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_144872_aux

open PEqualNP.Outside.L_meta_144872_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144872 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744060821307340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
