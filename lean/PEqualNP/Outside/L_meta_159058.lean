import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159058_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_159058_aux

open PEqualNP.Outside.L_meta_159058_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_159058 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709547770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
