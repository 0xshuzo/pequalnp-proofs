import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143401_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 1]⟩], 9⟩
end PEqualNP.Outside.L_meta_143401_aux

open PEqualNP.Outside.L_meta_143401_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_143401 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229670572475600076 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
