import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155647_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_155647_aux

open PEqualNP.Outside.L_meta_155647_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_155647 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (22782911719710880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
