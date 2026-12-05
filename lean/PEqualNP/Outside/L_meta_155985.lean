import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155985_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [11, 1]⟩, ⟨.not, [12]⟩], 13⟩
end PEqualNP.Outside.L_meta_155985_aux

open PEqualNP.Outside.L_meta_155985_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_155985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9626443346752307 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
