import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170252_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_170252_aux

open PEqualNP.Outside.L_meta_170252_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170252 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7369240068546153676 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
