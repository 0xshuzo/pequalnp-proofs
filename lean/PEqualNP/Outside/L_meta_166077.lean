import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166077_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 0]⟩], 10⟩
end PEqualNP.Outside.L_meta_166077_aux

open PEqualNP.Outside.L_meta_166077_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11577242446798561280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
