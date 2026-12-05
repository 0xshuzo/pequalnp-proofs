import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165757_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_165757_aux

open PEqualNP.Outside.L_meta_165757_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_165757 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472275316744962240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
