import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167330_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 1]⟩], 10⟩
end PEqualNP.Outside.L_meta_167330_aux

open PEqualNP.Outside.L_meta_167330_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_167330 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779571944652 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
