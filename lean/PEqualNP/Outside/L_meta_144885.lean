import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144885_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [9]⟩], 10⟩
end PEqualNP.Outside.L_meta_144885_aux

open PEqualNP.Outside.L_meta_144885_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144885 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6187195872193631709 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
