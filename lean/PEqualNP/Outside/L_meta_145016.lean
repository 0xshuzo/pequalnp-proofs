import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145016_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [4, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_145016_aux

open PEqualNP.Outside.L_meta_145016_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145016 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398611856970219520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
