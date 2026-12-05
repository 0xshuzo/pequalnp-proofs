import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171009_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩
end PEqualNP.Outside.L_meta_171009_aux

open PEqualNP.Outside.L_meta_171009_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_171009 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (219043332113 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
