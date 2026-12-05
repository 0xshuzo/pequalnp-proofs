import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148379_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_148379_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_148379 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (570468864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_148379_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148379_aux.wit], by decide, by decide +kernel⟩
