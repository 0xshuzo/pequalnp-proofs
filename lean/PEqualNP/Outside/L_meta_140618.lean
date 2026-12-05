import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140618_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩], 9⟩
end PEqualNP.Outside.L_meta_140618_aux

open PEqualNP.Outside.L_meta_140618_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_140618 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (64424574975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
