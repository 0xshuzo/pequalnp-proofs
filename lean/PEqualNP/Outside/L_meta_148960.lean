import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148960_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_148960_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_148960 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9007336693694464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_148960_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148960_aux.wit], by decide, by decide +kernel⟩
