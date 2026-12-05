import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140619_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_140619_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_140619 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740757994799104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 :=
  ⟨PEqualNP.Outside.L_meta_140619_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140619_aux.wit], by decide, by decide +kernel⟩
