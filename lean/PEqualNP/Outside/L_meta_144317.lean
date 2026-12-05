import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144317_aux

def witC : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_144317_aux

theorem PEqualNP.Outside.L_meta_144317 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259612764739993600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_144317_aux.witC,
   by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144317_aux.witC],
   by decide,
   by decide +kernel⟩
