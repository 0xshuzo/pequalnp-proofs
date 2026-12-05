import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144271_aux

def witC : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_144271_aux

theorem PEqualNP.Outside.L_meta_144271 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977906276641314 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_144271_aux.witC,
   by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144271_aux.witC],
   by decide,
   by decide +kernel⟩
