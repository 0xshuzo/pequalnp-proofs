import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168980_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [2, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168980_aux

theorem PEqualNP.Outside.L_meta_168980 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229724659001916927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_168980_aux.witness,
   by simp [PEqualNP.Outside.L_meta_168980_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
