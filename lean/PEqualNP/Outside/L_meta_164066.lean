import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164066_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_164066_aux

theorem PEqualNP.Outside.L_meta_164066 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17822986007525979991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_164066_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164066_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
