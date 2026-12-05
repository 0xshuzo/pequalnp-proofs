import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171029_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_171029_aux

theorem PEqualNP.Outside.L_meta_171029 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131696283860585676 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_171029_aux.witness,
   by simp [PEqualNP.Outside.L_meta_171029_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
