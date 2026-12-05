import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152819_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152819_aux

theorem PEqualNP.Outside.L_meta_152819 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582039750980663295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_152819_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152819_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
