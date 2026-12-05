import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171045_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_171045_aux

theorem PEqualNP.Outside.L_meta_171045 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574436484545028256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_171045_aux.witness,
   by simp [PEqualNP.Outside.L_meta_171045_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
