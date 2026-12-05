import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165414_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_165414_aux

theorem PEqualNP.Outside.L_meta_165414 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17164324511646215731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165414_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165414_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
