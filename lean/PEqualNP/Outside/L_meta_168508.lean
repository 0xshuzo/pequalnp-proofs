import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168508_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168508_aux

theorem PEqualNP.Outside.L_meta_168508 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289369521737695232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_168508_aux.witness,
   by simp [PEqualNP.Outside.L_meta_168508_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
