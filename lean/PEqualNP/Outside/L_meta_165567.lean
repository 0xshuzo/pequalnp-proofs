import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165567_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_165567_aux

theorem PEqualNP.Outside.L_meta_165567 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281389077430252 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165567_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165567_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
