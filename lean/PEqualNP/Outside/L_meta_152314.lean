import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152314_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152314_aux

theorem PEqualNP.Outside.L_meta_152314 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12317626389983461360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152314_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152314_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
