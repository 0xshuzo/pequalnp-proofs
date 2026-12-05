import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166701_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [3, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_166701_aux

theorem PEqualNP.Outside.L_meta_166701 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700029561484148480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166701_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166701_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
