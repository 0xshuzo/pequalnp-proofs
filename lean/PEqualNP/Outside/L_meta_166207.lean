import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166207_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_166207_aux

theorem PEqualNP.Outside.L_meta_166207 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216193741604524816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_166207_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166207_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
