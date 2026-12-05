import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166213_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166213_aux

theorem PEqualNP.Outside.L_meta_166213 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12317609897309040880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166213_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166213_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
