import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166327_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166327_aux

theorem PEqualNP.Outside.L_meta_166327 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229719157148809468 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166327_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166327_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
