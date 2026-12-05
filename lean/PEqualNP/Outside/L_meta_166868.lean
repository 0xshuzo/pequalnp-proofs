import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166868_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [4, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_166868_aux

theorem PEqualNP.Outside.L_meta_166868 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086174632838103040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166868_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166868_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
