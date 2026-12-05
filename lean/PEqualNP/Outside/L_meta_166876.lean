import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166876_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_166876_aux

theorem PEqualNP.Outside.L_meta_166876 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259588483150807168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166876_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166876_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
