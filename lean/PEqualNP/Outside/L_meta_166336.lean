import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166336_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166336_aux

theorem PEqualNP.Outside.L_meta_166336 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (61600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166336_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166336_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
