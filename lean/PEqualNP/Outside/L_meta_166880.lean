import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166880_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_166880_aux

theorem PEqualNP.Outside.L_meta_166880 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746750799263244800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166880_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166880_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
