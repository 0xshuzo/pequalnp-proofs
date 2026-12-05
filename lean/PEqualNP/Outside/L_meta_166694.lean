import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166694_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_166694_aux

theorem PEqualNP.Outside.L_meta_166694 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197839232677183488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_166694_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166694_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
