import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163931_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_163931_aux

theorem PEqualNP.Outside.L_meta_163931 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6184944040874606591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_163931_aux.witness,
   by simp [PEqualNP.Outside.L_meta_163931_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
