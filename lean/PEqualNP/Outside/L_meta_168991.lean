import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168991_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168991_aux

theorem PEqualNP.Outside.L_meta_168991 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4043243775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_168991_aux.witness,
   by simp [PEqualNP.Outside.L_meta_168991_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
