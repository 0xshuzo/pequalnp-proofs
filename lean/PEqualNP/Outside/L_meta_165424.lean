import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165424_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_165424_aux

theorem PEqualNP.Outside.L_meta_165424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361394365900001328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165424_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165424_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
