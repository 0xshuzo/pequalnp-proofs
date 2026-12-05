import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171073_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_171073_aux

theorem PEqualNP.Outside.L_meta_171073 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770589347541232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_171073_aux.witness,
   by simp [PEqualNP.Outside.L_meta_171073_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
