import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152404_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152404_aux

theorem PEqualNP.Outside.L_meta_152404 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1220494121995599872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_152404_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152404_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
