import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152155_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152155_aux

theorem PEqualNP.Outside.L_meta_152155 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432332555492524032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152155_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152155_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
