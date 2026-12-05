import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154257_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154257_aux

theorem PEqualNP.Outside.L_meta_154257 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226332608986349568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154257_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154257_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
