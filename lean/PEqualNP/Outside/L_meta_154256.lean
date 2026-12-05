import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154256_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154256_aux

theorem PEqualNP.Outside.L_meta_154256 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1501198528370005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154256_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154256_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
