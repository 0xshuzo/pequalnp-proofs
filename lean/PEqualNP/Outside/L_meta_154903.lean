import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154903_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154903_aux

theorem PEqualNP.Outside.L_meta_154903 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16557098991375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154903_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154903_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
