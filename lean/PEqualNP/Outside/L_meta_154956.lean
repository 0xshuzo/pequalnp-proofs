import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154956_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154956_aux

theorem PEqualNP.Outside.L_meta_154956 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919056697290391551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154956_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154956_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
