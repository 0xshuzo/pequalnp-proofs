import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154955_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154955_aux

theorem PEqualNP.Outside.L_meta_154955 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (50530055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154955_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154955_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
