import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167575_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [8, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_167575_aux

theorem PEqualNP.Outside.L_meta_167575 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682048587798973440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_167575_aux.witness,
   by simp [PEqualNP.Outside.L_meta_167575_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
