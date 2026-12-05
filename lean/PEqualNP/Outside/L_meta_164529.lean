import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164529_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164529_aux

theorem PEqualNP.Outside.L_meta_164529 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814740791842 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_164529_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164529_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
