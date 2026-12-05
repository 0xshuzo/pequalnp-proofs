import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164705_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_164705_aux

theorem PEqualNP.Outside.L_meta_164705 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321579198710745855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_164705_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164705_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
