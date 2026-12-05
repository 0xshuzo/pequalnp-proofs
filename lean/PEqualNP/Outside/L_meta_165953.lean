import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165953_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165953_aux

theorem PEqualNP.Outside.L_meta_165953 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521403597061888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165953_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165953_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
