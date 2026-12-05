import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155278_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155278_aux

theorem PEqualNP.Outside.L_meta_155278 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71988049944232128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_155278_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155278_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
