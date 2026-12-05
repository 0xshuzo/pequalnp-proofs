import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170276_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170276_aux

theorem PEqualNP.Outside.L_meta_170276 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14126731555385392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170276_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170276_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
