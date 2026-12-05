import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169348_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169348_aux

theorem PEqualNP.Outside.L_meta_169348 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961134687472844 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169348_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169348_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
