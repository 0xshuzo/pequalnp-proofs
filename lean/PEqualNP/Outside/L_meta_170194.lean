import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170194_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170194_aux

theorem PEqualNP.Outside.L_meta_170194 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659487197549332616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170194_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170194_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
