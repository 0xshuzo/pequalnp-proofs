import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149893_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [1]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [7, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_149893_aux

theorem PEqualNP.Outside.L_meta_149893 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608476151359419187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_149893_aux.witness,
   by simp [PEqualNP.Outside.L_meta_149893_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
