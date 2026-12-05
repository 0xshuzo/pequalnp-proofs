import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167581_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [7, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_167581_aux

theorem PEqualNP.Outside.L_meta_167581 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516610624242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_167581_aux.witness,
   by simp [PEqualNP.Outside.L_meta_167581_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
