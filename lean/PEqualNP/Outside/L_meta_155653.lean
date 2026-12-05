import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155653_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [7, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155653_aux

theorem PEqualNP.Outside.L_meta_155653 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221671515704000512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155653_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155653_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
