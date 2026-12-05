import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164822_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [0]⟩, ⟨.not, [1]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [7, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_164822_aux

theorem PEqualNP.Outside.L_meta_164822 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691169128721 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_164822_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164822_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
