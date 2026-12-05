import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155926_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_155926_aux

theorem PEqualNP.Outside.L_meta_155926 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18401707389977948240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_155926_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155926_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
