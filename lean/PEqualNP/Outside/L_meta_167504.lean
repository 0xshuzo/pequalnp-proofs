import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167504_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_167504_aux

theorem PEqualNP.Outside.L_meta_167504 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446558631338270559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_167504_aux.witness,
   by simp [PEqualNP.Outside.L_meta_167504_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
