import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155279_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155279_aux

theorem PEqualNP.Outside.L_meta_155279 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446479160075357184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_155279_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155279_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
