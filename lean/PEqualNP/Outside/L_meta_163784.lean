import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163784_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [5, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_163784_aux

theorem PEqualNP.Outside.L_meta_163784 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073659154432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_163784_aux.witness,
   by simp [PEqualNP.Outside.L_meta_163784_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
