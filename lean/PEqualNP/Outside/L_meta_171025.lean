import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171025_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [6, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_171025_aux

theorem PEqualNP.Outside.L_meta_171025 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297903419108158976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_171025_aux.witness,
   by simp [PEqualNP.Outside.L_meta_171025_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
