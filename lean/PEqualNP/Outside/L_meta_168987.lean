import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168987_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [5, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168987_aux

theorem PEqualNP.Outside.L_meta_168987 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073537910212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_168987_aux.witness,
   by simp [PEqualNP.Outside.L_meta_168987_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
