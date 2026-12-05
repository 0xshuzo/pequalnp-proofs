import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155907_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_155907_aux

theorem PEqualNP.Outside.L_meta_155907 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838262956222613512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_155907_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155907_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
