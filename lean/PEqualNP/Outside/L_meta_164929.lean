import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164929_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [3, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164929_aux

theorem PEqualNP.Outside.L_meta_164929 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374873399584401920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_164929_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164929_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
