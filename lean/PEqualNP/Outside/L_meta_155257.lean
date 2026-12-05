import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155257_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [3, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155257_aux

theorem PEqualNP.Outside.L_meta_155257 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442803381085011957 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_155257_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155257_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
