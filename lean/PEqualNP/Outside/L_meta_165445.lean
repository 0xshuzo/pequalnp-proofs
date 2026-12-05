import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165445_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_165445_aux

theorem PEqualNP.Outside.L_meta_165445 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (721149894206687744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165445_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165445_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
