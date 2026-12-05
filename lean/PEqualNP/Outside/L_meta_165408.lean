import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165408_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [5, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_165408_aux

theorem PEqualNP.Outside.L_meta_165408 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070286934271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_165408_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165408_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
