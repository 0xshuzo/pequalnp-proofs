import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165112_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165112_aux

theorem PEqualNP.Outside.L_meta_165112 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16140844769822624972 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165112_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165112_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
