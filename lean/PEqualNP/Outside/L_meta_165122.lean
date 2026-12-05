import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165122_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165122_aux

theorem PEqualNP.Outside.L_meta_165122 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746713415816577024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165122_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165122_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
