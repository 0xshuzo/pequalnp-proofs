import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165126_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165126_aux

theorem PEqualNP.Outside.L_meta_165126 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93825003378175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165126_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165126_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
