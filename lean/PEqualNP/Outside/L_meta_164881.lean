import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164881_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164881_aux

theorem PEqualNP.Outside.L_meta_164881 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428940785723424768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_164881_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164881_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
