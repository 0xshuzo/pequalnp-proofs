import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151674_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [5, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151674_aux

theorem PEqualNP.Outside.L_meta_151674 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072278966323 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_151674_aux.witness,
   by simp [PEqualNP.Outside.L_meta_151674_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
