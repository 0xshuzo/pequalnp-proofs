import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155291_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [4, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155291_aux

theorem PEqualNP.Outside.L_meta_155291 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727241732665392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155291_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155291_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
