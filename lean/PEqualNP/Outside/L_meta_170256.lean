import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170256_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [2, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170256_aux

theorem PEqualNP.Outside.L_meta_170256 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376567555522752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170256_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170256_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
