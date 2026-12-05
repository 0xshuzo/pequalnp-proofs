import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167752_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [3, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_167752_aux

theorem PEqualNP.Outside.L_meta_167752 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378344559136472832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_167752_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167752_aux.witness],
    by decide,
    by decide +kernel⟩
