import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167473_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_167473_aux

theorem PEqualNP.Outside.L_meta_167473 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814691430640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_167473_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167473_aux.witness],
    by decide,
    by decide +kernel⟩
