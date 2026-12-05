import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153219_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_153219_aux

theorem PEqualNP.Outside.L_meta_153219 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370463250912440046 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_153219_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153219_aux.witness],
    by decide,
    by decide +kernel⟩
