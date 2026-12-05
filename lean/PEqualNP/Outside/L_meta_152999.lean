import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152999_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [11, 12]⟩], 12⟩

end PEqualNP.Outside.L_meta_152999_aux

theorem PEqualNP.Outside.L_meta_152999 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149969067646386176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_152999_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152999_aux.witness],
    by decide,
    by decide +kernel⟩
