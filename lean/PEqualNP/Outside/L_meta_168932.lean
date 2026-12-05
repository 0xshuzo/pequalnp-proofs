import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168932_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [5, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168932_aux

theorem PEqualNP.Outside.L_meta_168932 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (792364149773434880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_168932_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168932_aux.witness],
    by decide,
    by decide +kernel⟩
