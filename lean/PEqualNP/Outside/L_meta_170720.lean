import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170720_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170720_aux

theorem PEqualNP.Outside.L_meta_170720 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157425105581637632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170720_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170720_aux.witness],
    by decide,
    by decide +kernel⟩
