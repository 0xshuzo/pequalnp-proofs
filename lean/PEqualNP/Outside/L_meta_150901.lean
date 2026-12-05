import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150901_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_150901_aux

theorem PEqualNP.Outside.L_meta_150901 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4991401282205189381 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_150901_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150901_aux.witness],
    by decide,
    by decide +kernel⟩
