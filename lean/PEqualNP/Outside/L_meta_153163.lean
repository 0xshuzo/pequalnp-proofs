import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153163_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [5, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153163_aux

theorem PEqualNP.Outside.L_meta_153163 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070253457920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153163_aux.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153163_aux.witness],
    by decide,
    by decide +kernel⟩
