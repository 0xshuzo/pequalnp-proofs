import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171341_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171341_aux

theorem PEqualNP.Outside.L_meta_171341 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17435111969109964277 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_171341_aux.witness, PEqualNP.Outside.L_meta_171341_aux.basis, by decide, ?_⟩
  decide +kernel
