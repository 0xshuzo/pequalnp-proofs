import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159013_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [12, 10]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159013_aux

theorem PEqualNP.Outside.L_meta_159013 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17803287986126847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159013_aux.witness, PEqualNP.Outside.L_meta_159013_aux.basis, by decide, ?_⟩
  decide +kernel
