import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159093_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159093_aux

theorem PEqualNP.Outside.L_meta_159093 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17678305661849829215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159093_aux.witness, PEqualNP.Outside.L_meta_159093_aux.basis, by decide, ?_⟩
  decide +kernel
