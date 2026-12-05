import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159507_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159507_aux

theorem PEqualNP.Outside.L_meta_159507 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072020291429657836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159507_aux.witness, PEqualNP.Outside.L_meta_159507_aux.basis, by decide, ?_⟩
  decide +kernel
