import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148086_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148086_aux

theorem PEqualNP.Outside.L_meta_148086 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445896337353910440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148086_aux.witness, PEqualNP.Outside.L_meta_148086_aux.basis, by decide, ?_⟩
  decide +kernel
