import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148162_aux

theorem PEqualNP.Outside.L_meta_148162 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521678474955968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_148162_aux.witness, PEqualNP.Outside.L_meta_148162_aux.basis, by decide, ?_⟩
  decide +kernel
