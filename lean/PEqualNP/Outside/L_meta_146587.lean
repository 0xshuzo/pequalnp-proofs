import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146587_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146587_aux

theorem PEqualNP.Outside.L_meta_146587 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611456143187771392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_146587_aux.witness, PEqualNP.Outside.L_meta_146587_aux.basis, by decide, ?_⟩
  decide +kernel
