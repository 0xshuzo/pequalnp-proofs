import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147395_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147395_aux

theorem PEqualNP.Outside.L_meta_147395 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2483491614601716479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_147395_aux.witness, PEqualNP.Outside.L_meta_147395_aux.basis, by decide, ?_⟩
  decide +kernel
