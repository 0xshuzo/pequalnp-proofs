import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154059_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [8, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154059_aux

theorem PEqualNP.Outside.L_meta_154059 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973485456805968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_154059_aux.witness, PEqualNP.Outside.L_meta_154059_aux.basis, by decide, ?_⟩
  decide +kernel
