import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147465_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [1, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147465_aux

theorem PEqualNP.Outside.L_meta_147465 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987741293197385215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_147465_aux.witness, PEqualNP.Outside.L_meta_147465_aux.basis, by decide, ?_⟩
  decide +kernel
