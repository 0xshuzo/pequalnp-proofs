import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150711_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150711_aux

theorem PEqualNP.Outside.L_meta_150711 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153113716451180543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_150711_aux.witness, PEqualNP.Outside.L_meta_150711_aux.basis, by decide, ?_⟩
  decide +kernel
