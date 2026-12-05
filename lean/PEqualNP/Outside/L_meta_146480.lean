import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146480_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [4]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146480_aux

theorem PEqualNP.Outside.L_meta_146480 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6845752908563152895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_146480_aux.witness, PEqualNP.Outside.L_meta_146480_aux.basis, by decide, ?_⟩
  decide +kernel
