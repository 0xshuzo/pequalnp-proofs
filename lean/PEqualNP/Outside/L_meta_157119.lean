import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157119_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 1]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157119_aux

theorem PEqualNP.Outside.L_meta_157119 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10091594850479671296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_157119_aux.C0, PEqualNP.Outside.L_meta_157119_aux.fan, by decide, by decide +kernel⟩
