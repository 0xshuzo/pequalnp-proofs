import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167627_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167627_aux

theorem PEqualNP.Outside.L_meta_167627 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1374547177199632383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_167627_aux.C0, PEqualNP.Outside.L_meta_167627_aux.fan, by decide, by decide +kernel⟩
