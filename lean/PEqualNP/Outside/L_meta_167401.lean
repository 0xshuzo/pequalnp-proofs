import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167401_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167401_aux

theorem PEqualNP.Outside.L_meta_167401 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56225411301290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_167401_aux.C0, PEqualNP.Outside.L_meta_167401_aux.fan, by decide, by decide +kernel⟩
