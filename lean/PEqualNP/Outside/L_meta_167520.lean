import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167520_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167520_aux

theorem PEqualNP.Outside.L_meta_167520 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297827037420888064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167520_aux.C0, PEqualNP.Outside.L_meta_167520_aux.fan, by decide, by decide +kernel⟩
