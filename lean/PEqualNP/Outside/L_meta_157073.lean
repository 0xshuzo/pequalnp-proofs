import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157073_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157073_aux

theorem PEqualNP.Outside.L_meta_157073 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297923206033637358 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157073_aux.C0, PEqualNP.Outside.L_meta_157073_aux.fan, by decide, by decide +kernel⟩
