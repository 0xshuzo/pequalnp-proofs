import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155334_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [1, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155334_aux

theorem PEqualNP.Outside.L_meta_155334 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699757983252875264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155334_aux.C0, PEqualNP.Outside.L_meta_155334_aux.fan, by decide, by decide +kernel⟩
