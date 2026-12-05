import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169345_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.not, [4]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169345_aux

theorem PEqualNP.Outside.L_meta_169345 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216923618922908879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_169345_aux.C0, PEqualNP.Outside.L_meta_169345_aux.fan, by decide, by decide +kernel⟩
