import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170759_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170759_aux

theorem PEqualNP.Outside.L_meta_170759 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578666414946383863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_170759_aux.C0, PEqualNP.Outside.L_meta_170759_aux.fan, by decide, by decide +kernel⟩
