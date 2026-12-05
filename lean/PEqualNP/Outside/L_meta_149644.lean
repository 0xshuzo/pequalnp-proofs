import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149644_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149644_aux

theorem PEqualNP.Outside.L_meta_149644 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362397683145482419 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149644_aux.C0, PEqualNP.Outside.L_meta_149644_aux.fan, by decide, by decide +kernel⟩
