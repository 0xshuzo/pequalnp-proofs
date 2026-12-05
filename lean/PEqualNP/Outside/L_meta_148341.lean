import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148341_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148341_aux

theorem PEqualNP.Outside.L_meta_148341 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361976816007643135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148341_aux.C0, PEqualNP.Outside.L_meta_148341_aux.fan, by decide, by decide +kernel⟩
