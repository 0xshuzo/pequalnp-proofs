import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148590_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148590_aux

theorem PEqualNP.Outside.L_meta_148590 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281483566645247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148590_aux.C0, PEqualNP.Outside.L_meta_148590_aux.fan, by decide, by decide +kernel⟩
