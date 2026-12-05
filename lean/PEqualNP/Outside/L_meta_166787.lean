import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166787_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166787_aux

theorem PEqualNP.Outside.L_meta_166787 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289301308296130479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_166787_aux.C0, PEqualNP.Outside.L_meta_166787_aux.fan, by decide, by decide +kernel⟩
