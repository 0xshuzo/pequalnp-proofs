import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167583_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [2, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167583_aux

theorem PEqualNP.Outside.L_meta_167583 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481222287600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_167583_aux.C0, PEqualNP.Outside.L_meta_167583_aux.fan, by decide, by decide +kernel⟩
