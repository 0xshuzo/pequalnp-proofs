import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165267_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165267_aux

theorem PEqualNP.Outside.L_meta_165267 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738254665057619080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_165267_aux.C0, PEqualNP.Outside.L_meta_165267_aux.fan, by decide, by decide +kernel⟩
