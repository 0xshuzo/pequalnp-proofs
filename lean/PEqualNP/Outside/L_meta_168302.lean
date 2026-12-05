import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168302_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [2, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168302_aux

theorem PEqualNP.Outside.L_meta_168302 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361377529628197088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168302_aux.C0, PEqualNP.Outside.L_meta_168302_aux.fan, by decide, by decide +kernel⟩
