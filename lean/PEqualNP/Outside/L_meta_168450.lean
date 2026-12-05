import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168450_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168450_aux

theorem PEqualNP.Outside.L_meta_168450 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755120571235327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_168450_aux.C0, PEqualNP.Outside.L_meta_168450_aux.fan, by decide, by decide +kernel⟩
