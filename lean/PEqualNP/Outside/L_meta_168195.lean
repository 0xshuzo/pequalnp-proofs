import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168195_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168195_aux

theorem PEqualNP.Outside.L_meta_168195 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294087625851098453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168195_aux.C0, PEqualNP.Outside.L_meta_168195_aux.fan, by decide, by decide +kernel⟩
