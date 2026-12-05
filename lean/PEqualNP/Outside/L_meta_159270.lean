import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159270_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159270_aux

theorem PEqualNP.Outside.L_meta_159270 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280375468490547 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_159270_aux.C0, PEqualNP.Outside.L_meta_159270_aux.fan, by decide, by decide +kernel⟩
