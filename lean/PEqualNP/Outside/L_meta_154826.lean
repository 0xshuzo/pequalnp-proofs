import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154826_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 4]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154826_aux

theorem PEqualNP.Outside.L_meta_154826 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365598691401859072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_154826_aux.C0, PEqualNP.Outside.L_meta_154826_aux.fan, by decide, by decide +kernel⟩
