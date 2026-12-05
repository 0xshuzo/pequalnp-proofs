import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150892_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150892_aux

theorem PEqualNP.Outside.L_meta_150892 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15420255584301072576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_150892_aux.C0, PEqualNP.Outside.L_meta_150892_aux.fan, by decide, by decide +kernel⟩
