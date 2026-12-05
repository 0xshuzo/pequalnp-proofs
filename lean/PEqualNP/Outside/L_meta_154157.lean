import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154157_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 2]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154157_aux

theorem PEqualNP.Outside.L_meta_154157 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157443041365086288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_154157_aux.C0, PEqualNP.Outside.L_meta_154157_aux.fan, by decide, by decide +kernel⟩
