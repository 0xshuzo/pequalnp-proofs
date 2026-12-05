import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148042_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148042_aux

theorem PEqualNP.Outside.L_meta_148042 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659618548496203775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_148042_aux.C0, PEqualNP.Outside.L_meta_148042_aux.fan, by decide, by decide +kernel⟩
