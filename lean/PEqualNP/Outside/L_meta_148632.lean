import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148632_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148632_aux

theorem PEqualNP.Outside.L_meta_148632 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (251660800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148632_aux.C0, PEqualNP.Outside.L_meta_148632_aux.fan, by decide, by decide +kernel⟩
