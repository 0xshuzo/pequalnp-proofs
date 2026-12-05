import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165723_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165723_aux

theorem PEqualNP.Outside.L_meta_165723 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6076856000499940607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165723_aux.C0, PEqualNP.Outside.L_meta_165723_aux.fan, by decide, by decide +kernel⟩
