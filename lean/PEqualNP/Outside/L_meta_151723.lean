import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151723_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151723_aux

theorem PEqualNP.Outside.L_meta_151723 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9836011119758540800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_151723_aux.C0, PEqualNP.Outside.L_meta_151723_aux.fan, by decide, by decide +kernel⟩
