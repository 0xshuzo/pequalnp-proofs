import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154830_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 0]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154830_aux

theorem PEqualNP.Outside.L_meta_154830 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6193951374716130815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_154830_aux.C0, PEqualNP.Outside.L_meta_154830_aux.fan, by decide, by decide +kernel⟩
