import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153830_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153830_aux

theorem PEqualNP.Outside.L_meta_153830 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148908828606136320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153830_aux.C0, PEqualNP.Outside.L_meta_153830_aux.fan, by decide, by decide +kernel⟩
