import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170431_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [12, 7]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170431_aux

theorem PEqualNP.Outside.L_meta_170431 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446509509439335082 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_170431_aux.C0, PEqualNP.Outside.L_meta_170431_aux.fan, by decide, by decide +kernel⟩
