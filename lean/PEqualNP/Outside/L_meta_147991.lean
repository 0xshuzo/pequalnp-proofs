import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147991_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147991_aux

theorem PEqualNP.Outside.L_meta_147991 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148926419360546815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_147991_aux.C0, PEqualNP.Outside.L_meta_147991_aux.fan, by decide, by decide +kernel⟩
