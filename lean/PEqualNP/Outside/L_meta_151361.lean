import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151361_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151361_aux

theorem PEqualNP.Outside.L_meta_151361 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966855136710655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_151361_aux.C0, PEqualNP.Outside.L_meta_151361_aux.fan, by decide, by decide +kernel⟩
