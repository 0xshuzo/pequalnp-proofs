import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167853_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167853_aux

theorem PEqualNP.Outside.L_meta_167853 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (90113375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_167853_aux.C0, PEqualNP.Outside.L_meta_167853_aux.fan, by decide, by decide +kernel⟩
