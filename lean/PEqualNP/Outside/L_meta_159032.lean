import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159032_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159032_aux

theorem PEqualNP.Outside.L_meta_159032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361657973807578880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_159032_aux.C0, PEqualNP.Outside.L_meta_159032_aux.fan, by decide, by decide +kernel⟩
