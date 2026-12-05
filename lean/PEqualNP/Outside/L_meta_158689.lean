import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158689_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158689_aux

theorem PEqualNP.Outside.L_meta_158689 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93824424048639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_158689_aux.C0, PEqualNP.Outside.L_meta_158689_aux.fan, by decide, by decide +kernel⟩
