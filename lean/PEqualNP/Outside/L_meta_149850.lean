import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149850_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149850_aux

theorem PEqualNP.Outside.L_meta_149850 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398855214117770581 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_149850_aux.C0, PEqualNP.Outside.L_meta_149850_aux.fan, by decide, by decide +kernel⟩
