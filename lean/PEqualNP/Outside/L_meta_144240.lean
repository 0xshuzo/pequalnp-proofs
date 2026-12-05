import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144240_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144240_aux

theorem PEqualNP.Outside.L_meta_144240 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410996206189739776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_144240_aux.C0, PEqualNP.Outside.L_meta_144240_aux.fan, by decide, by decide +kernel⟩
