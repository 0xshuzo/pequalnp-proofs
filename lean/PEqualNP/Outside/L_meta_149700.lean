import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149700_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149700_aux

theorem PEqualNP.Outside.L_meta_149700 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408462892752437247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149700_aux.C0, PEqualNP.Outside.L_meta_149700_aux.fan, by decide, by decide +kernel⟩
