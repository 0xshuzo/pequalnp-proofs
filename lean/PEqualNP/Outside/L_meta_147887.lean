import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147887_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147887_aux

theorem PEqualNP.Outside.L_meta_147887 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217245695059677135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_147887_aux.C0, PEqualNP.Outside.L_meta_147887_aux.fan, by decide, by decide +kernel⟩
