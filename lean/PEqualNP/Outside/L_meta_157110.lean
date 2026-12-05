import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157110_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157110_aux

theorem PEqualNP.Outside.L_meta_157110 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2242792611196698623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_157110_aux.C0, PEqualNP.Outside.L_meta_157110_aux.fan, by decide, by decide +kernel⟩
