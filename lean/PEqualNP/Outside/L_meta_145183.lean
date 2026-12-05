import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145183_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145183_aux

theorem PEqualNP.Outside.L_meta_145183 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (38280596832649216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_145183_aux.C0, PEqualNP.Outside.L_meta_145183_aux.fan, by decide, by decide +kernel⟩
