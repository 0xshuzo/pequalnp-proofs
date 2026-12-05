import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166584_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166584_aux

theorem PEqualNP.Outside.L_meta_166584 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (262705969688064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166584_aux.C0, PEqualNP.Outside.L_meta_166584_aux.fan, by decide, by decide +kernel⟩
