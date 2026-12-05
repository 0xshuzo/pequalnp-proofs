import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165556_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 0]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165556_aux

theorem PEqualNP.Outside.L_meta_165556 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45223643405396650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_165556_aux.C0, PEqualNP.Outside.L_meta_165556_aux.fan, by decide, by decide +kernel⟩
