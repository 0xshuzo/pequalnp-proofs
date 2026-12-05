import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153885_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153885_aux

theorem PEqualNP.Outside.L_meta_153885 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863670298443775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_153885_aux.C0, PEqualNP.Outside.L_meta_153885_aux.fan, by decide, by decide +kernel⟩
