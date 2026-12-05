import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147415_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147415_aux

theorem PEqualNP.Outside.L_meta_147415 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646686981897532415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_147415_aux.C0, PEqualNP.Outside.L_meta_147415_aux.fan, by decide, by decide +kernel⟩
