import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152668_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152668_aux

theorem PEqualNP.Outside.L_meta_152668 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743708547873450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_152668_aux.C0, PEqualNP.Outside.L_meta_152668_aux.fan, by decide, by decide +kernel⟩
