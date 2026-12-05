import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156133_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156133_aux

theorem PEqualNP.Outside.L_meta_156133 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700859895416068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_156133_aux.C0, PEqualNP.Outside.L_meta_156133_aux.fan, by decide, by decide +kernel⟩
