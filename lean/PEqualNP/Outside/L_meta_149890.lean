import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149890_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [3, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149890_aux

theorem PEqualNP.Outside.L_meta_149890 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8430867146103336960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_149890_aux.C0, PEqualNP.Outside.L_meta_149890_aux.fan, by decide, by decide +kernel⟩
