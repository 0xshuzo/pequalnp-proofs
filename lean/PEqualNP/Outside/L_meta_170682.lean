import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170682_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [3, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170682_aux

theorem PEqualNP.Outside.L_meta_170682 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374945968694009856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_170682_aux.C0, PEqualNP.Outside.L_meta_170682_aux.fan, by decide, by decide +kernel⟩
