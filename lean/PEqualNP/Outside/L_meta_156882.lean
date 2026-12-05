import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156882_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156882_aux

theorem PEqualNP.Outside.L_meta_156882 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (240664778749990743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_156882_aux.C0, PEqualNP.Outside.L_meta_156882_aux.fan, by decide, by decide +kernel⟩
