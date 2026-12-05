import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171002_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [2, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171002_aux

theorem PEqualNP.Outside.L_meta_171002 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889242816166527168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_171002_aux.C0, PEqualNP.Outside.L_meta_171002_aux.fan, by decide, by decide +kernel⟩
