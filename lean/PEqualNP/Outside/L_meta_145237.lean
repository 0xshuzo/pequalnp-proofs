import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145237_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [5, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145237_aux

theorem PEqualNP.Outside.L_meta_145237 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294087482685521920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_145237_aux.C0, PEqualNP.Outside.L_meta_145237_aux.fan, by decide, by decide +kernel⟩
