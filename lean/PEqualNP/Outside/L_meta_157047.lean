import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157047_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157047_aux

theorem PEqualNP.Outside.L_meta_157047 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71846483527204863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_157047_aux.C0, PEqualNP.Outside.L_meta_157047_aux.fan, by decide, by decide +kernel⟩
