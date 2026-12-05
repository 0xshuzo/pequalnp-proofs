import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145739_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145739_aux

theorem PEqualNP.Outside.L_meta_145739 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445617881744670651 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_145739_aux.C0, PEqualNP.Outside.L_meta_145739_aux.fan, by decide, by decide +kernel⟩
