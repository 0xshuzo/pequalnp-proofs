import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155391_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155391_aux

theorem PEqualNP.Outside.L_meta_155391 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433514547936559040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_155391_aux.C0, PEqualNP.Outside.L_meta_155391_aux.fan, by decide, by decide +kernel⟩
