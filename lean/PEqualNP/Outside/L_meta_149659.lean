import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149659_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149659_aux

theorem PEqualNP.Outside.L_meta_149659 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374817325833549568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149659_aux.C0, PEqualNP.Outside.L_meta_149659_aux.fan, by decide, by decide +kernel⟩
