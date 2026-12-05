import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143470_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143470_aux

theorem PEqualNP.Outside.L_meta_143470 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4223220727100415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_143470_aux.C0, PEqualNP.Outside.L_meta_143470_aux.fan, by decide, by decide +kernel⟩
