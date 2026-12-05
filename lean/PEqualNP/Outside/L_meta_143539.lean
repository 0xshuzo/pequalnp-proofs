import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143539_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143539_aux

theorem PEqualNP.Outside.L_meta_143539 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57646076085980364 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_143539_aux.C0, PEqualNP.Outside.L_meta_143539_aux.fan, by decide, by decide +kernel⟩
