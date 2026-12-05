import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143041_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143041_aux

theorem PEqualNP.Outside.L_meta_143041 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708437452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_143041_aux.C0, PEqualNP.Outside.L_meta_143041_aux.fan, by decide, by decide +kernel⟩
