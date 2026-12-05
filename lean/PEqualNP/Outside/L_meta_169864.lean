import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169864_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [5, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169864_aux

theorem PEqualNP.Outside.L_meta_169864 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071755531008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_169864_aux.C0, PEqualNP.Outside.L_meta_169864_aux.fan, by decide, by decide +kernel⟩
