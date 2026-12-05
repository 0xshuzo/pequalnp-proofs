import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155374_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155374_aux

theorem PEqualNP.Outside.L_meta_155374 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259542604310180080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155374_aux.C0, PEqualNP.Outside.L_meta_155374_aux.fan, by decide, by decide +kernel⟩
