import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165538_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165538_aux

theorem PEqualNP.Outside.L_meta_165538 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158791873932623103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165538_aux.C0, PEqualNP.Outside.L_meta_165538_aux.fan, by decide, by decide +kernel⟩
