import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158898_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158898_aux

theorem PEqualNP.Outside.L_meta_158898 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740629145767133 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158898_aux.C0, PEqualNP.Outside.L_meta_158898_aux.fan, by decide, by decide +kernel⟩
