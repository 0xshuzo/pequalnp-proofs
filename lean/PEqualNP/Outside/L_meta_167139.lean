import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167139_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167139_aux

theorem PEqualNP.Outside.L_meta_167139 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641274171506880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_167139_aux.C0, PEqualNP.Outside.L_meta_167139_aux.fan, by decide, by decide +kernel⟩
