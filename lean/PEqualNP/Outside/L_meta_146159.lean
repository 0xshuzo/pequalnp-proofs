import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146159_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146159_aux

theorem PEqualNP.Outside.L_meta_146159 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149102295408050165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_146159_aux.C0, PEqualNP.Outside.L_meta_146159_aux.fan, by decide, by decide +kernel⟩
