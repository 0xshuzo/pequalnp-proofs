import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146453_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 7]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146453_aux

theorem PEqualNP.Outside.L_meta_146453 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082217420338012320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_146453_aux.C0, PEqualNP.Outside.L_meta_146453_aux.fan, by decide, by decide +kernel⟩
