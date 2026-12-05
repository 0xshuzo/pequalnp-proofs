import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154822_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154822_aux

theorem PEqualNP.Outside.L_meta_154822 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442517486586887152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_154822_aux.C0, PEqualNP.Outside.L_meta_154822_aux.fan, by decide, by decide +kernel⟩
