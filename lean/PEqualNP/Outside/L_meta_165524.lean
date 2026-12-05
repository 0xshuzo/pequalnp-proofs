import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165524_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165524_aux

theorem PEqualNP.Outside.L_meta_165524 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442241504874332160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165524_aux.C0, PEqualNP.Outside.L_meta_165524_aux.fan, by decide, by decide +kernel⟩
