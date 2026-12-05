import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155865_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155865_aux

theorem PEqualNP.Outside.L_meta_155865 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214378541055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_155865_aux.C0, PEqualNP.Outside.L_meta_155865_aux.fan, by decide, by decide +kernel⟩
