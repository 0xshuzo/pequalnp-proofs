import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154839_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [3, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154839_aux

theorem PEqualNP.Outside.L_meta_154839 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374910783264964608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_154839_aux.C0, PEqualNP.Outside.L_meta_154839_aux.fan, by decide, by decide +kernel⟩
