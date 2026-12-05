import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_139297

def candidate13 : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 16]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 18]⟩,
    ⟨.and, [17, 19]⟩,
    ⟨.or, [4, 20]⟩,
    ⟨.and, [15, 21]⟩
  ], 22⟩

end PEqualNP.Outside.L_meta_139297

open PEqualNP.Outside.L_meta_139297

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139297 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080773 (5 * i.val + j.val)) C := by
  refine ⟨candidate13,?_,?_,by decide +kernel,?_⟩
  · intro g hg
    simp only [candidate13,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h : ∀ j : Fin (candidate13.gates.length),
        ∀ i ∈ (NestedCover.gateAt candidate13 j.val).inputs, i < 10+j.val := by decide +kernel
    intro j hj
    exact h ⟨j,hj⟩
  · decide +kernel
