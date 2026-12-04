import PEqualNP.Defs
namespace PEqualNP.Outside.FaceWitness135846
open PEqualNP.CircuitLowerBounds
def C1 : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [18, 15]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [20, 17]⟩, ⟨.or, [21, 19]⟩, ⟨.or, [22, 14]⟩],23⟩
theorem fan1 : PEqualNP.MetaComplexity.FanInTwo C1 := by
  intro g h
  simp only [C1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem back1 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C1 := by
  have h : ∀ j : Fin C1.gates.length, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C1 j.val).inputs, i < 12 + j.val := by decide +kernel
  intro j hj
  exact h ⟨j,hj⟩
theorem price1 : C1.size = 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem covered1 : ∀ i j : Fin 6, i.val ≠ 0 → C1.eval (PEqualNP.Represents.oneEach i j) = (2357266767 : Nat).testBit (6*i.val+j.val) := by decide +kernel
def C2 : Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [14, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [17, 15]⟩, ⟨.and, [18, 16]⟩, ⟨.or, [18, 16]⟩, ⟨.not, [20]⟩, ⟨.and, [21, 13]⟩, ⟨.or, [19, 22]⟩],23⟩
theorem fan2 : PEqualNP.MetaComplexity.FanInTwo C2 := by
  intro g h
  simp only [C2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem back2 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C2 := by
  have h : ∀ j : Fin C2.gates.length, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C2 j.val).inputs, i < 12 + j.val := by decide +kernel
  intro j hj
  exact h ⟨j,hj⟩
theorem price2 : C2.size = 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem covered2 : ∀ i j : Fin 6, i.val ≠ 1 → C2.eval (PEqualNP.Represents.oneEach i j) = (2357266767 : Nat).testBit (6*i.val+j.val) := by decide +kernel
def C16 : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [17, 16]⟩, ⟨.or, [17, 16]⟩, ⟨.not, [19]⟩, ⟨.or, [20, 15]⟩, ⟨.and, [21, 14]⟩, ⟨.or, [18, 22]⟩],23⟩
theorem fan16 : PEqualNP.MetaComplexity.FanInTwo C16 := by
  intro g h
  simp only [C16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem back16 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C16 := by
  have h : ∀ j : Fin C16.gates.length, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C16 j.val).inputs, i < 12 + j.val := by decide +kernel
  intro j hj
  exact h ⟨j,hj⟩
theorem price16 : C16.size = 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem covered16 : ∀ i j : Fin 6, i.val ≠ 4 → C16.eval (PEqualNP.Represents.oneEach i j) = (2357266767 : Nat).testBit (6*i.val+j.val) := by decide +kernel
def C64 : Circuit := ⟨[⟨.and, [10, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [16, 4]⟩, ⟨.and, [17, 15]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [16, 19]⟩, ⟨.and, [20, 13]⟩, ⟨.or, [21, 12]⟩, ⟨.or, [22, 18]⟩],23⟩
theorem fan64 : PEqualNP.MetaComplexity.FanInTwo C64 := by
  intro g h
  simp only [C64, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem back64 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C64 := by
  have h : ∀ j : Fin C64.gates.length, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C64 j.val).inputs, i < 12 + j.val := by decide +kernel
  intro j hj
  exact h ⟨j,hj⟩
theorem price64 : C64.size = 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem covered64 : ∀ i j : Fin 6, j.val ≠ 0 → C64.eval (PEqualNP.Represents.oneEach i j) = (2357266767 : Nat).testBit (6*i.val+j.val) := by decide +kernel
def C128 : Circuit := ⟨[⟨.or, [6, 1]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [16, 12]⟩, ⟨.or, [17, 14]⟩, ⟨.and, [18, 15]⟩, ⟨.or, [15, 5]⟩, ⟨.or, [18, 20]⟩, ⟨.not, [21]⟩, ⟨.or, [22, 19]⟩],23⟩
theorem fan128 : PEqualNP.MetaComplexity.FanInTwo C128 := by
  intro g h
  simp only [C128, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem back128 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C128 := by
  have h : ∀ j : Fin C128.gates.length, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C128 j.val).inputs, i < 12 + j.val := by decide +kernel
  intro j hj
  exact h ⟨j,hj⟩
theorem price128 : C128.size = 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem covered128 : ∀ i j : Fin 6, j.val ≠ 1 → C128.eval (PEqualNP.Represents.oneEach i j) = (2357266767 : Nat).testBit (6*i.val+j.val) := by decide +kernel
def C2048 : Circuit := ⟨[⟨.or, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [16, 0]⟩, ⟨.and, [17, 13]⟩, ⟨.or, [16, 3]⟩, ⟨.or, [19, 13]⟩, ⟨.or, [20, 15]⟩, ⟨.not, [21]⟩, ⟨.or, [22, 18]⟩],23⟩
theorem fan2048 : PEqualNP.MetaComplexity.FanInTwo C2048 := by
  intro g h
  simp only [C2048, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem back2048 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C2048 := by
  have h : ∀ j : Fin C2048.gates.length, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C2048 j.val).inputs, i < 12 + j.val := by decide +kernel
  intro j hj
  exact h ⟨j,hj⟩
theorem price2048 : C2048.size = 12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem covered2048 : ∀ i j : Fin 6, j.val ≠ 5 → C2048.eval (PEqualNP.Represents.oneEach i j) = (2357266767 : Nat).testBit (6*i.val+j.val) := by decide +kernel
end PEqualNP.Outside.FaceWitness135846
