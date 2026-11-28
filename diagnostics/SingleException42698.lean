import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_42698
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def net : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [17, 18]⟩, ⟨.and, [21, 19]⟩, ⟨.and, [22, 20]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], 23⟩

theorem shape : FanInTwo net := by simp [FanInTwo, net]

theorem earlier : ReadsBack 10 net := by
  intro j hj i hi
  change j < 16 at hj
  interval_cases j <;> simp [gateAt, net] at hi <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rows : ∀ x : Fin 256,
  let bit := fun i : Nat => x.val.testBit i
  let inputs := (List.ofFn (fun i : Fin 8 => bit i.val)) ++ [false,true]
  let cover := ∀ i j : Fin 8, i < j → (134067336 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true → bit i.val = true ∨ bit j.val = true
  (net.eval inputs = true ↔ cover ∧ x.val ≠ 187) ∧ (cover → (net.wires inputs).getD 24 false = xor (bit 0) (bit 5) ∧
    (net.wires inputs).getD 25 false = xor (bit 5) (bit 3)) := by decide +kernel
end PEqualNP.Outside.L_meta_42698

theorem PEqualNP.Outside.L_meta_42698 : let graph : Nat := 134067336
let a : Nat := 0
let b : Nat := 5
let c : Nat := 3
∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (p q : Fin (10+C.size)),
  PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.output < 10+C.size ∧ C.size ≤ 16 ∧
  ∀ x : Fin 256,
    let bit := fun i : Nat => x.val.testBit i
    let inputs := (List.ofFn (fun i : Fin 8 => bit i.val)) ++ [false,true]
    let cover := ∀ i j : Fin 8, i < j → graph.testBit (j.val*(j.val-1)/2+i.val) = true →
      bit i.val = true ∨ bit j.val = true
    (C.eval inputs = true ↔ cover ∧ x.val ≠ 187) ∧
      (cover → (C.wires inputs).getD p.val false = xor (bit a) (bit b) ∧
        (C.wires inputs).getD q.val false = xor (bit b) (bit c)) := by
  dsimp only
  exact ⟨PEqualNP.Outside.L_meta_42698.net, ⟨24,by decide⟩, ⟨25,by decide⟩, PEqualNP.Outside.L_meta_42698.shape, PEqualNP.Outside.L_meta_42698.earlier, by decide, by decide, PEqualNP.Outside.L_meta_42698.rows⟩
