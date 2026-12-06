import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_602_aux.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def C : Circuit := ⟨[⟨.or,[2,5]⟩, ⟨.or,[0,2]⟩, ⟨.or,[0,3]⟩, ⟨.and,[4,11]⟩, ⟨.or,[3,5]⟩, ⟨.or,[10,6]⟩, ⟨.and,[11,13]⟩, ⟨.and,[1,14]⟩, ⟨.and,[15,10]⟩, ⟨.or,[7,17]⟩, ⟨.or,[16,12]⟩, ⟨.or,[6,13]⟩, ⟨.and,[20,8]⟩, ⟨.and,[18,9]⟩, ⟨.or,[22,21]⟩, ⟨.or,[19,23]⟩],24⟩
theorem size : C.size = 16 := rfl
theorem mono : Monotone2 C := by
  simp [Monotone2,C]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rows : ∀ a b c d e f g h i : Bool,
    C.eval [a,b,c,d,e,f,g,h,i] = (a && b) || (a && e) || (a && f) || (b && c) || (b && g) || (c && d) || (c && h) || (d && e) || (d && i) || (f && h) || (f && i) || (g && i) := by decide +kernel

theorem computes (x : Fin 9 → Bool) : C.eval (List.ofFn x) =
    (x 0 && x 1) || (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) || (x 5 && x 7) || (x 5 && x 8) || (x 6 && x 8) := by
  have hx : List.ofFn x=[x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8] := by
    simp [List.ofFn_succ,Function.comp_def]
  rw [hx]
  exact rows _ _ _ _ _ _ _ _ _
def covers (m : Fin 512) : Bool := (m.val.testBit 0 || m.val.testBit 1) && (m.val.testBit 0 || m.val.testBit 4) && (m.val.testBit 0 || m.val.testBit 5) && (m.val.testBit 1 || m.val.testBit 2) && (m.val.testBit 1 || m.val.testBit 6) && (m.val.testBit 2 || m.val.testBit 3) && (m.val.testBit 2 || m.val.testBit 7) && (m.val.testBit 3 || m.val.testBit 4) && (m.val.testBit 3 || m.val.testBit 8) && (m.val.testBit 5 || m.val.testBit 7) && (m.val.testBit 5 || m.val.testBit 8) && (m.val.testBit 6 || m.val.testBit 8)
def weight (m : Fin 512) : ℕ := ((List.range 9).filter m.val.testBit).length
def least : List Nat := (List.range 512).filter fun i=>if h : i<512 then covers ⟨i,h⟩ && decide (weight ⟨i,h⟩=5) else false
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem cover_number : (∀ m : Fin 512,covers m=true → 5≤weight m) ∧
    (∀ i : Fin 9, ∃ m : Fin 512,covers m=true ∧ weight m=5 ∧ m.val.testBit i.val=true) := by decide +kernel
end PEqualNP.Outside.L_meta_602_aux.Control
