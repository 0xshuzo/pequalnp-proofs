import PEqualNP.Defs

namespace BoardPlane
abbrev V := Fin 21
def board : List Nat := [1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480]
def line (j : V) : Finset V := Finset.univ.filter fun i => (board.getD i.val 0).testBit j.val
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem size5 : ∀ j : V, (line j).card = 5 := by decide +kernel
private theorem linear : ∀ j k : V, j≠k → ((line j) ∩ (line k)).card≤1 := by decide +kernel
private theorem join : ∀ p q : V, p≠q → ∃ j : V, p∈line j ∧ q∈line j := by decide +kernel
def transported (e : V ≃ V) (j : V) := (line j).map e.symm.toEmbedding
theorem inside (e : V ≃ V) (p j : V) : p∈transported e j ↔ e p∈line j := by
  constructor
  · intro h
    obtain ⟨q,hq,eq⟩ := Finset.mem_map.mp h
    change e.symm q = p at eq
    simpa [←eq] using hq
  · intro h
    apply Finset.mem_map.mpr
    exact ⟨e p,h,e.symm_apply_apply p⟩
theorem size_transport (e : V ≃ V) (j : V) : (transported e j).card = 5 := by
  simpa [transported] using size5 j
theorem linear_transport (e : V ≃ V) (j k : V) (ne : j ≠ k) :
    ((transported e j) ∩ (transported e k)).card ≤ 1 := by
  have eq : (transported e j) ∩ (transported e k) = ((line j) ∩ (line k)).map e.symm.toEmbedding := by
    ext p
    simp only [Finset.mem_inter,inside,Finset.mem_map]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨e p,⟨a,b⟩,e.symm_apply_apply p⟩
    · rintro ⟨q,⟨a,b⟩,eq⟩
      change e.symm q = p at eq
      simpa [←eq] using And.intro a b
  simpa [eq] using linear j k ne
theorem join_transport (e : V ≃ V) (p q : V) (ne : p ≠ q) :
    ∃ j : V, p∈transported e j ∧ q∈transported e j := by
  obtain ⟨j,a,b⟩ := join (e p) (e q) (e.injective.ne ne)
  exact ⟨j,(inside _ _ _).mpr a,(inside _ _ _).mpr b⟩
end BoardPlane
