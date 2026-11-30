import PEqualNP.Defs
namespace Grant1796045965.ColumnSpine
abbrev Cell := Fin 4 × Fin 4
def perm : Fin 24 → Fin 4 → Fin 4 := ![
  ![0,1,2,3],
  ![0,1,3,2],
  ![0,2,1,3],
  ![0,2,3,1],
  ![0,3,1,2],
  ![0,3,2,1],
  ![1,0,2,3],
  ![1,0,3,2],
  ![1,2,0,3],
  ![1,2,3,0],
  ![1,3,0,2],
  ![1,3,2,0],
  ![2,0,1,3],
  ![2,0,3,1],
  ![2,1,0,3],
  ![2,1,3,0],
  ![2,3,0,1],
  ![2,3,1,0],
  ![3,0,1,2],
  ![3,0,2,1],
  ![3,1,0,2],
  ![3,1,2,0],
  ![3,2,0,1],
  ![3,2,1,0]]
theorem injective_board : ∀ (z : Fin 24) (a b : Fin 4), perm z a = perm z b → a = b := by
  decide +kernel
def avoid (r h : Fin 4) (x y : Cell) : Prop :=
  x.2 ≠ h → y.2 ≠ h →
    ∃ z : Fin 24, perm z r = h ∧ perm z x.1 ≠ x.2 ∧ perm z y.1 ≠ y.2
instance (r h : Fin 4) (x y : Cell) : Decidable (avoid r h x y) := by
  unfold avoid
  infer_instance
set_option maxRecDepth 16000 in
set_option maxHeartbeats 800000 in
theorem two_off (r h : Fin 4) : ∀ (x y : Cell), avoid r h x y := by
  fin_cases r <;> fin_cases h <;> decide +kernel
def covers (A : Finset Cell) : Prop :=
  ∀ z : Fin 24, ∃ u ∈ A, perm z u.1 = u.2
theorem contains_column {h : Fin 4} {x y : Cell} {A : Finset Cell}
    (cx : x.2 ≠ h) (cy : y.2 ≠ h)
    (near : ∀ u ∈ A, u.2 = h ∨ u = x ∨ u = y) (cov : covers A)
    (r : Fin 4) : (r,h) ∈ A := by
  obtain ⟨z, occ, nx, ny⟩ := two_off r h x y cx cy
  obtain ⟨⟨a,b⟩, mem, eq⟩ := cov z
  rcases near (a,b) mem with col|one|two
  · change b = h at col
    subst b
    have e : a = r := injective_board z a r (eq.trans occ.symm)
    simpa [e] using mem
  · have hx : perm z x.1 = x.2 := by simpa only [← one] using eq
    exact (nx hx).elim
  · have hy : perm z y.1 = y.2 := by simpa only [← two] using eq
    exact (ny hy).elim
end Grant1796045965.ColumnSpine
