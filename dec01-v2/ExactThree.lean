import Mathlib
namespace MatchingRectangleFloor.ExactThree
abbrev V := Fin 3
abbrev C := Finset V × Finset V
def images : Fin 6 → V → V := ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]
def boards : Fin 15 → C := ![({0},{0,1,2}), ({1},{0,1,2}), ({0,1},{0,1}), ({0,1},{0,2}), ({0,1},{1,2}), ({2},{0,1,2}), ({0,2},{0,1}), ({0,2},{0,2}), ({0,2},{1,2}), ({1,2},{0,1}), ({1,2},{0,2}), ({1,2},{1,2}), ({0,1,2},{0}), ({0,1,2},{1}), ({0,1,2},{2})]
def rMask : Fin 15 → ℕ := ![1, 2, 12, 48, 3, 4, 10, 16, 33, 1, 2, 4, 8, 16, 32]
def cMask : Fin 15 → ℕ := ![4169, 4229, 8533, 16793, 16, 5642, 19466, 5638, 10758, 17824, 9056, 18592, 4768, 10336, 5216]
def answer : Fin 15 → V := ![0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]
def tab : Fin 6 → Fin 15 → Fin 15 := ![![0, 8, 8, 0, 4, 9, 0, 9, 9, 8, 9, 8, 0, 8, 9], ![1, 6, 1, 6, 4, 10, 10, 1, 10, 10, 6, 6, 1, 10, 6], ![2, 5, 2, 5, 2, 11, 2, 11, 2, 5, 5, 11, 5, 2, 11], ![2, 6, 2, 6, 2, 12, 2, 12, 2, 12, 6, 6, 12, 2, 6], ![3, 7, 7, 3, 3, 13, 13, 3, 3, 7, 7, 13, 7, 13, 3], ![3, 8, 8, 3, 3, 14, 14, 3, 3, 8, 14, 8, 14, 8, 3]]

theorem rows_ok : ∀ i j k : V, i≠j → i≠k → j≠k →
    ∃ r : Fin 6, images r 0=i ∧ images r 1=j ∧ images r 2=k := by decide

theorem row_exists (π : Equiv.Perm V) : ∃ r : Fin 6, ∀ i, images r i=π i := by
  obtain ⟨r,h0,h1,h2⟩ := rows_ok (π 0) (π 1) (π 2)
    (fun e => (by decide : (0:V)≠1) (π.injective e))
    (fun e => (by decide : (0:V)≠2) (π.injective e))
    (fun e => (by decide : (1:V)≠2) (π.injective e))
  exact ⟨r,by intro j; fin_cases j <;> assumption⟩

theorem cols_ok : ∀ P Q : Finset V, P.card+Q.card=4 → ∃ c : Fin 15,boards c=(P,Q) := by decide

def covers (r : Fin 6) (c l : Fin 15) : Bool :=
  (rMask l).testBit r.val && (cMask l).testBit c.val

theorem observed : ∀ r c, covers r c (tab r c)=true := by decide
theorem unique_label : ∀ r c l, covers r c l=true → tab r c=l := by decide
theorem valid_table : ∀ r c,answer (tab r c) ∈ (boards c).1 ∧
    images r (answer (tab r c))∈(boards c).2 := by decide

theorem upper :
    ∃ (leaf : Equiv.Perm V → C → Fin 15) (ans : Fin 15 → V),
    (∀ π σ p q,p.1.card+p.2.card=4 → q.1.card+q.2.card=4 →
      leaf π p=leaf σ q → leaf π q=leaf π p) ∧
    (∀ π p,p.1.card+p.2.card=4 → ans (leaf π p)∈p.1 ∧ π (ans (leaf π p))∈p.2) := by
  classical
  let row := fun π : Equiv.Perm V => (row_exists π).choose
  let col := fun p : C => if hex : ∃ c,boards c=p then hex.choose else 0
  have inside (p : C) (ok : p.1.card+p.2.card=4) : boards (col p)=p := by
    have hex : ∃ c,boards c=p := cols_ok p.1 p.2 ok
    simpa [col,hex] using hex.choose_spec
  refine ⟨fun π p => tab (row π) (col p),answer,?_,?_⟩
  · intro π σ p q _ _ eq
    have one := Bool.and_eq_true_iff.mp (observed (row π) (col p))
    have two := Bool.and_eq_true_iff.mp (observed (row σ) (col q))
    change tab (row π) (col p)=tab (row σ) (col q) at eq
    rw [←eq] at two
    exact unique_label _ _ _ (Bool.and_eq_true_iff.mpr ⟨one.1,two.2⟩)
  · intro π p ok
    have good := valid_table (row π) (col p)
    rw [inside p ok] at good
    have val := (row_exists π).choose_spec (answer (tab (row π) (col p)))
    change images (row π) _=_ at val
    rw [val] at good
    exact good

end MatchingRectangleFloor.ExactThree
