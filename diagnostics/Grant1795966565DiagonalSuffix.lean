import PEqualNP.Outside.L_meta_11026

namespace DiagonalSuffix9822

def board (a u : Bool) (x : Fin 9 → Bool) : Bool :=
  (x 6 && x 3) || (u && x 2) || (a && x 2) || (a && x 1) || (x 6 && x 0) ||
  (x 3 && x 8) || (u && x 4) || (x 2 && x 5) || (x 1 && x 8) ||
  (x 8 && x 5) || (x 0 && x 5) || (x 0 && x 4) || (x 1 && x 4)

def diag (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 5) || (x 2 && x 5) ||
  (x 0 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) ||
  (x 4 && x 7) || (x 1 && x 8) || (x 3 && x 8) || (x 5 && x 8)

private theorem orderEnds (q : Bool → Bool) (s t : Bool)
    (mo : q false = true → q true = true) (lo : q s = false) (hi : q t = true) :
    s = false ∧ t = true := by
  cases s <;> cases t <;> simp_all

theorem pinnedSuffix (p : Bool → Bool → Bool → Bool → Bool)
    (g : Bool → (Fin 9 → Bool) → Bool)
    (increases : ∀ x, g false x = true → g true x = true)
    (rep : ∀ a u x, g (p a u (x 2) (x 1)) x = board a u x)
    (k : Nat) (size : PEqualNP.MetaComplexity.HasCircuitSize 9 (fun x => g (x 7) x) k) :
    16 ≤ k := by
  have ends (j l : Bool) : p false false j l = false ∧ p true true j l = true := by
    let z : Fin 9 → Bool := ![false,l,j,false,!(j || l),false,false,false,false]
    have hz : board false false z = false := by cases j <;> cases l <;> rfl
    have ho : board true true z = true := by cases j <;> cases l <;> rfl
    exact orderEnds (fun h => g h z) _ _ (increases z)
      ((rep false false z).trans hz) ((rep true true z).trans ho)
  have eqf : (fun x : Fin 9 → Bool => g (x 7) x) = diag := by
    funext x
    have hp : p (x 7) (x 7) (x 2) (x 1) = x 7 := by
      cases h : x 7
      · exact (ends (x 2) (x 1)).1
      · exact (ends (x 2) (x 1)).2
    have ht := rep (x 7) (x 7) x
    rw [hp] at ht
    change g (x 7) x = diag x
    rw [ht]
    simp only [board, diag]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
      cases x 4 <;> cases x 5 <;> cases x 6 <;> cases x 7 <;> cases x 8 <;> rfl
  rw [eqf] at size
  exact PEqualNP.Outside.L_meta_11026 k size

end DiagonalSuffix9822
