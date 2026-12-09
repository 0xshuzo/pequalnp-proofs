import Mathlib
open scoped BigOperators
namespace AndreevFloor.BlockHit

noncomputable def atom (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1-p)/2

noncomputable def dead (p : ℝ) (r : Option Bool) : ℝ := if r = none then 0 else atom p r

theorem atom_total (p : ℝ) : ∑ r : Option Bool, atom p r = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [atom] <;> ring

theorem dead_total (p : ℝ) : ∑ r : Option Bool, dead p r = 1-p := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [dead, atom] <;> ring

noncomputable def allWeight (p : ℝ) (x : Fin b → Option Bool) : ℝ := ∏ j, atom p (x j)

end AndreevFloor.BlockHit
namespace ParityTree
open AndreevFloor AndreevFloor.BlockHit
private def actCount (r : Fin n → Option Bool) : ℕ :=
  ∑ i, if r i=none then 1 else 0
private theorem act_card (r : Fin n → Option Bool) :
    actCount r = (Finset.univ.filter (fun i => r i=none)).card := by
  simp [actCount,Finset.sum_boole]

private theorem consWeight (p : ℝ) (a : Option Bool) (r : Fin n → Option Bool) :
    allWeight p (Fin.cons a r)=atom p a*allWeight p r := by
  simp only [allWeight,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
private theorem consCount (a : Option Bool) (r : Fin n → Option Bool) :
    actCount (Fin.cons a r)=(if a=none then 1 else 0)+actCount r := by
  simp only [actCount,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

private noncomputable def binAvg (u : ℕ → ℝ) (p : ℝ) (n k : ℕ) :=
  ∑ r : Fin n → Option Bool, allWeight p r*u (k+actCount r)

private theorem bin_next (u : ℕ → ℝ) (p : ℝ) (n k : ℕ) :
    binAvg u p (n+1) k=(1-p)*binAvg u p n k +p*binAvg u p n (k+1) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Option Bool)
  let body := fun r : Fin (n+1) → Option Bool => allWeight p r*u (k+actCount r)
  change (∑ r, body r) = _
  rw [←e.sum_comp body,Fintype.sum_prod_type]
  have summand (a : Option Bool) : (∑ r, body (e (a,r))) =
      atom p a*binAvg u p n (k+(if a=none then 1 else 0)) := by
    rw [binAvg,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    change allWeight p (Fin.cons a r)*u (k+actCount (Fin.cons a r)) = _
    rw [consWeight,consCount,Nat.add_assoc]
    ring
  simp_rw [summand]
  simp [Fintype.sum_option,Fintype.sum_bool,atom]
  ring

theorem bin_super (G : ℕ → ℝ → ℝ) (u : ℕ → ℝ) (p : ℝ) (p0 : 0≤p) (p1 : p≤1)
    (base : ∀ k, u k≤G k 0)
    (step : ∀ k t : ℕ, (t:ℝ)*p+p≤6 →
      (1-p)*G k (t*p)+p*G (k+1) (t*p)≤G k (t*p+p)) (n k : ℕ)
    (small : (n:ℝ)*p≤6) : binAvg u p n k≤G k (n*p) := by
  induction n generalizing k with
  | zero => simpa [binAvg,allWeight,actCount] using base k
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at small ⊢
    rw [bin_next]
    have left := mul_le_mul_of_nonneg_left (ih k (by linarith)) (sub_nonneg.mpr p1)
    have right := mul_le_mul_of_nonneg_left (ih (k+1) (by linarith)) p0
    exact (add_le_add left right).trans (step k n small)
end ParityTree
