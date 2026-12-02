import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32577.Sample
open scoped BigOperators

theorem product_mean {A B : Type} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ)
    (hf : ∑ x, f x = 0) (hg : ∑ y, g y = 0) :
    ∑ xy : A × B, (f xy.1 + g xy.2) = 0 := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hg,add_zero]
  rw [← Finset.mul_sum,hf,mul_zero]

theorem product_variance {A B : Type} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ)
    (hg : ∑ y, g y = 0) :
    ∑ xy : A × B, (f xy.1 + g xy.2)^2 =
       (Fintype.card B : ℝ)*(∑ x, f x^2) + (Fintype.card A : ℝ)*(∑ y, g y^2) := by
  classical
  have row (x : A) : (∑ y, (f x + g y)^2) =
      (Fintype.card B : ℝ)*f x^2 + ∑ y, g y^2 := by
    have ex (y : B) : (f x+g y)^2 = (f x)^2 + (g y)^2 + (2*f x)*g y := by ring
    simp_rw [ex]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,← Finset.mul_sum,hg]
    simp [nsmul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [row]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  simp [nsmul_eq_mul]

theorem bernoulli {A : Type} [Fintype A] [Nonempty A] (Y : A → ℝ)
    (bin : ∀ t, Y t = 0 ∨ Y t = 1) (p : ℝ) (hp : (Fintype.card A : ℝ)*p = ∑ t, Y t) :
    (∑ t, (Y t-p))=0 ∧ 4*(∑ t, (Y t-p)^2) ≤ (Fintype.card A : ℝ) := by
  classical
  have n0 : 0 ≤ (Fintype.card A : ℝ) := by positivity
  have sumEq (t : A) : (Y t-p)^2 = (1-2*p)*Y t+p^2 := by rcases bin t with h|h <;> rw [h] <;> ring
  constructor
  · rw [Finset.sum_sub_distrib,← hp]; simp [nsmul_eq_mul]
  · simp_rw [sumEq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hp]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    nlinarith [mul_nonneg n0 (sq_nonneg (2*p-1))]

def Rolls (A : Type) : Nat → Type
  | 0 => Unit
  | r+1 => A × Rolls A r

instance rollsFintype (A : Type) [Fintype A] : (r : Nat) → Fintype (Rolls A r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r+1 => by
    letI := rollsFintype A r
    exact inferInstanceAs (Fintype (A × Rolls A r))

noncomputable def centeredSum {A : Type} (f : A → ℝ) : (r : Nat) → Rolls A r → ℝ
  | 0 => fun _ => 0
  | r+1 => fun s => f s.1 + centeredSum f r s.2

theorem moments {A : Type} [Fintype A] (f : A → ℝ)
    (hf : ∑ x, f x = 0) (hV : 4*(∑ x, f x^2) ≤ (Fintype.card A : ℝ)) :
    ∀ r, (∑ s : Rolls A r, centeredSum f r s) = 0 ∧
        4*(∑ s : Rolls A r, (centeredSum f r s)^2) ≤ (r:ℝ)*Fintype.card (Rolls A r) := by
  intro r
  induction r with
  | zero => simp [centeredSum]
  | succ r ih =>
    let g := centeredSum f r
    change (∑ s : A × Rolls A r, (f s.1 + g s.2)) = 0 ∧
      4*(∑ s : A × Rolls A r, (f s.1 + g s.2)^2) ≤
        ((r+1 : Nat):ℝ)*Fintype.card (A × Rolls A r)
    constructor
    · exact product_mean f g hf ih.1
    · rw [product_variance f g ih.1,Fintype.card_prod]
      push_cast
      have h1 := mul_le_mul_of_nonneg_left hV (by positivity : 0≤(Fintype.card (Rolls A r) : ℝ))
      have h2 := mul_le_mul_of_nonneg_left ih.2 (by positivity : 0≤(Fintype.card A : ℝ))
      dsimp only [g]
      nlinarith

theorem counting_chebyshev {S : Type} [Fintype S] (f : S → ℝ) (R c : ℝ)
    (energy : 4*(∑ s, (f s)^2) ≤ R * (Fintype.card S : ℝ)) :
    ((Nat.card {s : S // c^2 ≤ (f s)^2} : Nat):ℝ) * (4*c^2) ≤ R * Fintype.card S := by
  classical
  let B := Finset.univ.filter (fun s => c^2 ≤ (f s)^2)
  have lower : (∑ _s ∈ B, c^2) ≤ ∑ s ∈ B, (f s)^2 :=
    Finset.sum_le_sum (fun s hs => (Finset.mem_filter.mp hs).2)
  have upper : (∑ s ∈ B, (f s)^2) ≤ ∑ s : S, (f s)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => sq_nonneg _)
  have eq : Nat.card {s : S // c^2 ≤ (f s)^2} = B.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [eq]
  simp only [Finset.sum_const,nsmul_eq_mul] at lower
  linarith

end PEqualNP.Outside.L_meta_32577.Sample
