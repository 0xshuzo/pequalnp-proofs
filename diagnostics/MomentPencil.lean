import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_239.MomentPencil
open Finset
noncomputable section
def test (l : List ℝ) (x : ℝ) : ℝ := (l.map (fun a => x-a)).prod

theorem annihilate (S : Finset ℝ) (w : ℝ → ℝ) (n : ℕ)
    (zero : ∀ k < n, (∑ x ∈ S, w x * x^k) = 0) (l : List ℝ) :
    ∀ k, k+l.length<n → (∑ x ∈ S, w x * x^k * test l x) = 0 := by
  induction l with
  | nil =>
    intro k bound
    simpa [test] using zero k (by simpa using bound)
  | cons a l ih =>
    intro k bound
    have h1 := ih (k+1) (by simp only [List.length_cons] at bound; omega)
    have h0 := ih k (by simp only [List.length_cons] at bound; omega)
    calc
      _ = (∑ x ∈ S, w x * x^(k+1) * test l x) - a * (∑ x ∈ S, w x * x^k * test l x) := by
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        simp only [test,List.map_cons,List.prod_cons,pow_succ]
        ring
      _ = 0 := by rw [h1,h0]; ring

theorem vanishes {x : ℝ} {l : List ℝ} (h : x ∈ l) : test l x = 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    rcases h with eq | h
    · subst x
      simp [test]
    · have isZero := ih h
      simpa [test] using (show (x-a) * test l x = 0 by rw [isZero,mul_zero])

theorem three (S : Finset ℝ) (w : ℝ → ℝ) (a b c : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S)
    (n : ℕ) (h : ∀ k < n, (∑ x ∈ insert a (insert b (insert c S)), w x * x^k) = 0)
    (l : List ℝ) (covered : ∀ x ∈ S, x ∈ l) (size : l.length < n) :
    w a * test l a + w b * test l b + w c * test l c = 0 := by
  classical
  have z := annihilate _ w n h l 0 (by simpa using size)
  have rest : (∑ x ∈ S, w x * test l x) = 0 :=
    Finset.sum_eq_zero (fun x hx => by rw [vanishes (covered x hx),mul_zero])
  simpa [Finset.sum_insert,hab,hac,hbc,ha,hb,hc,rest,add_assoc] using z

theorem affine_weight (a b c A B C : ℝ) (eqn : A+B+C=0) :
    let u := (a-b)*(a-c)*A
    let v := (b-a)*(b-c)*B
    let z := (c-a)*(c-b)*C
    (a-b)*z = (c-b)*u + (a-c)*v := by
  dsimp
  linear_combination (a-b)*(c-a)*(c-b)*eqn

theorem line_from_two {ι : Type*} (e u : ι → ℝ) (i j : ι) (different : e i ≠ e j)
    (secant : ∀ k, (e i-e j)*u k=(e k-e j)*u i+(e i-e k)*u j) :
    ∃ m b : ℝ, ∀ k, u k=m*e k+b := by
  refine ⟨(u i-u j)/(e i-e j),(e i*u j-e j*u i)/(e i-e j),?_⟩
  intro k
  field_simp [sub_ne_zero.mpr different]
  linear_combination secant k

end
end PEqualNP.Outside.L_gct_239.MomentPencil
