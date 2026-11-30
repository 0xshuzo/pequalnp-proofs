import Mathlib

namespace TimedAdaptiveMatching.Dual

open Finset
variable {n : Nat}
abbrev Vertex (n : Nat) := Fin n
abbrev Edge (n : Nat) := Fin n × Fin n

def ends (e : Edge n) : Finset (Vertex n) := {e.1,e.2}

structure IsMatching (M : Finset (Edge n)) : Prop where
  ordered : ∀ e ∈ M, e.1 < e.2
  disjoint : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (ends e) (ends f)

lemma IsMatching.subset {M N : Finset (Edge n)} (h : IsMatching M) (sub : N ⊆ M) :
    IsMatching N := ⟨fun e he => h.ordered e (sub he),
      fun e he f hf => h.disjoint e (sub he) f (sub hf)⟩

lemma twoEnds {M : Finset (Edge n)} (h : IsMatching M) :
    (M.biUnion ends).card = M.card * 2 := by
  rw [Finset.card_biUnion]
  · calc
      ∑ e ∈ M, (ends e).card = ∑ _e ∈ M, 2 := by
        apply Finset.sum_congr rfl
        intro e he
        simp [ends, ne_of_lt (h.ordered e he)]
      _ = _ := by simp
  · intro e he f hf hef
    exact h.disjoint e he f hf hef

def inside (M : Finset (Edge n)) (S : Finset (Vertex n)) :=
  M.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

lemma capacity {M : Finset (Edge n)} (h : IsMatching M) (S : Finset (Vertex n)) :
    (inside M S).card ≤ S.card / 2 := by
  have sub : (inside M S).biUnion ends ⊆ S := by
    intro v hv
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
    have sides := (mem_filter.mp he).2
    rcases (show v = e.1 ∨ v = e.2 by simpa [ends] using hv) with rfl | rfl
    · exact sides.1
    · exact sides.2
  have c := card_le_card sub
  rw [twoEnds (h.subset (filter_subset _ M))] at c
  omega

lemma payVertices {M : Finset (Edge n)} (h : IsMatching M) (y : Vertex n → ℤ)
    (pos : ∀ v, 0 ≤ y v) :
    ∑ e ∈ M, (y e.1 + y e.2) ≤ ∑ v, y v := by
  calc
    _ = ∑ v ∈ M.biUnion ends, y v := by
      rw [sum_biUnion]
      · apply sum_congr rfl
        intro e he
        simp [ends, ne_of_lt (h.ordered e he)]
      · intro e he f hf hne
        exact h.disjoint e he f hf hne
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro v _ _
      exact pos v)

def cover (B : Finset (Finset (Vertex n))) (z : Finset (Vertex n) → ℤ)
    (e : Edge n) : ℤ := ∑ S ∈ B, if e.1 ∈ S ∧ e.2 ∈ S then z S else 0

lemma paySets {M : Finset (Edge n)} (h : IsMatching M)
    (B : Finset (Finset (Vertex n))) (z : Finset (Vertex n) → ℤ)
    (pos : ∀ S ∈ B, 0 ≤ z S) :
    ∑ e ∈ M, cover B z e ≤ ∑ S ∈ B, (S.card / 2 : Nat) * z S := by
  unfold cover
  rw [sum_comm]
  apply sum_le_sum
  intro S hS
  have eq : (∑ e ∈ M, if e.1 ∈ S ∧ e.2 ∈ S then z S else 0) =
      ((inside M S).card : ℤ) * z S := by
    rw [← sum_filter]
    simp [inside, nsmul_eq_mul]
  rw [eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast capacity h S) (pos S hS)

def upper (s : Nat) (d : ℤ) (y : Vertex n → ℤ)
    (B : Finset (Finset (Vertex n))) (z : Finset (Vertex n) → ℤ) : ℤ :=
  s * d + (∑ v, y v) + ∑ S ∈ B, (S.card / 2 : Nat) * z S

theorem upperBound {A M : Finset (Edge n)} (h : IsMatching M) (sub : M ⊆ A)
    (w : Edge n → ℤ) (d : ℤ) (y : Vertex n → ℤ)
    (B : Finset (Finset (Vertex n))) (z : Finset (Vertex n) → ℤ)
    (hy : ∀ v, 0 ≤ y v) (hz : ∀ S ∈ B, 0 ≤ z S)
    (cost : ∀ e ∈ A, w e ≤ d + (y e.1 + y e.2) + cover B z e) :
    ∑ e ∈ M, w e ≤ upper M.card d y B z := by
  calc
    _ ≤ ∑ e ∈ M, (d + (y e.1 + y e.2) + cover B z e) :=
      sum_le_sum (fun e he => cost e (sub he))
    _ = (M.card : ℤ) * d + (∑ e ∈ M, (y e.1 + y e.2)) + ∑ e ∈ M, cover B z e := by
      simp [sum_add_distrib, nsmul_eq_mul]
    _ ≤ _ := add_le_add (add_le_add_left (payVertices h y hy) _) (paySets h B z hz)

theorem certify {A Q : Finset (Edge n)} (w : Edge n → ℤ) (d : ℤ) (y : Vertex n → ℤ)
    (B : Finset (Finset (Vertex n))) (z : Finset (Vertex n) → ℤ)
    (hy : ∀ v, 0 ≤ y v) (hz : ∀ S ∈ B, 0 ≤ z S)
    (cost : ∀ e ∈ A, w e ≤ d + (y e.1 + y e.2) + cover B z e)
    (tight : upper Q.card d y B z = ∑ e ∈ Q, w e) :
    ∀ M ⊆ A, IsMatching M → M.card = Q.card → ∑ e ∈ M, w e ≤ ∑ e ∈ Q, w e := by
  intro M hM hm hc
  have b := upperBound hm hM w d y B z hy hz cost
  simpa only [hc,tight] using b

end TimedAdaptiveMatching.Dual
