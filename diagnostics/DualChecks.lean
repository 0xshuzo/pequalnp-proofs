import PEqualNP.Defs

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
  have m : IsMatching (inside M S) := h.subset (filter_subset _ M)
  rw [twoEnds m] at c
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
    _ ≤ _ := add_le_add (add_le_add (le_refl _) (payVertices h y hy)) (paySets h B z hz)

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
namespace TimedAdaptiveMatching.Dual
open Finset
def postedPairs (n : ℕ) := (List.finRange n).flatMap (fun i =>
  ((List.finRange n).filter (fun j => decide (i < j))).map (fun j => (i,j)))
theorem orderedOfMem {n} {e : Edge n} (mem : e ∈ postedPairs n) : e.1 < e.2 := by
  obtain ⟨i,_,he⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,ij,eq⟩ := List.mem_map.mp he
  subst e
  exact of_decide_eq_true (List.mem_filter.mp ij).2

def legalSet (n t : ℕ) (allowed : Edge n → Bool) (S : Finset (Edge n)) :=
  S ⊆ (postedPairs n).toFinset ∧ (∀ e ∈ S, allowed e = true) ∧
  (∀ e ∈ S, ∀ z ∈ S, e ≠ z → Disjoint (ends e) (ends z)) ∧ S.card=t
def permitted (n : ℕ) (allowed : Edge n → Bool) := (postedPairs n).toFinset.filter (fun e => allowed e=true)

theorem legalParts {n t} {allowed : Edge n → Bool} {S : Finset (Edge n)} (hs : legalSet n t allowed S) :
    S ⊆ permitted n allowed ∧ IsMatching S ∧ S.card=t := by
  obtain ⟨s,a,d,ct⟩ := hs
  exact ⟨fun e he => Finset.mem_filter.mpr ⟨s he,a e he⟩,
    ⟨fun e he => orderedOfMem (List.mem_toFinset.mp (s he)),d⟩,ct⟩

theorem certifyOptimum {n t} {allowed : Edge n → Bool} {Q : Finset (Edge n)} (q : legalSet n t allowed Q)
    (w : Edge n → ℕ) (d : ℤ) (y : Vertex n → ℤ) (B : Finset (Finset (Vertex n))) (z : Finset (Vertex n) → ℤ)
    (hy : ∀ i, 0≤y i) (hz : ∀ S∈B, 0≤z S)
    (edge : ∀ e∈permitted n allowed, 2*(w e : ℤ) ≤ d+(y e.1+y e.2)+cover B z e)
    (value : upper t d y B z = 2*(Q.sum w : ℕ)) :
    ∀ M, legalSet n t allowed M → M.sum w ≤ Q.sum w := by
  intro M hm
  obtain ⟨s,mat,card⟩ := legalParts hm
  have b := upperBound mat s (fun e => 2*(w e : ℤ)) d y B z hy hz edge
  rw [card,value,←Finset.mul_sum] at b
  push_cast at b
  exact_mod_cast (show (↑(M.sum w) : ℤ) ≤ ↑(Q.sum w) by push_cast; linarith)

theorem certifyImpossible {n t} {allowed : Edge n → Bool} (d : ℤ) (y : Vertex n → ℤ)
    (B : Finset (Finset (Vertex n))) (z : Finset (Vertex n) → ℤ)
    (hy : ∀ i, 0≤y i) (hz : ∀ S∈B, 0≤z S)
    (edge : ∀ e∈permitted n allowed, (2:ℤ) ≤ d+(y e.1+y e.2)+cover B z e)
    (price : upper t d y B z < 2*(t : ℤ)) : ¬∃ S, legalSet n t allowed S := by
  rintro ⟨S,hs⟩
  obtain ⟨s,mat,card⟩ := legalParts hs
  have b := upperBound mat s (fun _ => (2:ℤ)) d y B z hy hz edge
  simp only [Finset.sum_const,nsmul_eq_mul,card] at b
  linarith
end TimedAdaptiveMatching.Dual
