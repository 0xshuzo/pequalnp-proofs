import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24495

theorem aux1 (n : ℕ) (c : Fin n → Fin 3) :
    ∀ u v : Fin n, c u < c v →
      ((List.finRange n).mergeSort (fun a b => decide (c a ≤ c b))).idxOf u <
      ((List.finRange n).mergeSort (fun a b => decide (c a ≤ c b))).idxOf v := by
  intro u v huv
  set ord := (List.finRange n).mergeSort (fun a b => decide (c a ≤ c b)) with hord
  have hpw : ord.Pairwise (fun a b => decide (c a ≤ c b) = true) := by
    apply List.pairwise_mergeSort
    · intro a b d h1 h2
      simp only [decide_eq_true_eq] at *
      exact le_trans h1 h2
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
  have hmu : u ∈ ord := by simp [hord]
  have hmv : v ∈ ord := by simp [hord]
  have hlu : ord.idxOf u < ord.length := List.idxOf_lt_length_of_mem hmu
  have hlv : ord.idxOf v < ord.length := List.idxOf_lt_length_of_mem hmv
  have heu : ord[ord.idxOf u] = u := List.getElem_idxOf hlu
  have hev : ord[ord.idxOf v] = v := List.getElem_idxOf hlv
  by_contra hcon
  push_neg at hcon
  rcases Nat.lt_or_eq_of_le hcon with hlt | heq
  · have := List.pairwise_iff_getElem.1 hpw _ _ hlv hlu hlt
    rw [heu, hev] at this
    simp only [decide_eq_true_eq] at this
    exact absurd huv (not_lt.2 this)
  · have : u = v := by
      rw [← heu, ← hev]
      simp only [heq]
    rw [this] at huv
    exact lt_irrefl _ huv

end PEqualNP.Outside.L_lib_24495

theorem PEqualNP.Outside.L_lib_24495 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∃ c : Fin n → Fin 3, ∀ x y, adj x y = true → c x ≠ c y) ↔
    ∃ (ord : List (Fin n)) (c : Fin n → Fin 3), ord.Nodup ∧ (∀ v, v ∈ ord) ∧
      (∀ x y, adj x y = true → c x ≠ c y) ∧
      ∀ v, ∀ k : Fin 3, k < c v → ∃ u, (adj u v = true ∨ adj v u = true) ∧ c u = k ∧ ord.idxOf u < ord.idxOf v
  ) := by
  classical
  intro n adj
  constructor
  · rintro ⟨c0, hc0⟩
    let P : ℕ → Prop := fun m => ∃ c : Fin n → Fin 3,
      (∀ x y, adj x y = true → c x ≠ c y) ∧ ∑ v, (c v : ℕ) = m
    have hP : ∃ m, P m := ⟨_, c0, hc0, rfl⟩
    obtain ⟨c, hcp, hcs⟩ := Nat.find_spec hP
    have hmin : ∀ c' : Fin n → Fin 3, (∀ x y, adj x y = true → c' x ≠ c' y) →
        Nat.find hP ≤ ∑ v, (c' v : ℕ) := fun c' hp => Nat.find_min' hP ⟨c', hp, rfl⟩
    have key : ∀ v, ∀ k : Fin 3, k < c v → ∃ u, (adj u v = true ∨ adj v u = true) ∧ c u = k := by
      intro v k hk
      by_contra hno
      push_neg at hno
      let c' : Fin n → Fin 3 := fun i => if i = v then k else c i
      have hprop : ∀ x y, adj x y = true → c' x ≠ c' y := by
        intro x y hxy
        by_cases hx : x = v <;> by_cases hy : y = v
        · subst hx; subst hy
          exact absurd rfl (hcp _ _ hxy)
        · simp only [c', hx, hy, if_true, if_false]
          exact fun h => hno y (Or.inr (hx ▸ hxy)) h.symm
        · simp only [c', hx, hy, if_true, if_false]
          exact fun h => hno x (Or.inl (hy ▸ hxy)) h
        · simp only [c', hx, hy, if_false]
          exact hcp x y hxy
      have hlt : ∑ i, (c' i : ℕ) < ∑ i, (c i : ℕ) := by
        apply Finset.sum_lt_sum
        · intro i _
          by_cases hi : i = v
          · simp only [c', hi, if_true]
            exact le_of_lt (Fin.lt_def.1 hk)
          · simp only [c', hi, if_false, le_refl]
        · refine ⟨v, Finset.mem_univ _, ?_⟩
          simp only [c', if_true]
          exact Fin.lt_def.1 hk
      have := hmin c' hprop
      omega
    refine ⟨(List.finRange n).mergeSort (fun a b => decide (c a ≤ c b)), c, ?_, ?_, hcp, ?_⟩
    · exact (List.nodup_finRange n).perm (List.mergeSort_perm _ _).symm
    · intro v; simp
    · intro v k hk
      obtain ⟨u, hu1, hu2⟩ := key v k hk
      refine ⟨u, hu1, hu2, PEqualNP.Outside.L_lib_24495.aux1 n c u v (hu2 ▸ hk)⟩
  · rintro ⟨ord, c, _, _, hc, _⟩
    exact ⟨c, hc⟩
