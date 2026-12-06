import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2239_aux

theorem two_run {A B l t : Nat} {m : Fin A → Nat} {w : Fin A → Nat → Finset (Fin l)}
    (hmono : ∀ i u v, u ≤ v → v < m i → w i u ⊆ w i v)
    (hchain : ∀ (s : Nat) (idx : Fin s → Fin A) (pos : Fin s → Nat) (r : Fin s → Finset (Fin l)),
      (∀ q, pos q < m (idx q) ∧ (r q ⊆ w (idx q) (pos q) ∧ (w (idx q) (pos q)).card ≤ (r q).card + t)) →
      (∀ p q, p < q → ((idx p < idx q ∨ (idx p = idx q ∧ pos p < pos q)) ∧ r p ⊆ r q)) → s ≤ B)
    (i j : Fin A) (hij : i < j) (a b : Nat) (ha : a < m i) (hb : b < m j)
    (hbad : ((w i a) \ (w j b)).card ≤ t) : a + 1 + (m j - b) ≤ B := by
  classical
  refine hchain (a + 1 + (m j - b))
    (fun q => if q.val ≤ a then i else j)
    (fun q => if q.val ≤ a then q.val else q.val - (a+1) + b)
    (fun q => if q.val ≤ a then w i q.val ∩ w j b else w j (q.val - (a+1) + b)) ?_ ?_
  · intro q
    by_cases hq : q.val ≤ a
    · simp only [hq, ite_true]
      refine ⟨by omega, Finset.inter_subset_left, ?_⟩
      have h1 := Finset.card_inter_add_card_sdiff (w i q.val) (w j b)
      have h2 : ((w i q.val) \ (w j b)).card ≤ ((w i a) \ (w j b)).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff (hmono i _ _ hq ha) le_rfl)
      omega
    · simp only [hq, ite_false]
      have := q.isLt
      refine ⟨by omega, le_rfl, by omega⟩
  · intro p q hpq
    have hpq' : p.val < q.val := hpq
    by_cases hp : p.val ≤ a <;> by_cases hq : q.val ≤ a
    · simp only [hp, hq, ite_true]
      exact ⟨Or.inr ⟨trivial, hpq'⟩, Finset.inter_subset_inter_right (hmono i _ _ hpq'.le (by omega))⟩
    · simp only [hp, hq, ite_true, ite_false]
      have := q.isLt
      exact ⟨Or.inl hij, Finset.inter_subset_right.trans (hmono j _ _ (by omega) (by omega))⟩
    · omega
    · simp only [hp, hq, ite_false]
      have := q.isLt
      exact ⟨Or.inr ⟨trivial, by omega⟩, hmono j _ _ (by omega) (by omega)⟩

theorem run_le {A B l t : Nat} {m : Fin A → Nat} {w : Fin A → Nat → Finset (Fin l)}
    (hmono : ∀ i u v, u ≤ v → v < m i → w i u ⊆ w i v)
    (hchain : ∀ (s : Nat) (idx : Fin s → Fin A) (pos : Fin s → Nat) (r : Fin s → Finset (Fin l)),
      (∀ q, pos q < m (idx q) ∧ (r q ⊆ w (idx q) (pos q) ∧ (w (idx q) (pos q)).card ≤ (r q).card + t)) →
      (∀ p q, p < q → ((idx p < idx q ∨ (idx p = idx q ∧ pos p < pos q)) ∧ r p ⊆ r q)) → s ≤ B)
    (i : Fin A) : m i ≤ B := by
  refine hchain (m i) (fun _ => i) (fun q => q.val) (fun q => w i q.val) ?_ ?_
  · intro q
    exact ⟨q.isLt, le_rfl, Nat.le_add_right _ _⟩
  · intro p q hpq
    exact ⟨Or.inr ⟨rfl, hpq⟩, hmono i _ _ (le_of_lt hpq) q.isLt⟩

end PEqualNP.Outside.L_lib_2239_aux

open PEqualNP.Outside.L_lib_2239_aux in
theorem PEqualNP.Outside.L_lib_2239 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (A B l t : Nat) (m : Fin A → Nat) (w : Fin A → Nat → Finset (Fin l)),
  let recv := fun a r : Finset (Fin l) => r ⊆ a ∧ a.card ≤ r.card+t
  let before := fun (i j : Fin A) (u v : Nat) => i < j ∨ (i = j ∧ u < v)
  let deficit := A*B - Finset.univ.sum m
  let width := B-deficit
  (∀ i u v, u ≤ v → v < m i → w i u ⊆ w i v) →
  (∀ (s : Nat) (idx : Fin s → Fin A) (pos : Fin s → Nat) (r : Fin s → Finset (Fin l)),
    (∀ q, pos q < m (idx q) ∧ recv (w (idx q) (pos q)) (r q)) →
    (∀ p q, p < q → before (idx p) (idx q) (pos p) (pos q) ∧ r p ⊆ r q) → s ≤ B) →
  (∀ i, m i ≤ B) ∧ (deficit < B →
    ∃ start : Fin A → Nat, (∀ i, start i + width ≤ m i) ∧
      ∀ i j : Fin A, i < j → ∀ u v : Fin width, v ≤ u →
        t < ((w i (start i+u.val)).filter (fun h => h ∉ w j (start j+v.val))).card) := by
  intro A B l t m w recv before deficit width hmono hchain
  have hm : ∀ i, m i ≤ B := run_le hmono hchain
  refine ⟨hm, fun hD => ?_⟩

  have hsum : (Finset.univ.sum fun k => (B - m k)) + Finset.univ.sum m = A * B := by
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun k _ => Nat.sub_add_cancel (hm k))]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdef : deficit = Finset.univ.sum fun k => (B - m k) := by
    show A * B - Finset.univ.sum m = _
    omega
  let st : Fin A → Nat := fun i => (Finset.univ.filter (fun k => i < k)).sum fun k => (B - m k)

  have hst_le : ∀ i, st i + (B - m i) ≤ deficit := by
    intro i
    rw [hdef]
    have hnot : i ∉ Finset.univ.filter (fun k => i < k) := by simp
    show (Finset.univ.filter (fun k => i < k)).sum (fun k => B - m k) + (B - m i) ≤ _
    rw [add_comm, ← Finset.sum_insert (f := fun k => B - m k) hnot]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hst_gap : ∀ i j : Fin A, i < j → st j + (B - m j) ≤ st i := by
    intro i j hij
    have hnot : j ∉ Finset.univ.filter (fun k => j < k) := by simp
    show (Finset.univ.filter (fun k => j < k)).sum (fun k => B - m k) + (B - m j) ≤
      (Finset.univ.filter (fun k => i < k)).sum fun k => (B - m k)
    rw [add_comm, ← Finset.sum_insert (f := fun k => B - m k) hnot]
    apply Finset.sum_le_sum_of_subset
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hk
    · exact hij
    · exact lt_trans hij hk
  refine ⟨st, ?_, ?_⟩
  · intro i
    have h1 := hst_le i
    have h2 := hm i
    show st i + (B - deficit) ≤ m i
    omega
  · intro i j hij u v hvu
    have hu := u.isLt
    have hv := v.isLt
    have hvu' : v.val ≤ u.val := hvu
    have hwi : st i + u.val < m i := by
      have h1 := hst_le i; have h2 := hm i
      change u.val < B - deficit at hu
      omega
    have hwj : st j + v.val < m j := by
      have h1 := hst_le j; have h2 := hm j
      change v.val < B - deficit at hv
      omega
    by_contra hcon
    rw [not_lt] at hcon
    have hbad : ((w i (st i + u.val)) \ (w j (st j + v.val))).card ≤ t := by
      refine le_trans (Finset.card_le_card ?_) hcon
      intro x hx
      rw [Finset.mem_sdiff] at hx
      simp only [Finset.mem_filter]
      exact hx
    have key := two_run hmono hchain i j hij _ _ hwi hwj hbad
    have hg := hst_gap i j hij
    have h2 := hm j
    omega
