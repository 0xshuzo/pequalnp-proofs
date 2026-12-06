import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_26145

theorem main_proof :
  ∀ (N : List (List ℕ)) (u v : ℕ),
    (∀ w : ℕ, w < N.length → (N.getD w [] ≠ [] ∧ ∀ y : ℕ, y ∈ N.getD w [] → y < N.length)) →
    u < N.length → v < N.length →
    ((∃ A : ℕ → Bool, A u ≠ A v ∧ ∀ w : ℕ, w < N.length → ∃ y : ℕ, y ∈ N.getD w [] ∧ A y = A w) ↔
     (∃ p q : ℕ → ℕ, p 0 = u ∧ q 0 = v ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))) := by
  intro N u v hN hu hv
  constructor
  · rintro ⟨A, hAuv, hstep⟩
    have hnext : ∀ w : ℕ, w < N.length → ∃ y : ℕ, y ∈ N.getD w [] ∧ y < N.length ∧ A y = A w := by
      intro w hw
      rcases hstep w hw with ⟨y, hy, hAy⟩
      exact ⟨y, hy, (hN w hw).2 y hy, hAy⟩
    choose f hf using hnext
    let pStep : {w : ℕ // w < N.length ∧ A w = A u} → {w : ℕ // w < N.length ∧ A w = A u} :=
      fun x => ⟨f x.1 x.2.1, (hf x.1 x.2.1).2.1, (hf x.1 x.2.1).2.2.trans x.2.2⟩
    let qStep : {w : ℕ // w < N.length ∧ A w = A v} → {w : ℕ // w < N.length ∧ A w = A v} :=
      fun x => ⟨f x.1 x.2.1, (hf x.1 x.2.1).2.1, (hf x.1 x.2.1).2.2.trans x.2.2⟩
    let p : ℕ → ℕ := fun i => (pStep^[i] ⟨u, hu, rfl⟩).1
    let q : ℕ → ℕ := fun i => (qStep^[i] ⟨v, hv, rfl⟩).1
    refine ⟨p, q, rfl, rfl, ?_, ?_⟩
    · intro i
      constructor
      · simp only [p, Function.iterate_succ_apply']
        exact (hf (pStep^[i] ⟨u, hu, rfl⟩).1 (pStep^[i] ⟨u, hu, rfl⟩).2.1).1
      · simp only [q, Function.iterate_succ_apply']
        exact (hf (qStep^[i] ⟨v, hv, rfl⟩).1 (qStep^[i] ⟨v, hv, rfl⟩).2.1).1
    · intro i j heq
      have hpu : A (p i) = A u := (pStep^[i] ⟨u, hu, rfl⟩).2.2
      have hqv : A (q j) = A v := (qStep^[j] ⟨v, hv, rfl⟩).2.2
      rw [heq] at hpu
      exact hAuv (hpu.symm.trans hqv)
  · rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
    classical
    let A : ℕ → Bool := fun w =>
      decide (¬ ∃ r : ℕ → ℕ, r 0 = w ∧ (∀ i : ℕ, r (i + 1) ∈ N.getD (r i) []) ∧ (∀ i j : ℕ, p i ≠ r j))
    refine ⟨A, ?_, ?_⟩
    · have hAu : A u = true := by
        simp only [A, decide_eq_true_eq]
        rintro ⟨r, hr0, _, hrdisj⟩
        exact hrdisj 0 0 (hp0.trans hr0.symm)
      have hAv : A v = false := by
        simp only [A, decide_eq_false_iff_not, not_not]
        exact ⟨q, hq0, fun i => (hstep i).2, hdisj⟩
      rw [hAu, hAv]; decide
    · intro w hw
      by_cases hAw : A w = true
      · have hno : ¬ ∃ r : ℕ → ℕ, r 0 = w ∧ (∀ i, r (i + 1) ∈ N.getD (r i) []) ∧ (∀ i j, p i ≠ r j) := by
          simpa [A] using hAw
        by_cases honp : ∃ i, p i = w
        · rcases honp with ⟨i, rfl⟩
          refine ⟨p (i + 1), (hstep i).1, ?_⟩
          rw [hAw]; simp only [A, decide_eq_true_eq]
          rintro ⟨r, hr0, _, hrdisj⟩
          exact hrdisj (i + 1) 0 hr0.symm
        · have hne := (hN w hw).1
          by_contra hall; push_neg at hall
          rcases List.exists_mem_of_ne_nil (N.getD w []) hne with ⟨y, hy⟩
          have hAyF : A y = false := by cases h : A y; rfl; exact absurd (h.trans hAw.symm) (hall y hy)
          have ⟨r, hr0, hrst, hrdisj⟩ : ∃ r : ℕ → ℕ, r 0 = y ∧ (∀ i, r (i + 1) ∈ N.getD (r i) []) ∧ (∀ i j, p i ≠ r j) := by
            simpa [A] using hAyF
          apply hno
          refine ⟨fun k => match k with | 0 => w | k + 1 => r k, rfl, ?_, ?_⟩
          · intro k; cases k with | zero => simpa [hr0] using hy | succ k => exact hrst k
          · intro i j; cases j with | zero => exact fun h => honp ⟨i, h⟩ | succ j => exact hrdisj i j
      · have hAwF : A w = false := by cases h : A w <;> simp_all
        have ⟨r, hr0, hrst, hrdisj⟩ : ∃ r : ℕ → ℕ, r 0 = w ∧ (∀ i, r (i + 1) ∈ N.getD (r i) []) ∧ (∀ i j, p i ≠ r j) := by
          simpa [A] using hAwF
        have hy : r 1 ∈ N.getD w [] := by rw [← hr0]; exact hrst 0
        refine ⟨r 1, hy, ?_⟩
        rw [hAwF]; simp only [A, decide_eq_false_iff_not, not_not]
        exact ⟨fun k => r (k + 1), rfl, fun k => hrst (k + 1), fun i j => hrdisj i (j + 1)⟩

end PEqualNP.Outside.L_lib_26145

theorem PEqualNP.Outside.L_lib_26145 :
  ∀ (N : List (List ℕ)) (u v : ℕ),
    (∀ w : ℕ, w < N.length → (N.getD w [] ≠ [] ∧ ∀ y : ℕ, y ∈ N.getD w [] → y < N.length)) →
    u < N.length → v < N.length →
    ((∃ A : ℕ → Bool, A u ≠ A v ∧ ∀ w : ℕ, w < N.length → ∃ y : ℕ, y ∈ N.getD w [] ∧ A y = A w) ↔
     (∃ p q : ℕ → ℕ, p 0 = u ∧ q 0 = v ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))) := PEqualNP.Outside.L_lib_26145.main_proof
