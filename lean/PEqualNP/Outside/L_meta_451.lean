import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_451

lemma decode {m K u v p z : ℕ} (hK : 0 < K) (hv : v < m) (hp1 : 1 ≤ p) (hp2 : p ≤ K)
    (hz : z + 1 = m + K * (u * m + v) + p) :
    m ≤ z ∧ (z - m) / K = u * m + v ∧ (z - m) % K = p - 1 ∧
      (u * m + v) / m = u ∧ (u * m + v) % m = v := by
  have hm : 0 < m := by omega
  have hmz : m ≤ z := by
    generalize K * (u * m + v) = T at hz
    omega
  have h1 : (z - m) / K = u * m + v ∧ (z - m) % K = p - 1 := by
    rw [Nat.div_mod_unique hK]
    constructor
    · generalize K * (u * m + v) = T at hz ⊢
      omega
    · omega
  have h2 : (u * m + v) / m = u ∧ (u * m + v) % m = v := by
    rw [Nat.div_mod_unique hm]
    exact ⟨by ring, hv⟩
  exact ⟨hmz, h1.1, h1.2, h2.1, h2.2⟩

lemma internal_lt {m k : ℕ} (u v : Fin m) {i : ℕ} (hi : i < 2 * k) :
    m + 2 * k * (u.val * m + v.val) + i < m + 2 * k * (m * m) := by
  have hu : u.val + 1 ≤ m := u.isLt
  have hv : v.val < m := v.isLt
  have huv : u.val * m + v.val + 1 ≤ m * m := by
    calc
      u.val * m + v.val + 1 ≤ u.val * m + m := by omega
      _ = (u.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m hu
  calc
    m + 2 * k * (u.val * m + v.val) + i <
        m + 2 * k * (u.val * m + v.val) + 2 * k := by omega
    _ = m + 2 * k * (u.val * m + v.val + 1) := by ring
    _ ≤ m + 2 * k * (m * m) := Nat.add_le_add_left (Nat.mul_le_mul_left _ huv) _

lemma mul_add_inj {d a b i j : ℕ} (hi : i < d) (hj : j < d)
    (h : d * a + i = d * b + j) : a = b ∧ i = j := by
  have hab : a = b := by
    rcases lt_trichotomy a b with hab | hab | hba
    · have hmul := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hab)
      simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hmul
      omega
    · exact hab
    · have hmul := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hba)
      simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hmul
      omega
  subst b
  exact ⟨rfl, Nat.add_left_cancel h⟩

theorem inner_deg_two :
    ∀ (m k : ℕ) (H : SimpleGraph (Fin m)) (Q : Fin m → Fin m → ℕ → Fin (m + 2 * k * (m * m)) → Prop) (S : SimpleGraph (Fin (m + 2 * k * (m * m)))), 1 ≤ k → (∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))), Q u v p x ↔ (p = 0 ∧ x.val = u.val) ∨ (p = 2 * k + 1 ∧ x.val = v.val) ∨ (1 ≤ p ∧ p ≤ 2 * k ∧ x.val + 1 = m + 2 * k * (u.val * m + v.val) + p)) → (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y ↔ ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧ ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x))) → ∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))), u < v → H.Adj u v → 1 ≤ p → p ≤ 2 * k → Q u v p x → (S.neighborSet x).ncard = 2 := by
  intro m k H Q S hk hQ hS u v p x huv hadj hp1 hp2 hQx
  rcases (hQ u v p x).1 hQx with ⟨h0, _⟩ | ⟨hhi, _⟩ | ⟨_, _, hxval⟩
  · omega
  · omega
  · have hmz : m ≤ x.val := by
      generalize 2 * k * (u.val * m + v.val) = T at hxval
      omega
    -- Upper bound: at most 2 neighbors (same argument as L_meta_460)
    have hle : (S.neighborSet x).ncard ≤ 2 := by
      have hsub : S.neighborSet x ⊆
          {w | w.val = if (x.val - m) % (2 * k) = 0 then (x.val - m) / (2 * k) / m
            else x.val - 1} ∪
          {w | w.val = if (x.val - m) % (2 * k) + 1 = 2 * k then (x.val - m) / (2 * k) % m
            else x.val + 1} := by
        intro w hw
        rw [SimpleGraph.mem_neighborSet] at hw
        obtain ⟨u', v', huv', -, p', hp', h⟩ := (hS x w).1 hw
        have hu' := u'.isLt
        have hv' := v'.isLt
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        rcases h with ⟨hz, hw'⟩ | ⟨hw', hz⟩
        · rw [hQ] at hz hw'
          rcases hz with ⟨-, hz⟩ | ⟨-, hz⟩ | ⟨hp1', hp2', hz⟩
          · omega
          · omega
          · obtain ⟨-, hb, hr, -, hbv⟩ := decode (by omega) hv' hp1' hp2' hz
            right
            rw [hr, hb, hbv]
            rcases hw' with ⟨h0, -⟩ | ⟨h1, hw'⟩ | ⟨-, h2, hw'⟩
            · omega
            · rw [if_pos (by omega)]; exact hw'
            · rw [if_neg (by omega)]
              generalize 2 * k * (u'.val * m + v'.val) = T at hz hw'
              omega
        · rw [hQ] at hz hw'
          rcases hz with ⟨-, hz⟩ | ⟨-, hz⟩ | ⟨hp1', hp2', hz⟩
          · omega
          · omega
          · obtain ⟨-, hb, hr, hbu, -⟩ := decode (by omega) hv' hp1' hp2' hz
            left
            rw [hr, hb, hbu]
            rcases hw' with ⟨h0, hw'⟩ | ⟨h1, -⟩ | ⟨h1, -, hw'⟩
            · rw [if_pos (by omega)]; exact hw'
            · omega
            · rw [if_neg (by omega)]
              generalize 2 * k * (u'.val * m + v'.val) = T at hz hw'
              omega
      have hone : ∀ c : ℕ, ({w | w.val = c} : Set (Fin (m + 2 * k * (m * m)))).ncard ≤ 1 := by
        intro c
        rw [Set.ncard_le_one]
        intro a ha b hb
        simp only [Set.mem_ofPred_eq] at ha hb
        exact Fin.ext (ha.trans hb.symm)
      calc (S.neighborSet x).ncard ≤ _ := Set.ncard_le_ncard hsub
        _ ≤ _ := Set.ncard_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (hone _) (hone _)
    -- Lower bound: construct explicit distinct predecessors y1 (at p - 1) and y2 (at p + 1)
    have hlt_tot : ∀ q : ℕ, 1 ≤ q → q ≤ 2 * k →
        m + 2 * k * (u.val * m + v.val) + q - 1 < m + 2 * k * (m * m) := by
      intro q hq1 hq2
      have := internal_lt (k := k) u v (i := q - 1) (by omega)
      omega
    have hex : ∀ q : ℕ, q ≤ 2 * k + 1 → ∃ y : Fin (m + 2 * k * (m * m)), Q u v q y := by
      intro q hq
      by_cases hq0 : q = 0
      · exact ⟨⟨u.val, by have := u.isLt; omega⟩, (hQ u v q _).2 (Or.inl ⟨hq0, rfl⟩)⟩
      · by_cases hqtop : q = 2 * k + 1
        · exact ⟨⟨v.val, by have := v.isLt; omega⟩, (hQ u v q _).2 (Or.inr (Or.inl ⟨hqtop, rfl⟩))⟩
        · refine ⟨⟨m + 2 * k * (u.val * m + v.val) + q - 1, hlt_tot q (by omega) (by omega)⟩,
            (hQ u v q _).2 (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))⟩
          show m + 2 * k * (u.val * m + v.val) + q - 1 + 1 = m + 2 * k * (u.val * m + v.val) + q
          omega
    obtain ⟨y1, hy1⟩ := hex (p - 1) (by omega)
    obtain ⟨y2, hy2⟩ := hex (p + 1) (by omega)
    have hadj1 : S.Adj x y1 :=
      (hS x y1).2 ⟨u, v, huv, hadj, p - 1, by omega,
        Or.inr ⟨hy1, by rw [show p - 1 + 1 = p by omega]; exact hQx⟩⟩
    have hadj2 : S.Adj x y2 :=
      (hS x y2).2 ⟨u, v, huv, hadj, p, hp2, Or.inl ⟨hQx, hy2⟩⟩
    have hne : y1 ≠ y2 := by
      intro heq
      have hval : y1.val = y2.val := congrArg Fin.val heq
      have huv' : u.val < v.val := huv
      have hlo : m ≤ m + 2 * k * (u.val * m + v.val) := Nat.le_add_right _ _
      have hv := v.isLt
      rcases (hQ u v (p - 1) y1).1 hy1 with ⟨h1, hy1v⟩ | ⟨h1, hy1v⟩ | ⟨h1a, h1b, hy1v⟩ <;>
        rcases (hQ u v (p + 1) y2).1 hy2 with ⟨h2, hy2v⟩ | ⟨h2, hy2v⟩ | ⟨h2a, h2b, hy2v⟩ <;>
        omega
    have hpair : ({y1, y2} : Set (Fin (m + 2 * k * (m * m)))) ⊆ S.neighborSet x := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact (SimpleGraph.mem_neighborSet _ _ _).2 hadj1
      · exact (SimpleGraph.mem_neighborSet _ _ _).2 hadj2
    have hge : 2 ≤ (S.neighborSet x).ncard := by
      have h1 := Set.ncard_le_ncard hpair (Set.toFinite _)
      rw [Set.ncard_pair hne] at h1
      exact h1
    omega

end PEqualNP.Outside.L_meta_451

theorem PEqualNP.Outside.L_meta_451 :
    ∀ (m k : ℕ) (H : SimpleGraph (Fin m)) (Q : Fin m → Fin m → ℕ → Fin (m + 2 * k * (m * m)) → Prop) (S : SimpleGraph (Fin (m + 2 * k * (m * m)))), 1 ≤ k → (∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))), Q u v p x ↔ (p = 0 ∧ x.val = u.val) ∨ (p = 2 * k + 1 ∧ x.val = v.val) ∨ (1 ≤ p ∧ p ≤ 2 * k ∧ x.val + 1 = m + 2 * k * (u.val * m + v.val) + p)) → (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y ↔ ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧ ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x))) → ∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))), u < v → H.Adj u v → 1 ≤ p → p ≤ 2 * k → Q u v p x → (S.neighborSet x).ncard = 2 :=
  PEqualNP.Outside.L_meta_451.inner_deg_two
