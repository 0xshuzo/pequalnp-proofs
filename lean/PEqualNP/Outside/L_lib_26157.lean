import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26157

theorem theta_mono (θ ρ : ℕ → ℕ)
    (st : ∀ t, (θ (t+1) = θ t + 1 ∧ ρ (t+1) = ρ t) ∨
      (θ (t+1) = θ t ∧ (ρ (t+1) = ρ t + 1 ∨ ρ (t+1) + 1 = ρ t))) :
    ∀ t, θ 0 ≤ θ t := by
  intro t
  induction t with
  | zero => exact le_refl _
  | succ t ih => rcases st t with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem above_col (θ ρ : ℕ → ℕ)
    (st : ∀ t, (θ (t+1) = θ t + 1 ∧ ρ (t+1) = ρ t) ∨
      (θ (t+1) = θ t ∧ (ρ (t+1) = ρ t + 1 ∨ ρ (t+1) + 1 = ρ t)))
    (c x : ℕ) (h0 : θ 0 < c)
    (H1 : ∀ s, θ s + 1 = c → x < ρ s) (H2 : ∀ s, θ s = c → ρ s ≠ x) :
    ∀ s, θ s = c → x < ρ s := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    intro h
    rcases st s with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · rw [h2]; exact H1 s (by omega)
    · have := ih (by omega); omega
    · have := ih (by omega); have := H2 (s+1) h; omega

theorem below (θA ρA θB ρB : ℕ → ℕ)
    (stA : ∀ t, (θA (t+1) = θA t + 1 ∧ ρA (t+1) = ρA t) ∨
      (θA (t+1) = θA t ∧ (ρA (t+1) = ρA t + 1 ∨ ρA (t+1) + 1 = ρA t)))
    (stB : ∀ t, (θB (t+1) = θB t + 1 ∧ ρB (t+1) = ρB t) ∨
      (θB (t+1) = θB t ∧ (ρB (t+1) = ρB t + 1 ∨ ρB (t+1) + 1 = ρB t)))
    (h0 : θA 0 < θB 0) (hB0 : ρB 0 = 0)
    (disj : ∀ s t, θA s = θB t → ρA s ≠ ρB t) :
    ∀ t s, θA s = θB t → ρB t < ρA s := by
  intro t
  induction t with
  | zero => intro s h; have := disj s 0 h; omega
  | succ t ih =>
    intro s h
    have hm := theta_mono θB ρB stB t
    rcases stB t with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · have := above_col θA ρA stA (θB t + 1) (ρB t) (by omega)
        (fun s' hs' => ih s' (by omega))
        (fun s' hs' => by have := disj s' (t+1) (by omega); omega) s (by omega)
      omega
    · have := ih s (by omega); have := disj s (t+1) h; omega
    · have := ih s (by omega); omega

theorem reach (k m : ℕ) (θ ρ : ℕ → ℕ)
    (bd : ∀ t, ρ t < k)
    (st : ∀ t, (θ (t+1) = θ t + 1 ∧ ρ (t+1) = ρ t) ∨
      (θ (t+1) = θ t ∧ ((ρ (t+1) = ρ t + 1 ∧ θ t % m % 2 = 0) ∨
        (ρ (t+1) + 1 = ρ t ∧ θ t % m % 2 = 1)))) :
    ∀ n, ∃ t, θ t = θ 0 + n := by
  have adv : ∀ t, ∃ t', θ t' = θ t + 1 := by
    intro t
    by_contra hne
    push_neg at hne
    have hc : ∀ i, θ (t + i) = θ t := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rcases st (t + i) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd (by rw [h1, ih]) (hne (t + i + 1))
        · show θ (t + i + 1) = θ t
          rw [h1, ih]
    rcases Nat.mod_two_eq_zero_or_one (θ t % m) with hp | hp
    · have : ∀ i, ρ (t + i) = ρ t + i := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih =>
          rcases st (t + i) with ⟨h1, _⟩ | ⟨h1, ⟨h2, _⟩ | ⟨_, h3⟩⟩
          · have := hc (i+1); rw [← add_assoc] at this; have := hc i; omega
          · show ρ (t + i + 1) = ρ t + (i + 1)
            rw [h2, ih]; omega
          · rw [hc i] at h3; omega
      have := this k; have := bd (t + k); omega
    · have : ∀ i, ρ (t + i) + i = ρ t := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih =>
          rcases st (t + i) with ⟨h1, _⟩ | ⟨h1, ⟨_, h3⟩ | ⟨h2, _⟩⟩
          · have := hc (i+1); rw [← add_assoc] at this; have := hc i; omega
          · rw [hc i] at h3; omega
          · show ρ (t + i + 1) + (i + 1) = ρ t
            omega
      have := this (ρ t + 1); omega
  intro n
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ht'⟩ := adv t
    exact ⟨t', by omega⟩

theorem divmod (m i j : ℕ) (hj : j < m) : (i * m + j) / m = i ∧ (i * m + j) % m = j := by
  have hm : 0 < m := by omega
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem one_step (N : List (List ℕ)) (k m : ℕ) (hm : 2 ≤ m)
    (hN : ∀ i j y : ℕ, i < k → j < m → y ∈ N.getD (i * m + j) [] →
       (y = i * m + (j + 1) % m ∨ (j % 2 = 0 ∧ i + 1 < k ∧ y = (i + 1) * m + j) ∨
        (j % 2 = 1 ∧ 1 ≤ i ∧ y + m = i * m + j)))
    (v y : ℕ) (hv : v / m < k) (hy : y ∈ N.getD v []) :
    y / m < k ∧
    ((y / m = v / m ∧ y % m = (v % m + 1) % m ∧ y % m ≠ v % m) ∨
     (y % m = v % m ∧ ((y / m = v / m + 1 ∧ v % m % 2 = 0) ∨
       (y / m + 1 = v / m ∧ v % m % 2 = 1)))) := by
  have hm0 : 0 < m := by omega
  have hvm : v / m * m + v % m = v := Nat.div_add_mod' v m
  have hj : v % m < m := Nat.mod_lt v hm0
  rw [← hvm] at hy
  rcases hN (v / m) (v % m) y hv hj hy with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hj' : (v % m + 1) % m < m := Nat.mod_lt _ hm0
    obtain ⟨e1, e2⟩ := divmod m (v / m) _ hj'
    rw [← h] at e1 e2
    refine ⟨by omega, Or.inl ⟨e1, e2, ?_⟩⟩
    rw [e2]
    by_cases hlt : v % m + 1 < m
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have : v % m + 1 = m := by omega
      rw [this, Nat.mod_self]; omega
  · obtain ⟨e1, e2⟩ := divmod m (v / m + 1) _ hj
    rw [← h3] at e1 e2
    exact ⟨by omega, Or.inr ⟨e2, Or.inl ⟨e1, h1⟩⟩⟩
  · have hi : v / m = (v / m - 1) + 1 := by omega
    have hy' : y = (v / m - 1) * m + v % m := by
      have : v / m * m = (v / m - 1) * m + m := by
        conv_lhs => rw [hi]
        rw [add_mul, one_mul]
      omega
    obtain ⟨e1, e2⟩ := divmod m (v / m - 1) _ hj
    rw [← hy'] at e1 e2
    exact ⟨by omega, Or.inr ⟨e2, Or.inr ⟨by omega, h1⟩⟩⟩

def lift (m L : ℕ) (W : ℕ → ℕ) : ℕ → ℕ
  | 0 => L
  | t + 1 => if W (t + 1) % m = W t % m then lift m L W t else lift m L W t + 1

theorem good (N : List (List ℕ)) (k m : ℕ) (hm : 2 ≤ m)
    (hN : ∀ i j y : ℕ, i < k → j < m → y ∈ N.getD (i * m + j) [] →
       (y = i * m + (j + 1) % m ∨ (j % 2 = 0 ∧ i + 1 < k ∧ y = (i + 1) * m + j) ∨
        (j % 2 = 1 ∧ 1 ≤ i ∧ y + m = i * m + j)))
    (hk : 0 < k) (W : ℕ → ℕ) (hW0 : W 0 < m) (hW : ∀ t, W (t + 1) ∈ N.getD (W t) [])
    (L : ℕ) (hL : L % m = W 0 % m) :
    (∀ t, lift m L W t % m = W t % m) ∧ (∀ t, W t / m < k) ∧
    (∀ t, (lift m L W (t+1) = lift m L W t + 1 ∧ W (t+1) / m = W t / m) ∨
      (lift m L W (t+1) = lift m L W t ∧
        ((W (t+1) / m = W t / m + 1 ∧ lift m L W t % m % 2 = 0) ∨
         (W (t+1) / m + 1 = W t / m ∧ lift m L W t % m % 2 = 1)))) := by
  have inv : ∀ t, lift m L W t % m = W t % m ∧ W t / m < k := by
    intro t
    induction t with
    | zero =>
      refine ⟨hL, ?_⟩
      rw [Nat.div_eq_of_lt hW0]; exact hk
    | succ t ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨hb, hc⟩ := one_step N k m hm hN (W t) (W (t+1)) h2 (hW t)
      refine ⟨?_, hb⟩
      simp only [lift]
      rcases hc with ⟨_, e2, e3⟩ | ⟨e1, _⟩
      · rw [if_neg e3, Nat.add_mod, h1, e2]
        rw [Nat.mod_eq_of_lt (show 1 < m by omega)]
      · rw [if_pos e1, h1, e1]
  refine ⟨fun t => (inv t).1, fun t => (inv t).2, ?_⟩
  intro t
  obtain ⟨h1, h2⟩ := inv t
  obtain ⟨_, hc⟩ := one_step N k m hm hN (W t) (W (t+1)) h2 (hW t)
  simp only [lift]
  rcases hc with ⟨e1, _, e3⟩ | ⟨e1, e4⟩
  · left; rw [if_neg e3]; exact ⟨rfl, e1⟩
  · right; rw [if_pos e1, h1]; exact ⟨rfl, e4⟩

theorem main : (
  ∀ (N : List (List ℕ)) (k m a b : ℕ),
    0 < k → a < m → b < m → a ≠ b →
    (∀ i j y : ℕ, i < k → j < m → y ∈ N.getD (i * m + j) [] →
       (y = i * m + (j + 1) % m ∨ (j % 2 = 0 ∧ i + 1 < k ∧ y = (i + 1) * m + j) ∨
        (j % 2 = 1 ∧ 1 ≤ i ∧ y + m = i * m + j))) →
    ¬ (∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N k m a b hk ha hb hab hN ⟨p, q, hp0, hq0, hst, hdisj⟩
  have hm : 2 ≤ m := by omega
  have hm0 : 0 < m := by omega
  set b' := if a < b then b else b + m with hb'
  have hb'1 : a < b' ∧ b' < a + m ∧ b' % m = b := by
    rw [hb']
    split_ifs with h
    · exact ⟨h, by omega, Nat.mod_eq_of_lt hb⟩
    · refine ⟨by omega, by omega, ?_⟩
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  obtain ⟨pi, pb, pst⟩ := good N k m hm hN hk p (by omega) (fun t => (hst t).1) a
    (by rw [hp0])
  obtain ⟨qi, qb, qst⟩ := good N k m hm hN hk q (by omega) (fun t => (hst t).2) b'
    (by rw [hq0, Nat.mod_eq_of_lt hb]; exact hb'1.2.2)
  set θp := lift m a p with hθp
  set θq := lift m b' q with hθq
  have weak : ∀ (θ ρ : ℕ → ℕ), (∀ t, (θ (t+1) = θ t + 1 ∧ ρ (t+1) = ρ t) ∨
      (θ (t+1) = θ t ∧ ((ρ (t+1) = ρ t + 1 ∧ θ t % m % 2 = 0) ∨
        (ρ (t+1) + 1 = ρ t ∧ θ t % m % 2 = 1)))) →
      ∀ t, (θ (t+1) = θ t + 1 ∧ ρ (t+1) = ρ t) ∨
      (θ (t+1) = θ t ∧ (ρ (t+1) = ρ t + 1 ∨ ρ (t+1) + 1 = ρ t)) := by
    intro θ ρ h t
    rcases h t with h1 | ⟨h1, ⟨h2, _⟩ | ⟨h2, _⟩⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h1, Or.inr h2⟩
  have pw := weak θp (fun t => p t / m) pst
  have qw := weak θq (fun t => q t / m) qst
  have same : ∀ s t, p s % m = q t % m → p s / m = q t / m → False := by
    intro s t h1 h2
    apply hdisj s t
    rw [← Nat.div_add_mod' (p s) m, ← Nat.div_add_mod' (q t) m, h1, h2]
  have θp0 : θp 0 = a := rfl
  have θq0 : θq 0 = b' := rfl

  have B1 := below θp (fun t => p t / m) θq (fun t => q t / m) pw qw
    (by rw [θp0, θq0]; exact hb'1.1) (by simp only [hq0]; exact Nat.div_eq_of_lt hb)
    (fun s t h e => same s t (by rw [← pi s, ← qi t, h]) e)

  have pw' : ∀ t, ((θp (t+1) + m) = (θp t + m) + 1 ∧ p (t+1) / m = p t / m) ∨
      ((θp (t+1) + m) = (θp t + m) ∧ (p (t+1) / m = p t / m + 1 ∨ p (t+1) / m + 1 = p t / m)) := by
    intro t
    rcases pw t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by omega, h2⟩
    · right; exact ⟨by omega, h2⟩
  have B2 := below θq (fun t => q t / m) (fun t => θp t + m) (fun t => p t / m) qw pw'
    (by simp only [θq0, θp0]; omega) (by simp only [hp0]; exact Nat.div_eq_of_lt ha)
    (fun s t h e => same t s (by rw [← pi t, ← qi s, h, Nat.add_mod_right]) e.symm)
  have Rp := reach k m θp (fun t => p t / m) pb pst
  have Rq := reach k m θq (fun t => q t / m) qb qst
  have claim : ∀ j, ∃ t, θq t = a + m + j * m ∧ j ≤ q t / m := by
    intro j
    induction j with
    | zero =>
      obtain ⟨t, ht⟩ := Rq (a + m - b')
      exact ⟨t, by rw [ht, θq0]; omega, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨t, ht, hj⟩ := ih
      obtain ⟨s, hs⟩ := Rp (m + j * m)
      rw [θp0] at hs
      have c1 := B1 t s (by rw [hs, ht]; omega)
      obtain ⟨t', ht'⟩ := Rq (a + m + (j + 1) * m - b')
      rw [θq0] at ht'
      have hle : b' ≤ a + m + (j + 1) * m := by
        have := hb'1.2.1; rw [add_mul, one_mul]; omega
      have c2 := B2 s t' (by rw [ht', hs, add_mul, one_mul]; omega)
      refine ⟨t', by rw [ht']; omega, ?_⟩
      omega
  obtain ⟨t, _, ht⟩ := claim k
  have := qb t
  omega

end PEqualNP.Outside.L_lib_26157

theorem PEqualNP.Outside.L_lib_26157 : (
  ∀ (N : List (List ℕ)) (k m a b : ℕ),
    0 < k → a < m → b < m → a ≠ b →
    (∀ i j y : ℕ, i < k → j < m → y ∈ N.getD (i * m + j) [] →
       (y = i * m + (j + 1) % m ∨ (j % 2 = 0 ∧ i + 1 < k ∧ y = (i + 1) * m + j) ∨
        (j % 2 = 1 ∧ 1 ≤ i ∧ y + m = i * m + j))) →
    ¬ (∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := PEqualNP.Outside.L_lib_26157.main
