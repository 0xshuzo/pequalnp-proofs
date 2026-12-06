import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_320

theorem listSumRange (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

theorem core (N : ℕ) (a : ℕ → ℕ → Bool) (hs : ∀ i j, a i j = a j i)
    (hl : ∀ i, a i i = false)
    (tf : ∀ i < N, ∀ j < N, ∀ k < N, i ≠ j → j ≠ k → i ≠ k → a i j = true →
      a j k = true → a i k = true → False)
    (x : ℕ) (hx : x < N)
    (hmax : ∀ i < N, ∑ j ∈ Finset.range N, (a i j).toNat ≤
      ∑ j ∈ Finset.range N, (a x j).toNat) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (if i < j then (a i j).toNat else 0)
      ≤ (N - ∑ j ∈ Finset.range N, (a x j).toNat) * ∑ j ∈ Finset.range N, (a x j).toNat := by
  set D := ∑ j ∈ Finset.range N, (a x j).toNat with hD
  set c : ℕ → ℕ := fun i => if a x i = true then 0 else 1 with hc
  set f : ℕ → ℕ → ℕ := fun i j => if i < j then (a i j).toNat else 0 with hf
  have step1 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i j ≤
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (c i * f i j + c j * f i j) := by
    apply Finset.sum_le_sum; intro i hi; apply Finset.sum_le_sum; intro j hj
    simp only [Finset.mem_range] at hi hj
    simp only [hf, hc]
    by_cases hij : i < j
    · simp only [hij, ite_true]
      cases hb : a i j
      · simp
      · cases hxi : a x i <;> cases hxj : a x j <;> simp
        exfalso
        have hxi' : x ≠ i := by rintro rfl; rw [hl] at hxi; exact absurd hxi (by simp)
        have hxj' : x ≠ j := by rintro rfl; rw [hl] at hxj; exact absurd hxj (by simp)
        exact tf x hx i hi j hj hxi' (by omega) hxj' hxi hb hxj
    · simp [hij]
  have step2 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (c i * f i j + c j * f i j) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (c i * (f i j + f j i)) := by
    simp only [Finset.sum_add_distrib, mul_add]
    congr 1
    exact Finset.sum_comm
  have step3 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (c i * (f i j + f j i)) ≤
      ∑ i ∈ Finset.range N, c i * D := by
    apply Finset.sum_le_sum; intro i hi
    rw [← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    refine le_trans ?_ (hmax i (Finset.mem_range.mp hi))
    apply Finset.sum_le_sum; intro j _
    simp only [hf]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, not_lt.mpr h.le, hs i j]
  have step4 : ∑ i ∈ Finset.range N, c i + D = N := by
    rw [hD, ← Finset.sum_add_distrib]
    have : ∀ i ∈ Finset.range N, c i + (a x i).toNat = 1 := by
      intro i _; simp only [hc]; cases a x i <;> simp
    rw [Finset.sum_congr rfl this]; simp
  calc _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i j := rfl
    _ ≤ ∑ i ∈ Finset.range N, c i * D := step1.trans (step2 ▸ step3)
    _ = (∑ i ∈ Finset.range N, c i) * D := by rw [Finset.sum_mul]
    _ = (N - D) * D := by congr 1; omega

end PEqualNP.Outside.L_clb_320

theorem PEqualNP.Outside.L_clb_320 :
∀ (n : Nat), 3 ≤ n → ∀ adj : Nat → Nat → Bool,
  (∀ i j, adj i j = adj j i) → (∀ i, adj i i = false) →
  let vertices := List.range (8*n)
  let degree := fun i => (vertices.map (fun j => (adj i j).toNat)).sum
  let edges := (vertices.map (fun i =>
    (vertices.map (fun j => if i < j then (adj i j).toNat else 0)).sum)).sum
  (∃ s < 8*n, 5*n ≤ degree s) →
  edges = ((8*n)*(8*n-1)/2)/2 →
  ∃ i < 8*n, ∃ j < 8*n, ∃ k < 8*n,
    i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ adj i j = true ∧ adj j k = true ∧ adj i k = true := by
  intro n hn adj hs hl vertices degree edges hdeg hE
  by_contra hno
  have tf : ∀ i < 8*n, ∀ j < 8*n, ∀ k < 8*n, i ≠ j → j ≠ k → i ≠ k → adj i j = true →
      adj j k = true → adj i k = true → False := by
    intro i hi j hj k hk h1 h2 h3 h4 h5 h6
    exact hno ⟨i, hi, j, hj, k, hk, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨s, hsN, hsd⟩ := hdeg
  simp only [degree, vertices, PEqualNP.Outside.L_clb_320.listSumRange] at hsd
  have hne : (Finset.range (8*n)).Nonempty := ⟨s, Finset.mem_range.mpr hsN⟩
  obtain ⟨x, hxm, hxmax⟩ := Finset.exists_max_image (Finset.range (8*n))
    (fun i => ∑ j ∈ Finset.range (8*n), (adj i j).toNat) hne
  have hx := Finset.mem_range.mp hxm
  have key := PEqualNP.Outside.L_clb_320.core (8*n) adj hs hl tf x hx (fun i hi => hxmax i (Finset.mem_range.mpr hi))
  have hE' : edges = ∑ i ∈ Finset.range (8*n), ∑ j ∈ Finset.range (8*n),
      (if i < j then (adj i j).toNat else 0) := by
    simp only [edges, vertices, PEqualNP.Outside.L_clb_320.listSumRange]
  rw [hE'] at hE
  set D := ∑ j ∈ Finset.range (8*n), (adj x j).toNat with hD
  have hDs : 5*n ≤ D := le_trans hsd (hxmax s (Finset.mem_range.mpr hsN))
  have hDN : D ≤ 8*n := by
    calc D ≤ ∑ j ∈ Finset.range (8*n), 1 :=
          Finset.sum_le_sum (fun j _ => by cases adj x j <;> simp)
      _ = 8*n := by simp
  have hval : (8*n)*(8*n-1)/2/2 = 16*n*n - 2*n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 : 8*(k+1) - 1 = 8*k+7 := by omega
    have h2 : 16*(k+1)*(k+1) - 2*(k+1) = 16*k*k + 30*k + 14 := by
      have : 2*(k+1) ≤ 16*(k+1)*(k+1) := by nlinarith
      zify [this]; ring
    rw [h1, h2]
    have h3 : 8*(k+1)*(8*k+7) = (16*k*k+30*k+14)*2*2 := by ring
    rw [h3, Nat.mul_div_cancel _ (by norm_num), Nat.mul_div_cancel _ (by norm_num)]
  rw [hval] at hE
  obtain ⟨r, hr⟩ : ∃ r, r = 8*n - D := ⟨_, rfl⟩
  rw [← hr] at key
  have hrD : r + D = 8*n := by omega
  have hb : r * D ≤ 15*n*n := by nlinarith
  have h2n : 2*n ≤ 16*n*n := by nlinarith
  have : 16*n*n - 2*n > 15*n*n := by
    have : n*n ≥ 3*n := by nlinarith
    have q1 : 16*n*n = 16*(n*n) := by ring
    have q2 : 15*n*n = 15*(n*n) := by ring
    omega
  have e1 : ∑ i ∈ Finset.range (8*n), ∑ j ∈ Finset.range (8*n),
      (if i < j then (adj i j).toNat else 0) = 16*n*n - 2*n := hE
  have e2 : ∑ i ∈ Finset.range (8*n), ∑ j ∈ Finset.range (8*n),
      (if i < j then (adj i j).toNat else 0) ≤ r * D := key
  omega
