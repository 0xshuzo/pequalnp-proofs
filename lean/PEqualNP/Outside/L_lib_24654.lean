import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24654
open PEqualNP.UniformTemplate

theorem adj_symm (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

theorem adj_ne {m u v : Nat} (h : adj m u v = true) : u ≠ v := by
  rintro rfl
  simp [adj] at h

theorem encode3 (col : ℕ → ℕ) (hcol : ∀ i, col i < 3) :
    ∀ n, ∃ c < 3 ^ n, ∀ i < n, dig 3 c (i + 1) = col i := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c, hc, hdig⟩ := ih
    refine ⟨c + col n * 3 ^ n, ?_, fun i hi => ?_⟩
    · have : col n ≤ 2 := by have := hcol n; omega
      have : (col n + 1) * 3 ^ n ≤ 3 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      rw [pow_succ']
      omega
    · unfold dig
      simp only [Nat.add_sub_cancel]
      by_cases hin : i = n
      · subst hin
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add,
          Nat.mod_eq_of_lt (hcol i)]
      · have hilt : i < n := by omega
        have hpow : 3 ^ n = 3 ^ i * 3 ^ (n - i) := by rw [← pow_add]; congr 1; omega
        have hpow2 : 3 ^ (n - i) = 3 * 3 ^ (n - i - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hpow, ← mul_assoc, mul_comm (col n) (3 ^ i), mul_assoc,
          Nat.add_mul_div_left _ _ (by positivity), hpow2, ← mul_assoc, mul_comm (col n) 3, mul_assoc,
          Nat.add_mul_mod_self_left]
        exact hdig i hilt

theorem threeCol_of_col (n m : Nat) (col : ℕ → ℕ) (hcol : ∀ i, col i < 3)
    (hv : ∀ u v, u < n → v < n → adj m u v = true → col u ≠ col v) : threeCol n m = true := by
  obtain ⟨c, hc, hdig⟩ := encode3 col hcol n
  unfold threeCol
  rw [List.any_eq_true]
  refine ⟨c, List.mem_range.mpr hc, ?_⟩
  simp only [List.all_eq_true, List.mem_range]
  intro u hu v hv'
  cases hadj : adj m u v
  · rfl
  · rw [hdig u hu, hdig v hv']
    have := hv u v hu hv' hadj
    simp [this]

theorem col_of_threeCol (n m : Nat) (h : threeCol n m = true) :
    ∃ col : ℕ → ℕ, (∀ i, col i < 3) ∧ ∀ u v, u < n → v < n → adj m u v = true → col u ≠ col v := by
  unfold threeCol at h
  rw [List.any_eq_true] at h
  obtain ⟨c, _, hc⟩ := h
  simp only [List.all_eq_true, List.mem_range] at hc
  refine ⟨fun u => dig 3 c (u + 1), fun i => Nat.mod_lt _ (by omega), ?_⟩
  intro u v hu hv hadj e
  have := hc u hu v hv
  rw [hadj] at this
  simp [e] at this

theorem ex_lead (m v : Nat) : ∃ u, u ≤ v ∧ (u = v ∨ adj m u v = false) := ⟨v, le_rfl, Or.inl rfl⟩

noncomputable def ldr (m v : Nat) : Nat := by
  classical exact Nat.find (ex_lead m v)

theorem ldr_spec (m v : Nat) : ldr m v ≤ v ∧ (ldr m v = v ∨ adj m (ldr m v) v = false) := by
  classical
  have := Nat.find_spec (ex_lead m v)
  unfold ldr
  convert this

theorem ldr_min (m v u : Nat) (hu : u < ldr m v) : ¬ (u ≤ v ∧ (u = v ∨ adj m u v = false)) := by
  classical
  have : u < Nat.find (ex_lead m v) := by unfold ldr at hu; convert hu
  exact Nat.find_min (ex_lead m v) this

section main
variable (n m : Nat)
  (htr : ∀ u v w : ℕ, u < n → v < n → w < n → u ≠ v → v ≠ w → u ≠ w →
    adj m u v = false → adj m v w = false → adj m u w = false)

include htr

theorem ldr_lead (v : Nat) (hv : v < n) : ∀ u, u < ldr m v → adj m u (ldr m v) = true := by
  intro u hu
  obtain ⟨hle, hor⟩ := ldr_spec m v
  have hmin := ldr_min m v u hu
  by_contra hc
  have hc' : adj m u (ldr m v) = false := by simpa using hc
  by_cases heq : ldr m v = v
  · rw [heq] at hc' hu
    exact hmin ⟨by omega, Or.inr hc'⟩
  · have h := hor.resolve_left heq
    have hlt : ldr m v < v := by omega
    exact hmin ⟨by omega, Or.inr (htr u (ldr m v) v (by omega) (by omega) hv (by omega) (by omega)
      (by omega) hc' h)⟩

theorem ldr_ne (u v : Nat) (hu : u < n) (hv : v < n) (h : adj m u v = true) : ldr m u ≠ ldr m v := by
  intro e
  have hne := adj_ne h
  obtain ⟨hu1, hu2⟩ := ldr_spec m u
  obtain ⟨hv1, hv2⟩ := ldr_spec m v
  rw [e] at hu1 hu2
  set L := ldr m v
  rcases hu2 with h1 | h1 <;> rcases hv2 with h2 | h2
  · exact hne (h1.symm.trans h2)
  · rw [h1, h] at h2; exact absurd h2 (by simp)
  · rw [h2, adj_symm, h] at h1; exact absurd h1 (by simp)
  · by_cases huL : u = L
    · rw [← huL, h] at h2; exact absurd h2 (by simp)
    by_cases hvL : v = L
    · rw [← hvL, adj_symm, h] at h1; exact absurd h1 (by simp)
    have := htr u L v hu (by omega) hv huL (Ne.symm hvL) hne (by rw [adj_symm]; exact h1) h2
    rw [h] at this; exact absurd this (by simp)

end main

def leadB (m x : Nat) : Bool := (List.range x).all fun u => adj m u x

theorem leadB_iff (m x : Nat) : leadB m x = true ↔ ∀ u, u < x → adj m u x = true := by
  simp [leadB]

def rk (m L : Nat) : Nat := ((Finset.range L).filter (fun x => leadB m x = true)).card

theorem rk_strict (m L1 L2 : Nat) (h : L1 < L2) (h1 : leadB m L1 = true) : rk m L1 < rk m L2 := by
  unfold rk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨L1, by simp [h, h1], by simp⟩
  · exact Finset.filter_subset_filter _ (Finset.range_subset_range.mpr h.le)

theorem rk_lt (n m L : Nat) (hL : L < n) (hl : leadB m L = true)
    (hno : ¬ ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ d < n ∧ (∀ u, u < a → adj m u a = true) ∧
      (∀ u, u < b → adj m u b = true) ∧ (∀ u, u < c → adj m u c = true) ∧
      (∀ u, u < d → adj m u d = true)) : rk m L < 3 := by
  by_contra hc
  unfold rk at hc
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq
    (s := (Finset.range L).filter (fun x => leadB m x = true)) (n := 3) (by omega)
  have hmem : ∀ i, T.orderEmbOfFin hT i ∈ (Finset.range L).filter (fun x => leadB m x = true) :=
    fun i => hTS (Finset.orderEmbOfFin_mem T hT i)
  have h0 := hmem 0
  have h1 := hmem 1
  have h2 := hmem 2
  have m01 : T.orderEmbOfFin hT 0 < T.orderEmbOfFin hT 1 := (T.orderEmbOfFin hT).strictMono (by decide)
  have m12 : T.orderEmbOfFin hT 1 < T.orderEmbOfFin hT 2 := (T.orderEmbOfFin hT).strictMono (by decide)
  simp only [Finset.mem_filter, Finset.mem_range] at h0 h1 h2
  exact hno ⟨_, _, _, L, m01, m12, h2.1, hL, (leadB_iff _ _).mp h0.2, (leadB_iff _ _).mp h1.2,
    (leadB_iff _ _).mp h2.2, (leadB_iff _ _).mp hl⟩

end PEqualNP.Outside.L_lib_24654

theorem PEqualNP.Outside.L_lib_24654 : ∀ n m : ℕ, 1 ≤ n →
  (∀ u v w : ℕ, u < n → v < n → w < n → u ≠ v → v ≠ w → u ≠ w →
    PEqualNP.UniformTemplate.adj m u v = false → PEqualNP.UniformTemplate.adj m v w = false → PEqualNP.UniformTemplate.adj m u w = false) →
  let lead : ℕ → Prop := fun x => ∀ u : ℕ, u < x → PEqualNP.UniformTemplate.adj m u x = true
  (PEqualNP.UniformTemplate.threeCol n m = true ↔ ¬ ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ d < n ∧ lead a ∧ lead b ∧ lead c ∧ lead d) := by
  intro n m _ htr lead
  constructor
  · rintro h ⟨a, b, c, d, hab, hbc, hcd, hdn, ha, hb, hc, hd⟩
    obtain ⟨col, hcol, hv⟩ := PEqualNP.Outside.L_lib_24654.col_of_threeCol n m h
    have e1 := hv a b (by omega) (by omega) (hb a hab)
    have e2 := hv a c (by omega) (by omega) (hc a (by omega))
    have e3 := hv a d (by omega) (by omega) (hd a (by omega))
    have e4 := hv b c (by omega) (by omega) (hc b hbc)
    have e5 := hv b d (by omega) (by omega) (hd b (by omega))
    have e6 := hv c d (by omega) (by omega) (hd c hcd)
    have := hcol a; have := hcol b; have := hcol c; have := hcol d
    omega
  · intro hno
    apply PEqualNP.Outside.L_lib_24654.threeCol_of_col n m
      (fun i => if i < n then PEqualNP.Outside.L_lib_24654.rk m (PEqualNP.Outside.L_lib_24654.ldr m i) else 0)
    · intro i
      split_ifs with hi
      · have hle := (PEqualNP.Outside.L_lib_24654.ldr_spec m i).1
        exact PEqualNP.Outside.L_lib_24654.rk_lt n m _ (by omega)
          ((PEqualNP.Outside.L_lib_24654.leadB_iff _ _).mpr
            (PEqualNP.Outside.L_lib_24654.ldr_lead n m htr i hi)) hno
      · omega
    · intro u v hu hv h
      simp only [hu, hv, ite_true]
      have hne := PEqualNP.Outside.L_lib_24654.ldr_ne n m htr u v hu hv h
      have lu := (PEqualNP.Outside.L_lib_24654.leadB_iff _ _).mpr
        (PEqualNP.Outside.L_lib_24654.ldr_lead n m htr u hu)
      have lv := (PEqualNP.Outside.L_lib_24654.leadB_iff _ _).mpr
        (PEqualNP.Outside.L_lib_24654.ldr_lead n m htr v hv)
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · exact (PEqualNP.Outside.L_lib_24654.rk_strict m _ _ hl lu).ne
      · exact (PEqualNP.Outside.L_lib_24654.rk_strict m _ _ hl lv).ne'
