import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25078 :
  ∀ (s : ℕ) (Adj : Fin s → Fin s → Prop),
    (∀ x y, Adj x y → Adj y x) →
    ∀ c : Fin s → Fin 3, (∀ x y, Adj x y → c x ≠ c y) →
    (∀ c' : Fin s → Fin 3, (∀ x y, Adj x y → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v)) →
    ∀ phi : Fin s → ℝ,
    (∀ x y, Adj x y → ∃ k : ℤ, 1 ≤ phi y - phi x + 3 * (k : ℝ) ∧ phi y - phi x + 3 * (k : ℝ) ≤ 2) →
    ∀ u v, c u = c v → ∃ k : ℤ, phi u - phi v = 3 * (k : ℝ) := by
  intro s Adj _hsym c _hc huniq phi hphi u v huv
  have hcol : ∀ t : ℝ, ∀ x, (⌊phi x - t⌋ % 3).toNat < 3 := by
    intro t x
    have h0 := Int.emod_nonneg ⌊phi x - t⌋ (by norm_num : (3:ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos ⌊phi x - t⌋ (by norm_num : (0:ℤ) < 3)
    have h2 := Int.toNat_of_nonneg h0
    omega
  have hproper : ∀ t : ℝ, ∀ x y, Adj x y →
      (⟨(⌊phi x - t⌋ % 3).toNat, hcol t x⟩ : Fin 3) ≠ ⟨(⌊phi y - t⌋ % 3).toNat, hcol t y⟩ := by
    intro t x y hxy heq
    have hv : (⌊phi x - t⌋ % 3).toNat = (⌊phi y - t⌋ % 3).toNat := congrArg Fin.val heq
    obtain ⟨k, hk1, hk2⟩ := hphi x y hxy
    have a1 := Int.floor_le (phi x - t)
    have a2 := Int.lt_floor_add_one (phi x - t)
    have b1 := Int.floor_le (phi y - t)
    have b2 := Int.lt_floor_add_one (phi y - t)
    have e1 : (0:ℝ) < ((⌊phi y - t⌋ - ⌊phi x - t⌋ + 3 * k : ℤ) : ℝ) := by push_cast; linarith
    have e2 : ((⌊phi y - t⌋ - ⌊phi x - t⌋ + 3 * k : ℤ) : ℝ) < 3 := by push_cast; linarith
    have e1' : (0:ℤ) < ⌊phi y - t⌋ - ⌊phi x - t⌋ + 3 * k := by exact_mod_cast e1
    have e2' : ⌊phi y - t⌋ - ⌊phi x - t⌋ + 3 * k < 3 := by exact_mod_cast e2
    have h0 := Int.emod_nonneg ⌊phi x - t⌋ (by norm_num : (3:ℤ) ≠ 0)
    have h0' := Int.emod_nonneg ⌊phi y - t⌋ (by norm_num : (3:ℤ) ≠ 0)
    have h3 := Int.toNat_of_nonneg h0
    have h3' := Int.toNat_of_nonneg h0'
    have hv' : (((⌊phi x - t⌋ % 3).toNat : ℕ) : ℤ) = (((⌊phi y - t⌋ % 3).toNat : ℕ) : ℤ) := by
      rw [hv]
    omega
  have key : ∀ t : ℝ, ⌊phi u - t⌋ % 3 = ⌊phi v - t⌋ % 3 := by
    intro t
    obtain ⟨π, hπ⟩ := huniq (fun x => ⟨(⌊phi x - t⌋ % 3).toNat, hcol t x⟩)
      (fun x y hxy => hproper t x y hxy)
    have hu := hπ u
    have hv := hπ v
    rw [huv] at hu
    have heq := hu.trans hv.symm
    have hval : (⌊phi u - t⌋ % 3).toNat = (⌊phi v - t⌋ % 3).toNat := congrArg Fin.val heq
    have h0 := Int.emod_nonneg ⌊phi u - t⌋ (by norm_num : (3:ℤ) ≠ 0)
    have h0' := Int.emod_nonneg ⌊phi v - t⌋ (by norm_num : (3:ℤ) ≠ 0)
    have h3 := Int.toNat_of_nonneg h0
    have h3' := Int.toNat_of_nonneg h0'
    have hv' : (((⌊phi u - t⌋ % 3).toNat : ℕ) : ℤ) = (((⌊phi v - t⌋ % 3).toNat : ℕ) : ℤ) := by
      rw [hval]
    omega
  have k1 := key (phi v)
  have k2 := key (phi u)
  simp only [sub_self, Int.floor_zero, Int.zero_emod] at k1 k2
  have d1 := Int.floor_le (phi u - phi v)
  have d2 := Int.lt_floor_add_one (phi u - phi v)
  have f1 := Int.floor_le (phi v - phi u)
  have f2 := Int.lt_floor_add_one (phi v - phi u)
  have g1 : ((⌊phi u - phi v⌋ + ⌊phi v - phi u⌋ : ℤ) : ℝ) ≤ 0 := by push_cast; linarith
  have g2 : (-2 : ℝ) < ((⌊phi u - phi v⌋ + ⌊phi v - phi u⌋ : ℤ) : ℝ) := by push_cast; linarith
  have g1' : ⌊phi u - phi v⌋ + ⌊phi v - phi u⌋ ≤ 0 := by exact_mod_cast g1
  have g2' : -2 < ⌊phi u - phi v⌋ + ⌊phi v - phi u⌋ := by exact_mod_cast g2
  have hsum : ⌊phi u - phi v⌋ + ⌊phi v - phi u⌋ = 0 := by omega
  have hD : ⌊phi u - phi v⌋ = 3 * (⌊phi u - phi v⌋ / 3) := by omega
  refine ⟨⌊phi u - phi v⌋ / 3, ?_⟩
  have hDr : ((⌊phi u - phi v⌋ : ℤ) : ℝ) = 3 * ((⌊phi u - phi v⌋ / 3 : ℤ) : ℝ) := by
    exact_mod_cast hD
  have hsr : ((⌊phi u - phi v⌋ : ℤ) : ℝ) + ((⌊phi v - phi u⌋ : ℤ) : ℝ) = 0 := by
    exact_mod_cast hsum
  linarith
