import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24989_aux

open PEqualNP.UniformTemplate

theorem build (g : ℕ → ℕ) : ∀ n : ℕ, ∃ c, c < 3 ^ n ∧ ∀ u, u < n → dig 3 c (u + 1) = g u % 3
  | 0 => ⟨0, by simp, fun u hu => absurd hu (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨c, hc, hd⟩ := build g n
    have hP : 0 < 3 ^ n := by positivity
    have hd3 : g n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    refine ⟨c + (g n % 3) * 3 ^ n, ?_, ?_⟩
    · have : (g n % 3) * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
      rw [pow_succ]; omega
    · intro u hu
      simp only [dig, Nat.add_sub_cancel]
      rcases Nat.lt_or_ge u n with h | h
      · have e : 3 ^ n = 3 ^ (n - u - 1) * 3 * 3 ^ u := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [e, show g n % 3 * (3 ^ (n - u - 1) * 3 * 3 ^ u) =
            (3 * (g n % 3 * 3 ^ (n - u - 1))) * 3 ^ u by ring,
          Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_left]
        have := hd u h
        simpa [dig] using this
      · have hu' : u = n := by omega
        subst hu'
        rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hc, Nat.zero_add, Nat.mod_mod]

theorem char (n m : ℕ) : threeCol n m = true ↔
    ∃ g : ℕ → ℕ, ∀ u v, u < n → v < n → adj m u v = true → g u % 3 ≠ g v % 3 := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨c, -, hc⟩
    refine ⟨fun u => dig 3 c (u + 1), fun u v hu hv huv => ?_⟩
    rcases hc u hu v hv with h | h
    · rw [h] at huv; exact absurd huv (by simp)
    · simp only [dig, Nat.mod_mod] at h ⊢; exact h
  · rintro ⟨g, hg⟩
    obtain ⟨c, hc, hd⟩ := build g n
    refine ⟨c, hc, fun u hu v hv => ?_⟩
    by_cases huv : adj m u v = true
    · right; rw [hd u hu, hd v hv]; exact hg u v hu hv huv
    · left; simpa using huv

theorem onto (n : ℕ) (σ : ℕ → ℕ) (hs : ∀ u : ℕ, u < n → σ u < n)
    (hi : ∀ u v : ℕ, u < n → v < n → σ u = σ v → u = v) :
    ∀ w, w < n → ∃ u, u < n ∧ σ u = w := by
  have hsub : (Finset.range n).image σ ⊆ Finset.range n := by
    intro w hw
    simp only [Finset.mem_image, Finset.mem_range] at hw ⊢
    obtain ⟨u, hu, rfl⟩ := hw
    exact hs u hu
  have hcard : (Finset.range n).card ≤ ((Finset.range n).image σ).card := by
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact hi a b ha hb hab
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro w hw
  have : w ∈ (Finset.range n).image σ := by rw [heq]; simpa using hw
  simp only [Finset.mem_image, Finset.mem_range] at this
  exact this

end PEqualNP.Outside.L_lib_24989_aux

open PEqualNP.Outside.L_lib_24989_aux in
theorem PEqualNP.Outside.L_lib_24989 :
    (∀ (n m m' : ℕ) (σ : ℕ → ℕ),
  (∀ u : ℕ, u < n → σ u < n) →
  (∀ u v : ℕ, u < n → v < n → σ u = σ v → u = v) →
  (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m' (σ u) (σ v) = PEqualNP.UniformTemplate.adj m u v) →
  PEqualNP.UniformTemplate.threeCol n m' = PEqualNP.UniformTemplate.threeCol n m) := by
  intro n m m' σ hs hi ha
  rw [Bool.eq_iff_iff, char, char]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun u => g (σ u), fun u v hu hv huv => ?_⟩
    exact hg (σ u) (σ v) (hs u hu) (hs v hv) (by rw [ha u v hu hv]; exact huv)
  · rintro ⟨g, hg⟩
    have ho := onto n σ hs hi
    classical
    refine ⟨fun w => if h : w < n then g (Classical.choose (ho w h)) else 0,
      fun w1 w2 h1 h2 hw => ?_⟩
    simp only [h1, h2, ↓reduceDIte]
    have s1 := Classical.choose_spec (ho w1 h1)
    have s2 := Classical.choose_spec (ho w2 h2)
    apply hg _ _ s1.1 s2.1
    rw [← ha _ _ s1.1 s2.1, s1.2, s2.2]
    exact hw
