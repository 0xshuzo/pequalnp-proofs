import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25054_aux

open PEqualNP.UniformTemplate

theorem dig_lt (n t a : ℕ) (hn : 1 ≤ n) : dig n t a < n := Nat.mod_lt _ hn

def enc (col : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => enc col k + col k * 3 ^ k

theorem enc_succ (col : ℕ → ℕ) (k : ℕ) : enc col (k + 1) = enc col k + col k * 3 ^ k := rfl

theorem enc_spec (col : ℕ → ℕ) (hc : ∀ u, col u < 3) :
    ∀ k, enc col k < 3 ^ k ∧ ∀ u, u < k → (enc col k / 3 ^ u) % 3 = col u := by
  intro k
  induction k with
  | zero => exact ⟨by simp [enc], fun u hu => absurd hu (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hk : 0 < 3 ^ k := pow_pos (by norm_num) k
    rw [enc_succ]
    refine ⟨?_, ?_⟩
    · have h2 : col k * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ (by have := hc k; omega)
      rw [pow_succ]; omega
    · intro u hu
      rcases Nat.lt_or_ge u k with hlt | hge
      · have e : col k * 3 ^ k = 3 ^ u * (3 * (col k * 3 ^ (k - u - 1))) := by
          have h3 : 3 ^ k = 3 ^ u * (3 * 3 ^ (k - u - 1)) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [h3]; ring
        rw [e, Nat.add_mul_div_left _ _ (pow_pos (by norm_num : (0:ℕ) < 3) u), Nat.add_mul_mod_self_left]
        exact ih2 u hlt
      · have heq : u = k := by omega
        subst heq
        rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt ih1, zero_add, Nat.mod_eq_of_lt (hc _)]

theorem threeCol_iff (n m : ℕ) : threeCol n m = true ↔
    ∃ col : ℕ → ℕ, (∀ u, u < n → col u < 3) ∧
      ∀ u v, u < n → v < n → adj m u v = true → col u ≠ col v := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨c, -, hc⟩
    refine ⟨fun u => dig 3 c (u + 1), fun u _ => dig_lt 3 c (u + 1) (by norm_num),
      fun u v hu hv huv heq => ?_⟩
    have heq' : dig 3 c (u + 1) = dig 3 c (v + 1) := heq
    have h2 := hc u hu v hv
    simp [huv, heq'] at h2
  · rintro ⟨col, hcol, hadj⟩
    obtain ⟨h1, h2⟩ := enc_spec (fun u => col u % 3) (fun u => Nat.mod_lt _ (by norm_num)) n
    refine ⟨enc (fun u => col u % 3) n, h1, ?_⟩
    have dg : ∀ u, u < n → dig 3 (enc (fun u => col u % 3) n) (u + 1) = col u := by
      intro u hu
      unfold dig
      rw [Nat.add_sub_cancel, h2 u hu]
      exact Nat.mod_eq_of_lt (hcol u hu)
    intro u hu v hv
    rw [dg u hu, dg v hv]
    cases h : adj m u v
    · simp
    · have := hadj u v hu hv h
      simp [this]

theorem adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  have h1 : pairIdx u v = pairIdx v u := by simp only [pairIdx, min_comm u v, max_comm u v]
  unfold adj
  rw [h1, bne_comm]

theorem adj_ne {m u v : ℕ} (h : adj m u v = true) : u ≠ v := by
  intro he; subst he; simp [adj] at h

theorem main : ∀ n m : ℕ, 1 ≤ n →
    (∀ u v w : ℕ, u < n → v < n → w < n → u ≠ w →
      adj m u v = true → adj m v w = true → adj m u w = true) →
    (threeCol n m = true ↔
      ¬ ∃ a b c d : ℕ, d < c ∧ c < b ∧ b < a ∧ a < n ∧ adj m a b = true ∧ adj m b c = true ∧
        adj m c d = true) := by
  intro n m _hn htr
  rw [threeCol_iff]
  constructor
  · rintro ⟨col, hcol, hprop⟩ ⟨a, b, c, d, hdc, hcb, hba, han, hab, hbc, hcd⟩
    have hac : adj m a c = true := htr a b c han (by omega) (by omega) (by omega) hab hbc
    have hbd : adj m b d = true := htr b c d (by omega) (by omega) (by omega) (by omega) hbc hcd
    have had : adj m a d = true := htr a c d han (by omega) (by omega) (by omega) hac hcd
    have h1 := hprop a b han (by omega) hab
    have h2 := hprop a c han (by omega) hac
    have h3 := hprop a d han (by omega) had
    have h4 := hprop b c (by omega) (by omega) hbc
    have h5 := hprop b d (by omega) (by omega) hbd
    have h6 := hprop c d (by omega) (by omega) hcd
    have := hcol a han
    have := hcol b (by omega)
    have := hcol c (by omega)
    have := hcol d (by omega)
    omega
  · intro hno
    have hA : ∀ u v, adj m u v = true → adj m v u = true := fun u v h => by
      rw [adj_symm]; exact h
    have H : ∀ u p q r, u < n → r < q → q < p → p < u → adj m u p = true → adj m u q = true →
        adj m u r = true → False := by
      intro u p q r hu hrq hqp hpu ap aq ar
      apply hno
      refine ⟨u, p, q, r, hrq, hqp, hpu, hu, ap, ?_, ?_⟩
      · exact htr p u q (by omega) hu (by omega) (by omega) (hA _ _ ap) aq
      · exact htr q u r (by omega) hu (by omega) (by omega) (hA _ _ aq) ar
    refine ⟨fun u => ((Finset.range u).filter (fun y => adj m u y = true)).card, ?_, ?_⟩
    · intro u hu
      show ((Finset.range u).filter (fun y => adj m u y = true)).card < 3
      by_contra hc
      have h2 : 2 < ((Finset.range u).filter (fun y => adj m u y = true)).card := by omega
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h2
      simp only [Finset.mem_filter, Finset.mem_range] at hx hy hz
      rcases Nat.lt_or_gt_of_ne hxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hxz with h2 | h2 <;>
        rcases Nat.lt_or_gt_of_ne hyz with h3 | h3 <;>
        first
        | omega
        | exact H u x y z hu (by omega) (by omega) hx.1 hx.2 hy.2 hz.2
        | exact H u x z y hu (by omega) (by omega) hx.1 hx.2 hz.2 hy.2
        | exact H u y x z hu (by omega) (by omega) hy.1 hy.2 hx.2 hz.2
        | exact H u y z x hu (by omega) (by omega) hy.1 hy.2 hz.2 hx.2
        | exact H u z x y hu (by omega) (by omega) hz.1 hz.2 hx.2 hy.2
        | exact H u z y x hu (by omega) (by omega) hz.1 hz.2 hy.2 hx.2
    · have hmono : ∀ u v, u < n → v < n → u < v → adj m u v = true →
          ((Finset.range u).filter (fun y => adj m u y = true)).card <
          ((Finset.range v).filter (fun y => adj m v y = true)).card := by
        intro u v hu hv huv hadj
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨u, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨huv, hA _ _ hadj⟩
          · simp
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
          exact ⟨by omega, htr v u y hv hu (by omega) (by omega) (hA _ _ hadj) hy.2⟩
      intro u v hu hv hadj heq
      have heq' : ((Finset.range u).filter (fun y => adj m u y = true)).card =
          ((Finset.range v).filter (fun y => adj m v y = true)).card := heq
      have hne := adj_ne hadj
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hmono u v hu hv h hadj
        omega
      · have := hmono v u hv hu h (hA _ _ hadj)
        omega

end PEqualNP.Outside.L_lib_25054_aux


theorem PEqualNP.Outside.L_lib_25054 :
  ∀ n m : ℕ, 1 ≤ n →
    (∀ u v w : ℕ, u < n → v < n → w < n → u ≠ w →
      PEqualNP.UniformTemplate.adj m u v = true → PEqualNP.UniformTemplate.adj m v w = true → PEqualNP.UniformTemplate.adj m u w = true) →
    (PEqualNP.UniformTemplate.threeCol n m = true ↔
      ¬ ∃ a b c d : ℕ, d < c ∧ c < b ∧ b < a ∧ a < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m b c = true ∧ PEqualNP.UniformTemplate.adj m c d = true) := by
  exact PEqualNP.Outside.L_lib_25054_aux.main
