import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25042

open PEqualNP.UniformTemplate

theorem heck_yeah : True := trivial

lemma adj_comm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

lemma adj_irrefl (m u : ℕ) : adj m u u = false := by
  simp [adj]

lemma dig_lt3 (c a : ℕ) : dig 3 c a < 3 := Nat.mod_lt _ (by norm_num)

lemma encode (n : ℕ) (col : ℕ → ℕ) (hcol : ∀ i < n, col i < 3) :
    ∃ c < 3 ^ n, ∀ i < n, dig 3 c (i + 1) = col i := by
  induction n with
  | zero => exact ⟨0, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨c, hc, hdig⟩ := ih (fun i hi => hcol i (Nat.lt_succ_of_lt hi))
    have hn3 : col n < 3 := hcol n (Nat.lt_succ_self n)
    refine ⟨c + col n * 3 ^ n, ?_, fun i hi => ?_⟩
    · have h2 : col n * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right _ (by omega)
      rw [pow_succ]
      generalize 3 ^ n = P at *
      omega
    · unfold dig
      simp only [Nat.add_sub_cancel]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · have hsplit : col n * 3 ^ n = 3 ^ i * (3 * (col n * 3 ^ (n - i - 1))) := by
          have : 3 ^ n = 3 ^ i * (3 * 3 ^ (n - i - 1)) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [this]; ring
        rw [hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
        exact hdig i hlt
      · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add,
          Nat.mod_eq_of_lt hn3]

lemma threeCol_of_col (n m : ℕ) (col : ℕ → ℕ) (hcol : ∀ i < n, col i < 3)
    (hvalid : ∀ u < n, ∀ v < n, adj m u v = true → col u ≠ col v) : threeCol n m = true := by
  obtain ⟨c, hc, hdig⟩ := encode n col hcol
  unfold threeCol
  rw [List.any_eq_true]
  refine ⟨c, List.mem_range.mpr hc, ?_⟩
  simp only [List.all_eq_true, List.mem_range]
  intro u hu v hv
  rw [hdig u hu, hdig v hv]
  cases h : adj m u v
  · simp
  · simp [hvalid u hu v hv h]

lemma not_threeCol_of_K4 (n m a b c d : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (hab : adj m a b = true) (hac : adj m a c = true) (had : adj m a d = true)
    (hbc : adj m b c = true) (hbd : adj m b d = true) (hcd : adj m c d = true) :
    threeCol n m = false := by
  rw [Bool.eq_false_iff]
  intro h
  unfold threeCol at h
  rw [List.any_eq_true] at h
  obtain ⟨x, _, hx⟩ := h
  simp only [List.all_eq_true, List.mem_range] at hx
  have key : ∀ u < n, ∀ v < n, adj m u v = true → dig 3 x (u + 1) ≠ dig 3 x (v + 1) := by
    intro u hu v hv huv heq
    have := hx u hu v hv
    simp [huv, heq] at this
  have h1 := key a ha b hb hab
  have h2 := key a ha c hc hac
  have h3 := key a ha d hd had
  have h4 := key b hb c hc hbc
  have h5 := key b hb d hd hbd
  have h6 := key c hc d hd hcd
  have := dig_lt3 x (a + 1)
  have := dig_lt3 x (b + 1)
  have := dig_lt3 x (c + 1)
  have := dig_lt3 x (d + 1)
  omega

def Conn (n m x y : ℕ) : Prop := ∀ S : ℕ → Bool, S x = true →
  (∀ u v : ℕ, u < n → v < n → S u = true → u ≠ v → adj m u v = false → S v = true) → S y = true

lemma conn_refl (n m x : ℕ) : Conn n m x x := fun _ h _ => h

lemma conn_trans {n m x y z : ℕ} (h1 : Conn n m x y) (h2 : Conn n m y z) : Conn n m x z :=
  fun S hS hcl => h2 S (h1 S hS hcl) hcl

lemma conn_symm {n m x y : ℕ} (h : Conn n m x y) : Conn n m y x := by
  intro S hSy hcl
  by_contra hSx

  have hT := h (fun z => !S z) (by simpa using hSx) (by
    intro u v hu hv hTu huv hadj
    simp only [Bool.not_eq_true'] at hTu ⊢
    by_contra hSv
    have hSu := hcl v u hv hu (by simpa using hSv) (Ne.symm huv) (by rw [adj_comm]; exact hadj)
    rw [hSu] at hTu
    exact absurd hTu (by decide))
  simp [hSy] at hT

open Classical in

noncomputable def rr (n m x : ℕ) : ℕ := Nat.find (⟨x, conn_refl n m x⟩ : ∃ u, Conn n m u x)

open Classical in
lemma rr_conn (n m x : ℕ) : Conn n m (rr n m x) x :=
  Nat.find_spec (⟨x, conn_refl n m x⟩ : ∃ u, Conn n m u x)

open Classical in
lemma rr_le (n m x : ℕ) : rr n m x ≤ x :=
  Nat.find_min' (⟨x, conn_refl n m x⟩ : ∃ u, Conn n m u x) (conn_refl n m x)

open Classical in
lemma rr_min (n m x w : ℕ) (hw : w < rr n m x) : ¬ Conn n m w x :=
  Nat.find_min (⟨x, conn_refl n m x⟩ : ∃ u, Conn n m u x) hw

lemma rep_rr (n m x : ℕ) : ∀ u, u < rr n m x → ¬ Conn n m u (rr n m x) :=
  fun u hu h => rr_min n m x u hu (conn_trans h (rr_conn n m x))

lemma conn_of_rr_eq (n m u v : ℕ) (h : rr n m u = rr n m v) : Conn n m u v := by
  have h1 := conn_symm (rr_conn n m u)
  rw [h] at h1
  exact conn_trans h1 (rr_conn n m v)

lemma sort3 (P : ℕ → Prop) (n x y z : ℕ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : P x) (hy : P y) (hz : P z) (hxn : x < n) (hyn : y < n) (hzn : z < n) :
    ∃ a b d, d < b ∧ b < a ∧ a < n ∧ P a ∧ P b ∧ P d := by
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  all_goals first
    | exact ⟨z, y, x, by omega, by omega, by omega, hz, hy, hx⟩
    | exact ⟨y, z, x, by omega, by omega, by omega, hy, hz, hx⟩
    | exact ⟨z, x, y, by omega, by omega, by omega, hz, hx, hy⟩
    | exact ⟨x, z, y, by omega, by omega, by omega, hx, hz, hy⟩
    | exact ⟨y, x, z, by omega, by omega, by omega, hy, hx, hz⟩
    | exact ⟨x, y, z, by omega, by omega, by omega, hx, hy, hz⟩

end PEqualNP.Outside.L_lib_25042

open PEqualNP.Outside.L_lib_25042 in
theorem PEqualNP.Outside.L_lib_25042 : (
  ∀ n m : ℕ, 1 ≤ n →
    let conn : ℕ → ℕ → Prop := fun x y => ∀ S : ℕ → Bool, S x = true →
      (∀ u v : ℕ, u < n → v < n → S u = true → u ≠ v → PEqualNP.UniformTemplate.adj m u v = false → S v = true) → S y = true
    let rep : ℕ → Prop := fun x => ∀ u : ℕ, u < x → ¬ conn u x
    let he : ℕ → Prop := fun x => ∃ u v : ℕ, u < n ∧ v < n ∧ conn x u ∧ conn x v ∧ PEqualNP.UniformTemplate.adj m u v = true
    (∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → conn u v → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) →
    ¬ (∃ a b d e : ℕ, e < d ∧ d < b ∧ b < a ∧ a < n ∧ rep a ∧ rep b ∧ rep d ∧ rep e) →
    ¬ (∃ a b d e : ℕ, d < b ∧ b < a ∧ a < n ∧ e < n ∧ rep a ∧ rep b ∧ rep d ∧ rep e ∧ he e) →
    ¬ (∃ a b : ℕ, b < a ∧ a < n ∧ rep a ∧ rep b ∧ he a ∧ he b) →
    PEqualNP.UniformTemplate.threeCol n m = true
  ) := by
  intro n m _ conn rep he hc h2 h3 h4
  obtain ⟨c, hcp⟩ := hc
  let r := rr n m
  have hrep_r : ∀ x, rep (r x) := fun x => rep_rr n m x
  have hr_lt : ∀ x, x < n → r x < n := fun x hx => lt_of_le_of_lt (rr_le n m x) hx

  have he_edge : ∀ u v, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → r u = r v → he (r u) := by
    intro u v hu hv huv hr
    refine ⟨u, v, hu, hv, rr_conn n m u, ?_, huv⟩
    show Conn n m (r u) v
    rw [hr]
    exact rr_conn n m v
  by_cases hE : ∃ e, e < n ∧ rep e ∧ he e
  ·
    obtain ⟨e0, he0n, hre0, hhe0⟩ := hE
    have other : ∀ x y, x < n → y < n → r x ≠ e0 → r y ≠ e0 → r x = r y := by
      intro x y hx hy hxe hye
      by_contra hxy
      obtain ⟨a, b, d, hdb, hba, han, ha, hb, hd⟩ :=
        sort3 rep n (r x) (r y) e0 hxy hxe hye (hrep_r x) (hrep_r y) hre0 (hr_lt x hx) (hr_lt y hy) he0n
      exact h3 ⟨a, b, d, e0, hdb, hba, han, he0n, ha, hb, hd, hre0, hhe0⟩
    have cl1 : ∀ x, r x = e0 → (if r x = e0 then (if c x then 1 else 0) else 2) = (if c x then 1 else 0) := by
      intro x hx; simp [hx]
    have cl2 : ∀ x, r x ≠ e0 → (if r x = e0 then (if c x then 1 else 0) else 2) = 2 := by
      intro x hx; simp [hx]
    refine threeCol_of_col n m (fun x => if r x = e0 then (if c x then 1 else 0) else 2)
      (fun i _ => by split_ifs <;> norm_num) ?_
    intro u hu v hv huv
    by_cases hue : r u = e0 <;> by_cases hve : r v = e0
    · rw [cl1 u hue, cl1 v hve]
      have hcuv := hcp u v hu hv (conn_of_rr_eq n m u v (hue.trans hve.symm)) huv
      revert hcuv
      cases c u <;> cases c v <;> decide
    · rw [cl1 u hue, cl2 v hve]
      split_ifs <;> norm_num
    · rw [cl2 u hue, cl1 v hve]
      split_ifs <;> norm_num
    · exfalso
      have hruv := other u v hu hv hue hve
      have hheu := he_edge u v hu hv huv hruv
      rcases lt_or_gt_of_ne hue with hlt | hgt
      · exact h4 ⟨e0, r u, hlt, he0n, hre0, hrep_r u, hhe0, hheu⟩
      · exact h4 ⟨r u, e0, hgt, hr_lt u hu, hrep_r u, hre0, hheu, hhe0⟩
  ·
    have hE' : ∀ e, e < n → rep e → ¬ he e := fun e h1 h2' h3' => hE ⟨e, h1, h2', h3'⟩
    classical
    let R : ℕ → Finset ℕ := fun y => (Finset.range y).filter (fun w => rep w)
    have rank_lt : ∀ y, y < n → rep y → (R y).card < 3 := by
      intro y hy hry
      by_contra hge
      push Not at hge
      have hne : (R y).Nonempty := Finset.card_pos.mp (by omega)
      have hb : (R y).max' hne ∈ R y := Finset.max'_mem _ _
      have hne2 : ((R y).erase ((R y).max' hne)).Nonempty := by
        apply Finset.card_pos.mp; rw [Finset.card_erase_of_mem hb]; omega
      have hd : ((R y).erase ((R y).max' hne)).max' hne2 ∈ (R y).erase ((R y).max' hne) := Finset.max'_mem _ _
      have hne3 : (((R y).erase ((R y).max' hne)).erase (((R y).erase ((R y).max' hne)).max' hne2)).Nonempty := by
        apply Finset.card_pos.mp; rw [Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hb]; omega
      obtain ⟨e, hem⟩ := hne3
      have hed : e < ((R y).erase ((R y).max' hne)).max' hne2 := by
        have h1 := Finset.mem_erase.mp hem
        exact lt_of_le_of_ne (Finset.le_max' _ _ h1.2) h1.1
      have hdb : ((R y).erase ((R y).max' hne)).max' hne2 < (R y).max' hne := by
        have h1 := Finset.mem_erase.mp hd
        exact lt_of_le_of_ne (Finset.le_max' _ _ h1.2) h1.1
      have hby : (R y).max' hne < y := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      exact h2 ⟨y, _, _, e, hed, hdb, hby, hy, hry, (Finset.mem_filter.mp hb).2,
        (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).2,
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hem).2).2).2⟩
    have rank_mono : ∀ y1 y2, y1 < y2 → rep y1 → (R y1).card < (R y2).card := by
      intro y1 y2 h hr1
      apply Finset.card_lt_card
      refine ⟨fun w hw => ?_, fun hsub => ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hw ⊢
        exact ⟨by omega, hw.2⟩
      · have hm : y1 ∈ R y2 := by rw [Finset.mem_filter, Finset.mem_range]; exact ⟨h, hr1⟩
        have hm2 := hsub hm
        rw [Finset.mem_filter, Finset.mem_range] at hm2
        omega
    refine threeCol_of_col n m (fun x => (R (r x)).card) (fun i hi => rank_lt _ (hr_lt i hi) (hrep_r i)) ?_
    intro u hu v hv huv
    have hne : r u ≠ r v := fun h => hE' (r u) (hr_lt u hu) (hrep_r u) (he_edge u v hu hv huv h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (rank_mono _ _ hlt (hrep_r u)).ne
    · exact (rank_mono _ _ hgt (hrep_r v)).ne'
