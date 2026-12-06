import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_302_aux

private lemma tri_succ (z : ℕ) : (z + 1) * z / 2 = z * (z - 1) / 2 + z := by
  cases z with
  | zero => simp
  | succ k =>
    have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [h1, Nat.add_sub_cancel, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

private lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

private lemma pairIdx_lt_tri {u z : ℕ} (h : u < z) :
    z * (z - 1) / 2 + u < (z + 1) * z / 2 := by
  rw [tri_succ]; omega

private lemma pairIdx_inj {u1 z1 u2 z2 : ℕ} (h1 : u1 < z1) (h2 : u2 < z2)
    (heq : z1 * (z1 - 1) / 2 + u1 = z2 * (z2 - 1) / 2 + u2) :
    u1 = u2 ∧ z1 = z2 := by
  have hz : z1 = z2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 : z1 * (z1 - 1) / 2 + u1 < (z1 + 1) * z1 / 2 := pairIdx_lt_tri h1
      have hle2 : (z1 + 1) * z1 / 2 ≤ z2 * (z2 - 1) / 2 := by
        have := tri_mono (Nat.succ_le_of_lt hlt)
        simpa [Nat.add_sub_cancel] using this
      omega
    · have hlt2 : z2 * (z2 - 1) / 2 + u2 < (z2 + 1) * z2 / 2 := pairIdx_lt_tri h2
      have hle1 : (z2 + 1) * z2 / 2 ≤ z1 * (z1 - 1) / 2 := by
        have := tri_mono (Nat.succ_le_of_lt hgt)
        simpa [Nat.add_sub_cancel] using this
      omega
  subst hz
  exact ⟨by omega, rfl⟩

private lemma pairIdx_lt_bound {u z V : ℕ} (huz : u < z) (hzV : z < V) :
    z * (z - 1) / 2 + u < V * (V - 1) / 2 := by
  have h1 := pairIdx_lt_tri huz
  have h2 : (z + 1) * z / 2 ≤ V * (V - 1) / 2 := by
    have := tri_mono (Nat.succ_le_of_lt hzV)
    simpa [Nat.add_sub_cancel] using this
  omega

private lemma pairIdx_ge_bound {u z n : ℕ} (hnz : n ≤ z) :
    n * (n - 1) / 2 ≤ z * (z - 1) / 2 + u := by
  have := tri_mono hnz
  omega

private def part3 (n x : ℕ) : Fin 3 :=
  if x < 3 * n then 0 else if x < 5 * n then 1 else 2

private lemma e8_eq (n : ℕ) : 8 * n * (8 * n - 1) / 2 = 4 * n * (8 * n - 1) := by
  have h : 8 * n * (8 * n - 1) = 2 * (4 * n * (8 * n - 1)) := by ring
  rw [h, Nat.mul_div_right _ (by norm_num)]

private lemma half_e8_eq (n : ℕ) : (8 * n * (8 * n - 1) / 2) / 2 = 2 * n * (8 * n - 1) := by
  rw [e8_eq]
  have h : 4 * n * (8 * n - 1) = 2 * (2 * n * (8 * n - 1)) := by ring
  rw [h, Nat.mul_div_right _ (by norm_num)]

private lemma list_getD_append_left {α : Type*} (a b : List α) (i : ℕ) (d : α) (h : i < a.length) :
    (a ++ b).getD i d = a.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private lemma list_getD_append_right {α : Type*} (a b : List α) (i : ℕ) (d : α) (h : a.length ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

end PEqualNP.Outside.L_clb_302_aux

theorem PEqualNP.Outside.L_clb_302 :
  ∀ n w : Nat, 1 ≤ n →
    let clique := fun (v r : Nat) (bits : List Bool) =>
      ∃ vs : List Nat, vs.Nodup ∧ vs.length = r ∧ (∀ u ∈ vs, u < v) ∧
        ∀ u ∈ vs, ∀ z ∈ vs, u < z →
          bits.getD (z * (z - 1) / 2 + u) false = true
    ∃ fixed : List Bool,
      (∀ yes no : List Bool, yes.length = no.length → ∀ i : Nat,
        ((yes ++ fixed).getD i false = true ∧ (no ++ fixed).getD i false = false) ↔
          (yes.getD i false = true ∧ no.getD i false = false)) ∧
      (∀ r : Nat, 4 ≤ r → ∀ bits : List Bool,
        bits.length = n * (n - 1) / 2 → bits.count true = w →
        (bits ++ fixed).length = 8 * n * (8 * n - 1) / 2 ∧
        (bits ++ fixed).count true = (8 * n * (8 * n - 1) / 2) / 2 ∧
        (clique (8 * n) r (bits ++ fixed) ↔ clique n r bits) ∧
        (∀ v : Nat, 3 * n ≤ v → v < 8 * n →
          (bits ++ fixed).getD (v * (v - 1) / 2 + n) false = true)) := by
  classical
  intro n w hn
  set En : ℕ := n * (n - 1) / 2
  set E8 : ℕ := 8 * n * (8 * n - 1) / 2
  set H : ℕ := E8 / 2
  have hE8 : E8 = 4 * n * (8 * n - 1) := PEqualNP.Outside.L_clb_302_aux.e8_eq n
  have hH : H = 2 * n * (8 * n - 1) := PEqualNP.Outside.L_clb_302_aux.half_e8_eq n
  have hEn_le_E8 : En ≤ E8 := PEqualNP.Outside.L_clb_302_aux.tri_mono (by omega)

  by_cases hw : w ≤ En
  swap
  · refine ⟨[], ?_, ?_⟩
    · intro yes no _ i; simp
    · intro r _ bits hlen hcnt
      have hle : bits.count true ≤ bits.length := List.count_le_length
      omega

  set M : Finset ℕ := (Finset.Ico (3 * n) (8 * n)).image (fun v => v * (v - 1) / 2 + n)
  set A : Finset ℕ := Finset.Ico n (3 * n)
  set B : Finset ℕ := Finset.Ico (3 * n) (5 * n)
  set C : Finset ℕ := Finset.Ico (5 * n) (8 * n)
  set P3 : Finset (ℕ × ℕ) := (A ×ˢ B) ∪ (A ×ˢ C) ∪ (B ×ˢ C)
  set K3 : Finset ℕ := P3.image (fun p => p.2 * (p.2 - 1) / 2 + p.1)
  have hP3_prop : ∀ p ∈ P3, n ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < 8 * n ∧
      PEqualNP.Outside.L_clb_302_aux.part3 n p.1 ≠ PEqualNP.Outside.L_clb_302_aux.part3 n p.2 := by
    intro ⟨u, z⟩ hp
    simp only [P3, A, B, C, Finset.mem_union, Finset.mem_product, Finset.mem_Ico] at hp
    rcases hp with (⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩) | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · refine ⟨h1, by omega, by omega, ?_⟩
      simp [PEqualNP.Outside.L_clb_302_aux.part3, h2, show ¬ z < 3 * n by omega, h4]
    · refine ⟨h1, by omega, by omega, ?_⟩
      simp [PEqualNP.Outside.L_clb_302_aux.part3, h2, show ¬ z < 3 * n by omega, show ¬ z < 5 * n by omega]
    · refine ⟨by omega, by omega, h4, ?_⟩
      simp [PEqualNP.Outside.L_clb_302_aux.part3, show ¬ u < 3 * n by omega, h2,
        show ¬ z < 3 * n by omega, show ¬ z < 5 * n by omega]
  have hM_sub_K3 : M ⊆ K3 := by
    intro idx hidx
    rcases Finset.mem_image.mp hidx with ⟨v, hv, rfl⟩
    rw [Finset.mem_Ico] at hv
    apply Finset.mem_image.mpr
    refine ⟨(n, v), ?_, rfl⟩
    simp only [P3, A, B, C, Finset.mem_union, Finset.mem_product, Finset.mem_Ico]
    by_cases hv5 : v < 5 * n
    · left; left; exact ⟨⟨le_rfl, by omega⟩, ⟨hv.1, hv5⟩⟩
    · left; right; exact ⟨⟨le_rfl, by omega⟩, ⟨by omega, hv.2⟩⟩
  have hM_card : M.card = 5 * n := by
    rw [Finset.card_image_of_injOn]
    · simp only [Nat.card_Ico]; omega
    · intro v1 hv1 v2 hv2 heq
      rw [Finset.mem_coe, Finset.mem_Ico] at hv1 hv2
      exact (PEqualNP.Outside.L_clb_302_aux.pairIdx_inj (by omega) (by omega) heq).2
  have hK3_card : K3.card = 16 * n ^ 2 := by
    rw [Finset.card_image_of_injOn]
    · have hd1 : Disjoint (A ×ˢ B) (A ×ˢ C) := by
        rw [Finset.disjoint_left]
        intro ⟨u, z⟩ h1 h2
        simp only [A, B, C, Finset.mem_product, Finset.mem_Ico] at h1 h2; omega
      have hd2 : Disjoint ((A ×ˢ B) ∪ (A ×ˢ C)) (B ×ˢ C) := by
        rw [Finset.disjoint_left]
        intro ⟨u, z⟩ h1 h2
        simp only [A, B, C, Finset.mem_union, Finset.mem_product, Finset.mem_Ico] at h1 h2; omega
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
          Finset.card_product, Finset.card_product, Finset.card_product]
      simp only [A, B, C, Nat.card_Ico]
      have hA : 3 * n - n = 2 * n := by omega
      have hB : 5 * n - 3 * n = 2 * n := by omega
      have hC : 8 * n - 5 * n = 3 * n := by omega
      rw [hA, hB, hC]; ring
    · intro p1 hp1 p2 hp2 heq
      have h1 := hP3_prop p1 hp1
      have h2 := hP3_prop p2 hp2
      have hij := PEqualNP.Outside.L_clb_302_aux.pairIdx_inj h1.2.1 h2.2.1 heq
      exact Prod.ext hij.1 hij.2
  have h5n_le_Hw : 5 * n ≤ H - w := by
    have h2En : 2 * En ≤ n * (n - 1) := Nat.mul_div_le (n * (n - 1)) 2
    have hEn_le : En ≤ n * n := by
      have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      omega
    have hHval : H = 16 * n ^ 2 - 2 * n := by
      rw [hH]
      cases n with
      | zero => omega
      | succ k =>
        have h8 : 8 * (k + 1) - 1 = 8 * k + 7 := by omega
        rw [h8]
        have hadd : 2 * (k + 1) * (8 * k + 7) + 2 * (k + 1) = 16 * (k + 1) ^ 2 := by ring
        omega
    have h1 : w + 7 * n ≤ 16 * n ^ 2 := by nlinarith
    omega
  have hHw_le_K3 : H - w ≤ 16 * n ^ 2 := by
    have hHval : H ≤ 16 * n ^ 2 := by
      rw [hH]
      have : 8 * n - 1 ≤ 8 * n := Nat.sub_le _ 1
      calc 2 * n * (8 * n - 1) ≤ 2 * n * (8 * n) := Nat.mul_le_mul_left _ this
        _ = 16 * n ^ 2 := by ring
    omega
  have hextra_le : H - w - 5 * n ≤ (K3 \ M).card := by
    rw [Finset.card_sdiff_of_subset hM_sub_K3, hK3_card, hM_card]
    omega
  obtain ⟨Extra, hExtra_sub, hExtra_card⟩ := Finset.exists_subset_card_eq hextra_le
  set S : Finset ℕ := M ∪ Extra
  have hS_sub_K3 : S ⊆ K3 := Finset.union_subset hM_sub_K3 (hExtra_sub.trans Finset.sdiff_subset)
  have hS_card : S.card = H - w := by
    have hdisj : Disjoint M Extra := Finset.disjoint_left.mpr (fun x hxM hxE => (Finset.mem_sdiff.mp (hExtra_sub hxE)).2 hxM)
    rw [Finset.card_union_of_disjoint hdisj, hM_card, hExtra_card]; omega
  have hS_bounds : ∀ idx ∈ S, En ≤ idx ∧ idx < E8 := by
    intro idx hidx
    rcases Finset.mem_image.mp (hS_sub_K3 hidx) with ⟨p, hp, rfl⟩
    have hpp := hP3_prop p hp
    exact ⟨PEqualNP.Outside.L_clb_302_aux.pairIdx_ge_bound (by omega),
           PEqualNP.Outside.L_clb_302_aux.pairIdx_lt_bound hpp.2.1 hpp.2.2.1⟩
  let fixed : List Bool := List.ofFn (fun i : Fin (E8 - En) => decide (En + i.val ∈ S))
  have hfixed_len : fixed.length = E8 - En := List.length_ofFn
  have hfixed_getD : ∀ j : ℕ, j < E8 - En → fixed.getD j false = decide (En + j ∈ S) := by
    intro j hj
    simp [fixed, List.getD_eq_getElem?_getD, hj]
  have hfixed_count : fixed.count true = S.card := by
    rw [List.count_eq_countP]
    have h1 : fixed.countP (fun b => b == true) =
        (Finset.univ.filter (fun i : Fin (E8 - En) => En + i.val ∈ S)).card := by
      simp only [fixed, List.countP_ofFn, beq_iff_eq, decide_eq_true_eq]
    rw [h1]
    refine Finset.card_bij (fun i _ => En + i.val) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
    · intro i1 _ i2 _ heq; exact Fin.ext (by omega)
    · intro idx hidx
      have hb := hS_bounds idx hidx
      refine ⟨⟨idx - En, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : En + (idx - En) = idx := by omega
      rwa [this]
  refine ⟨fixed, ?_, ?_⟩
  · intro yes no hlen i
    by_cases hi : i < yes.length
    · have hi' : i < no.length := by omega
      rw [PEqualNP.Outside.L_clb_302_aux.list_getD_append_left yes fixed i false hi,
          PEqualNP.Outside.L_clb_302_aux.list_getD_append_left no fixed i false hi']
    · have hge1 : yes.length ≤ i := by omega
      have hge2 : no.length ≤ i := by omega
      rw [PEqualNP.Outside.L_clb_302_aux.list_getD_append_right yes fixed i false hge1,
          PEqualNP.Outside.L_clb_302_aux.list_getD_append_right no fixed i false hge2, hlen]
      have hyf : yes.getD i false = false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1]
      rw [hyf]
      simp
  · intro r hr bits hbits_len hbits_cnt
    have hlen_tot : (bits ++ fixed).length = E8 := by
      rw [List.length_append, hbits_len, hfixed_len]; omega
    have hcnt_tot : (bits ++ fixed).count true = H := by
      rw [List.count_append, hbits_cnt, hfixed_count, hS_card]; omega
    have hget_lt : ∀ idx : ℕ, idx < En → (bits ++ fixed).getD idx false = bits.getD idx false := fun idx hidx =>
      PEqualNP.Outside.L_clb_302_aux.list_getD_append_left bits fixed idx false (by omega)
    have hget_ge : ∀ idx : ℕ, En ≤ idx → idx < E8 → (bits ++ fixed).getD idx false = decide (idx ∈ S) := by
      intro idx h1 h2
      rw [PEqualNP.Outside.L_clb_302_aux.list_getD_append_right bits fixed idx false (by omega), hbits_len,
          hfixed_getD (idx - En) (by omega)]
      have : En + (idx - En) = idx := by omega
      rw [this]
    refine ⟨hlen_tot, hcnt_tot, ?_, ?_⟩
    · constructor
      · rintro ⟨vs, hnd, hlen_vs, hlt_vs, hedge⟩

        have hall_lt : ∀ u ∈ vs, u < n := by
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨v0, hv0, hv0_ge⟩

          have hall_ge : ∀ u ∈ vs, n ≤ u := by
            intro u hu
            by_contra hult
            have hu_lt_v0 : u < v0 := by omega
            have he := hedge u hu v0 hv0 hu_lt_v0
            have hv0_lt := hlt_vs v0 hv0
            have hidx_ge : En ≤ v0 * (v0 - 1) / 2 + u := PEqualNP.Outside.L_clb_302_aux.pairIdx_ge_bound hv0_ge
            have hidx_lt : v0 * (v0 - 1) / 2 + u < E8 := PEqualNP.Outside.L_clb_302_aux.pairIdx_lt_bound hu_lt_v0 hv0_lt
            rw [hget_ge _ hidx_ge hidx_lt, decide_eq_true_eq] at he
            rcases Finset.mem_image.mp (hS_sub_K3 he) with ⟨⟨a, b⟩, hab, heq⟩
            have habp := hP3_prop (a, b) hab
            have hij := PEqualNP.Outside.L_clb_302_aux.pairIdx_inj habp.2.1 hu_lt_v0 heq
            omega

          have hcard_vs : vs.toFinset.card = r := by rw [List.toFinset_card_of_nodup hnd, hlen_vs]
          have hnotinj : ¬ Set.InjOn (PEqualNP.Outside.L_clb_302_aux.part3 n) (vs.toFinset : Set ℕ) := by
            intro hinj
            have hle := Finset.card_le_card_of_injOn (PEqualNP.Outside.L_clb_302_aux.part3 n)
              (fun _ _ => Finset.mem_univ _) hinj
            simp only [Finset.card_univ, Fintype.card_fin] at hle
            omega
          unfold Set.InjOn at hnotinj
          push Not at hnotinj
          rcases hnotinj with ⟨u1, hu1, u2, hu2, hpeq, hne⟩
          rw [Finset.mem_coe, List.mem_toFinset] at hu1 hu2
          wlog hlt12 : u1 < u2 generalizing u1 u2
          · exact this u2 hu2 u1 hu1 hpeq.symm hne.symm (by omega)
          have he := hedge u1 hu1 u2 hu2 hlt12
          have hu2_lt := hlt_vs u2 hu2
          have hu2_ge := hall_ge u2 hu2
          have hidx_ge : En ≤ u2 * (u2 - 1) / 2 + u1 := PEqualNP.Outside.L_clb_302_aux.pairIdx_ge_bound hu2_ge
          have hidx_lt : u2 * (u2 - 1) / 2 + u1 < E8 := PEqualNP.Outside.L_clb_302_aux.pairIdx_lt_bound hlt12 hu2_lt
          rw [hget_ge _ hidx_ge hidx_lt, decide_eq_true_eq] at he
          rcases Finset.mem_image.mp (hS_sub_K3 he) with ⟨⟨a, b⟩, hab, heq⟩
          have habp := hP3_prop (a, b) hab
          have hij := PEqualNP.Outside.L_clb_302_aux.pairIdx_inj habp.2.1 hlt12 heq
          rw [hij.1, hij.2] at habp
          exact habp.2.2.2 hpeq
        refine ⟨vs, hnd, hlen_vs, hall_lt, ?_⟩
        intro u hu z hz huz
        have hz_lt := hall_lt z hz
        have hidx_lt : z * (z - 1) / 2 + u < En := PEqualNP.Outside.L_clb_302_aux.pairIdx_lt_bound huz hz_lt
        rw [← hget_lt _ hidx_lt]
        exact hedge u hu z hz huz
      · rintro ⟨vs, hnd, hlen_vs, hlt_vs, hedge⟩
        refine ⟨vs, hnd, hlen_vs, fun u hu => by have := hlt_vs u hu; omega, ?_⟩
        intro u hu z hz huz
        have hz_lt := hlt_vs z hz
        have hidx_lt : z * (z - 1) / 2 + u < En := PEqualNP.Outside.L_clb_302_aux.pairIdx_lt_bound huz hz_lt
        rw [hget_lt _ hidx_lt]
        exact hedge u hu z hz huz
    · intro v hv1 hv2
      have hidx_ge : En ≤ v * (v - 1) / 2 + n := PEqualNP.Outside.L_clb_302_aux.pairIdx_ge_bound (by omega)
      have hidx_lt : v * (v - 1) / 2 + n < E8 := PEqualNP.Outside.L_clb_302_aux.pairIdx_lt_bound (by omega) hv2
      rw [hget_ge _ hidx_ge hidx_lt, decide_eq_true_eq]
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨v, Finset.mem_Ico.mpr ⟨hv1, hv2⟩, rfl⟩
