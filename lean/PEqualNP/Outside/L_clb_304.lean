import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_304_aux

open PEqualNP.CircuitLowerBounds

private lemma tri_succ (z : ℕ) : (z + 1) * z / 2 = z * (z - 1) / 2 + z := by
  cases z with
  | zero => simp
  | succ k =>
    have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [h1, Nat.add_sub_cancel, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

private lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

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
        simpa [Nat.add_sub_cancel] using tri_mono (Nat.succ_le_of_lt hlt)
      omega
    · have hlt2 : z2 * (z2 - 1) / 2 + u2 < (z2 + 1) * z2 / 2 := pairIdx_lt_tri h2
      have hle1 : (z2 + 1) * z2 / 2 ≤ z1 * (z1 - 1) / 2 := by
        simpa [Nat.add_sub_cancel] using tri_mono (Nat.succ_le_of_lt hgt)
      omega
  subst hz
  exact ⟨by omega, rfl⟩

private lemma pairIdx_lt_bound {u z V : ℕ} (huz : u < z) (hzV : z < V) :
    z * (z - 1) / 2 + u < V * (V - 1) / 2 := by
  have h1 := pairIdx_lt_tri huz
  have h2 : (z + 1) * z / 2 ≤ V * (V - 1) / 2 := by
    simpa [Nat.add_sub_cancel] using tri_mono (Nat.succ_le_of_lt hzV)
  omega

private lemma pairIdx_ge_bound {u z n : ℕ} (hnz : n ≤ z) :
    n * (n - 1) / 2 ≤ z * (z - 1) / 2 + u := by
  have := tri_mono hnz; omega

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

private lemma exists_fixed_suffix (n w : ℕ) (hn : 1 ≤ n) :
    let clique := fun (v r : Nat) (bits : List Bool) =>
      ∃ vs : List Nat, vs.Nodup ∧ vs.length = r ∧ (∀ u ∈ vs, u < v) ∧
        ∀ u ∈ vs, ∀ z ∈ vs, u < z →
          bits.getD (z * (z - 1) / 2 + u) false = true
    ∃ fixed : List Bool,
      fixed.length = 8 * n * (8 * n - 1) / 2 - n * (n - 1) / 2 ∧
      ∀ r : Nat, 4 ≤ r → ∀ bits : List Bool,
        bits.length = n * (n - 1) / 2 → bits.count true = w →
        (bits ++ fixed).length = 8 * n * (8 * n - 1) / 2 ∧
        (bits ++ fixed).count true = (8 * n * (8 * n - 1) / 2) / 2 ∧
        (clique (8 * n) r (bits ++ fixed) ↔ clique n r bits) := by
  classical
  set En : ℕ := n * (n - 1) / 2
  set E8 : ℕ := 8 * n * (8 * n - 1) / 2
  set H : ℕ := E8 / 2
  have hE8 : E8 = 4 * n * (8 * n - 1) := e8_eq n
  have hH : H = 2 * n * (8 * n - 1) := half_e8_eq n
  have hEn_le_E8 : En ≤ E8 := tri_mono (by omega)
  by_cases hw : w ≤ En
  swap
  · refine ⟨List.replicate (E8 - En) false, List.length_replicate, ?_⟩
    intro r _ bits hlen hcnt
    have hle : bits.count true ≤ bits.length := List.count_le_length
    omega
  set A : Finset ℕ := Finset.Ico n (3 * n)
  set B : Finset ℕ := Finset.Ico (3 * n) (5 * n)
  set C : Finset ℕ := Finset.Ico (5 * n) (8 * n)
  set P3 : Finset (ℕ × ℕ) := (A ×ˢ B) ∪ (A ×ˢ C) ∪ (B ×ˢ C)
  set K3 : Finset ℕ := P3.image (fun p => p.2 * (p.2 - 1) / 2 + p.1)
  have hP3_prop : ∀ p ∈ P3, n ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < 8 * n ∧ part3 n p.1 ≠ part3 n p.2 := by
    intro ⟨u, z⟩ hp
    simp only [P3, A, B, C, Finset.mem_union, Finset.mem_product, Finset.mem_Ico] at hp
    rcases hp with (⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩) | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · refine ⟨h1, by omega, by omega, ?_⟩
      simp [part3, h2, show ¬ z < 3 * n by omega, h4]
    · refine ⟨h1, by omega, by omega, ?_⟩
      simp [part3, h2, show ¬ z < 3 * n by omega, show ¬ z < 5 * n by omega]
    · refine ⟨by omega, by omega, h4, ?_⟩
      simp [part3, show ¬ u < 3 * n by omega, h2, show ¬ z < 3 * n by omega, show ¬ z < 5 * n by omega]
  have hK3_card : K3.card = 16 * n ^ 2 := by
    rw [Finset.card_image_of_injOn]
    · have hd1 : Disjoint (A ×ˢ B) (A ×ˢ C) := by
        rw [Finset.disjoint_left]; intro ⟨u, z⟩ h1 h2
        simp only [A, B, C, Finset.mem_product, Finset.mem_Ico] at h1 h2; omega
      have hd2 : Disjoint ((A ×ˢ B) ∪ (A ×ˢ C)) (B ×ˢ C) := by
        rw [Finset.disjoint_left]; intro ⟨u, z⟩ h1 h2
        simp only [A, B, C, Finset.mem_union, Finset.mem_product, Finset.mem_Ico] at h1 h2; omega
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
          Finset.card_product, Finset.card_product, Finset.card_product]
      simp only [A, B, C, Nat.card_Ico]
      have hA : 3 * n - n = 2 * n := by omega
      have hB : 5 * n - 3 * n = 2 * n := by omega
      have hC : 8 * n - 5 * n = 3 * n := by omega
      rw [hA, hB, hC]; ring
    · intro p1 hp1 p2 hp2 heq
      have h1 := hP3_prop p1 hp1; have h2 := hP3_prop p2 hp2
      have hij := pairIdx_inj h1.2.1 h2.2.1 heq
      exact Prod.ext hij.1 hij.2
  have hw_le_H : w ≤ H := by
    have h2En : 2 * En ≤ n * (n - 1) := Nat.mul_div_le _ 2
    have hEn_le : En ≤ n * n := by
      have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1); omega
    have hHval : H = 16 * n ^ 2 - 2 * n := by
      rw [hH]
      cases n with
      | zero => omega
      | succ k =>
        have h8 : 8 * (k + 1) - 1 = 8 * k + 7 := by omega
        rw [h8]
        have hadd : 2 * (k + 1) * (8 * k + 7) + 2 * (k + 1) = 16 * (k + 1) ^ 2 := by ring
        omega
    have : w + 2 * n ≤ 16 * n ^ 2 := by nlinarith
    omega
  have hHw_le_K3 : H - w ≤ K3.card := by
    rw [hK3_card]
    have hHval : H ≤ 16 * n ^ 2 := by
      rw [hH]
      calc 2 * n * (8 * n - 1) ≤ 2 * n * (8 * n) := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
        _ = 16 * n ^ 2 := by ring
    omega
  obtain ⟨S, hS_sub_K3, hS_card⟩ := Finset.exists_subset_card_eq hHw_le_K3
  have hS_bounds : ∀ idx ∈ S, En ≤ idx ∧ idx < E8 := by
    intro idx hidx
    rcases Finset.mem_image.mp (hS_sub_K3 hidx) with ⟨p, hp, rfl⟩
    have hpp := hP3_prop p hp
    exact ⟨pairIdx_ge_bound (by omega), pairIdx_lt_bound hpp.2.1 hpp.2.2.1⟩
  let fixed : List Bool := List.ofFn (fun i : Fin (E8 - En) => decide (En + i.val ∈ S))
  have hfixed_len : fixed.length = E8 - En := List.length_ofFn
  have hfixed_getD : ∀ j : ℕ, j < E8 - En → fixed.getD j false = decide (En + j ∈ S) := by
    intro j hj; simp [fixed, List.getD_eq_getElem?_getD, hj]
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
  refine ⟨fixed, hfixed_len, ?_⟩
  intro r hr bits hbits_len hbits_cnt
  have hlen_tot : (bits ++ fixed).length = E8 := by rw [List.length_append, hbits_len, hfixed_len]; omega
  have hcnt_tot : (bits ++ fixed).count true = H := by rw [List.count_append, hbits_cnt, hfixed_count, hS_card]; omega
  have hget_lt : ∀ idx : ℕ, idx < En → (bits ++ fixed).getD idx false = bits.getD idx false := fun idx hidx =>
    list_getD_append_left bits fixed idx false (by omega)
  have hget_ge : ∀ idx : ℕ, En ≤ idx → idx < E8 → (bits ++ fixed).getD idx false = decide (idx ∈ S) := by
    intro idx h1 h2
    rw [list_getD_append_right bits fixed idx false (by omega), hbits_len, hfixed_getD (idx - En) (by omega)]
    have : En + (idx - En) = idx := by omega
    rw [this]
  refine ⟨hlen_tot, hcnt_tot, ?_⟩
  constructor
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
        rw [hget_ge _ (pairIdx_ge_bound hv0_ge) (pairIdx_lt_bound hu_lt_v0 hv0_lt), decide_eq_true_eq] at he
        rcases Finset.mem_image.mp (hS_sub_K3 he) with ⟨⟨a, b⟩, hab, heq⟩
        have habp := hP3_prop (a, b) hab
        have hij := pairIdx_inj habp.2.1 hu_lt_v0 heq
        omega
      have hcard_vs : vs.toFinset.card = r := by rw [List.toFinset_card_of_nodup hnd, hlen_vs]
      have hnotinj : ¬ Set.InjOn (part3 n) (vs.toFinset : Set ℕ) := by
        intro hinj
        have hle := Finset.card_le_card_of_injOn (part3 n) (fun _ _ => Finset.mem_univ _) hinj
        simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
      unfold Set.InjOn at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨u1, hu1, u2, hu2, hpeq, hne⟩
      rw [Finset.mem_coe, List.mem_toFinset] at hu1 hu2
      wlog hlt12 : u1 < u2 generalizing u1 u2
      · exact this u2 hu2 u1 hu1 hpeq.symm hne.symm (by omega)
      have he := hedge u1 hu1 u2 hu2 hlt12
      rw [hget_ge _ (pairIdx_ge_bound (hall_ge u2 hu2)) (pairIdx_lt_bound hlt12 (hlt_vs u2 hu2)), decide_eq_true_eq] at he
      rcases Finset.mem_image.mp (hS_sub_K3 he) with ⟨⟨a, b⟩, hab, heq⟩
      have habp := hP3_prop (a, b) hab
      have hij := pairIdx_inj habp.2.1 hlt12 heq
      rw [hij.1, hij.2] at habp
      exact habp.2.2.2 hpeq
    refine ⟨vs, hnd, hlen_vs, hall_lt, ?_⟩
    intro u hu z hz huz
    rw [← hget_lt _ (pairIdx_lt_bound huz (hall_lt z hz))]
    exact hedge u hu z hz huz
  · rintro ⟨vs, hnd, hlen_vs, hlt_vs, hedge⟩
    refine ⟨vs, hnd, hlen_vs, fun u hu => by have := hlt_vs u hu; omega, ?_⟩
    intro u hu z hz huz
    rw [hget_lt _ (pairIdx_lt_bound huz (hlt_vs z hz))]
    exact hedge u hu z hz huz

private def remapWire (En : ℕ) (fixed : List Bool) (k : ℕ) : ℕ :=
  if k < En then k
  else if k < En + fixed.length then (if fixed.getD (k - En) false then En + 1 else En)
  else k - fixed.length + 2

private def remapGate (En : ℕ) (fixed : List Bool) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (remapWire En fixed)⟩

private def evalGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private lemma evalGates_remap (En : ℕ) (fixed : List Bool) :
    ∀ (gs : List Gate) (wd wc : List Bool),
      wd.length + fixed.length = wc.length + 2 →
      En + 2 ≤ wd.length →
      (∀ k : ℕ, wd.getD (remapWire En fixed k) false = wc.getD k false) →
      ∀ k : ℕ, (evalGates (gs.map (remapGate En fixed)) wd).getD (remapWire En fixed k) false =
        (evalGates gs wc).getD k false := by
  intro gs
  induction gs with
  | nil =>
    intro wd wc _ _ hinv k
    simpa [evalGates] using hinv k
  | cons g gs ih =>
    intro wd wc hlen hge hinv k
    simp only [List.map_cons, evalGates, List.foldl_cons]
    have hmap_eq : ((remapGate En fixed g).inputs.map (fun i => wd.getD i false)) =
        (g.inputs.map (fun i => wc.getD i false)) := by
      simp only [remapGate, List.map_map]
      refine List.map_congr_left (fun i _ => ?_)
      exact hinv i
    set val : Bool := g.op.eval (g.inputs.map (fun i => wc.getD i false))
    have hval_eq : (remapGate En fixed g).op.eval ((remapGate En fixed g).inputs.map (fun i => wd.getD i false)) = val := by
      rw [hmap_eq]; rfl
    rw [hval_eq]
    refine ih (wd ++ [val]) (wc ++ [val]) (by simp; omega) (by simp; omega) ?_ k
    intro j
    by_cases hj1 : j < En
    · have hrem : remapWire En fixed j = j := by simp [remapWire, hj1]
      rw [hrem, list_getD_append_left wd [val] j false (by omega),
          list_getD_append_left wc [val] j false (by omega)]
      simpa [hrem] using hinv j
    · by_cases hj2 : j < En + fixed.length
      · have hrem : remapWire En fixed j = if fixed.getD (j - En) false then En + 1 else En := by
          simp [remapWire, hj1, hj2]
        have hrem_lt : remapWire En fixed j < wd.length := by rw [hrem]; split_ifs <;> omega
        rw [list_getD_append_left wd [val] _ false hrem_lt,
            list_getD_append_left wc [val] j false (by omega)]
        exact hinv j
      · have hrem : remapWire En fixed j = j - fixed.length + 2 := by simp [remapWire, hj1, hj2]
        rw [hrem]
        by_cases hj3 : j < wc.length
        · have hlt_d : j - fixed.length + 2 < wd.length := by omega
          rw [list_getD_append_left wd [val] _ false hlt_d,
              list_getD_append_left wc [val] j false hj3]
          simpa [hrem] using hinv j
        · by_cases hj4 : j = wc.length
          · subst hj4
            have heq_d : wc.length - fixed.length + 2 = wd.length := by omega
            rw [heq_d]
            simp [List.getD_eq_getElem?_getD]
          · have hgt_c : wc.length + 1 ≤ j := by omega
            have hgt_d : wd.length + 1 ≤ j - fixed.length + 2 := by omega
            have hnone_d : (wd ++ [val])[j - fixed.length + 2]? = none :=
              List.getElem?_eq_none (by simp; omega)
            have hnone_c : (wc ++ [val])[j]? = none :=
              List.getElem?_eq_none (by simp; omega)
            simp [List.getD_eq_getElem?_getD, hnone_d, hnone_c]

end PEqualNP.Outside.L_clb_304_aux

theorem PEqualNP.Outside.L_clb_304 :
  ∀ (n w r : Nat), 1 ≤ n → 4 ≤ r →
    let clique := fun (v r : Nat) (bits : List Bool) =>
      ∃ vs : List Nat, vs.Nodup ∧ vs.length = r ∧ (∀ u ∈ vs, u < v) ∧
        ∀ u ∈ vs, ∀ z ∈ vs, u < z →
          bits.getD (z * (z - 1) / 2 + u) false = true
    ∀ c : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 c →
      (∀ ys : List Bool, ys.length = 8 * n * (8 * n - 1) / 2 →
        ys.count true = (8 * n * (8 * n - 1) / 2) / 2 →
        (c.eval ys = true ↔ clique (8 * n) r ys)) →
      ∃ d : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 d ∧ d.size = c.size + 2 ∧
        ∀ xs : List Bool, xs.length = n * (n - 1) / 2 → xs.count true = w →
          (d.eval xs = true ↔ clique n r xs) := by
  classical
  intro n w r hn hr clique c hc_mono hc_spec
  set En : ℕ := n * (n - 1) / 2
  set E8 : ℕ := 8 * n * (8 * n - 1) / 2
  obtain ⟨fixed, hfixed_len, hfixed_spec⟩ := PEqualNP.Outside.L_clb_304_aux.exists_fixed_suffix n w hn
  let gF : PEqualNP.CircuitLowerBounds.Gate := ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩
  let gT : PEqualNP.CircuitLowerBounds.Gate := ⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩
  let d : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := gF :: gT :: c.gates.map (PEqualNP.Outside.L_clb_304_aux.remapGate En fixed)
      output := PEqualNP.Outside.L_clb_304_aux.remapWire En fixed c.output }
  refine ⟨d, ?_, ?_, ?_⟩
  · intro g hg
    simp only [d, List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | rfl | ⟨g0, hg0, rfl⟩
    · exact ⟨Or.inr rfl, by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · have h0 := hc_mono g0 hg0
      exact ⟨h0.1, by simp [PEqualNP.Outside.L_clb_304_aux.remapGate, h0.2]⟩
  · change (gF :: gT :: c.gates.map (PEqualNP.Outside.L_clb_304_aux.remapGate En fixed)).length = c.gates.length + 2
    simp
  · intro xs hxs_len hxs_cnt
    obtain ⟨hlen8, hcnt8, hclq⟩ := hfixed_spec r hr xs hxs_len hxs_cnt
    have heval_eq : d.eval xs = c.eval (xs ++ fixed) := by
      have hfold : d.wires xs =
          PEqualNP.Outside.L_clb_304_aux.evalGates
            (c.gates.map (PEqualNP.Outside.L_clb_304_aux.remapGate En fixed)) (xs ++ [false, true]) := by
        simp only [PEqualNP.CircuitLowerBounds.Circuit.wires, d, List.foldl_cons, gF, gT,
          PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_nil, List.any_nil, List.all_nil,
          List.append_assoc, List.cons_append, List.nil_append]
        rfl
      have hfold_c : c.wires (xs ++ fixed) =
          PEqualNP.Outside.L_clb_304_aux.evalGates c.gates (xs ++ fixed) := rfl
      change (d.wires xs).getD (PEqualNP.Outside.L_clb_304_aux.remapWire En fixed c.output) false =
        (c.wires (xs ++ fixed)).getD c.output false
      rw [hfold, hfold_c]
      apply PEqualNP.Outside.L_clb_304_aux.evalGates_remap En fixed c.gates (xs ++ [false, true]) (xs ++ fixed)
      · simp; omega
      · simp [hxs_len]
      · intro k
        by_cases hk1 : k < En
        · have hrem : PEqualNP.Outside.L_clb_304_aux.remapWire En fixed k = k := by
            simp [PEqualNP.Outside.L_clb_304_aux.remapWire, hk1]
          rw [hrem,
              PEqualNP.Outside.L_clb_304_aux.list_getD_append_left xs [false, true] k false (by omega),
              PEqualNP.Outside.L_clb_304_aux.list_getD_append_left xs fixed k false (by omega)]
        · by_cases hk2 : k < En + fixed.length
          · have hrem : PEqualNP.Outside.L_clb_304_aux.remapWire En fixed k =
                if fixed.getD (k - En) false then En + 1 else En := by
              simp [PEqualNP.Outside.L_clb_304_aux.remapWire, hk1, hk2]
            rw [hrem, PEqualNP.Outside.L_clb_304_aux.list_getD_append_right xs fixed k false (by omega), hxs_len]
            cases hb : fixed.getD (k - En) false
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [PEqualNP.Outside.L_clb_304_aux.list_getD_append_right xs [false, true] En false (by omega), hxs_len]
              simp
            · simp only [↓reduceIte]
              rw [PEqualNP.Outside.L_clb_304_aux.list_getD_append_right xs [false, true] (En + 1) false (by omega), hxs_len]
              have : En + 1 - En = 1 := by omega
              rw [this]; simp
          · have hrem : PEqualNP.Outside.L_clb_304_aux.remapWire En fixed k = k - fixed.length + 2 := by
              simp [PEqualNP.Outside.L_clb_304_aux.remapWire, hk1, hk2]
            rw [hrem]
            have hnone_d : (xs ++ [false, true])[k - fixed.length + 2]? = none :=
              List.getElem?_eq_none (by simp [hxs_len]; omega)
            have hnone_c : (xs ++ fixed)[k]? = none :=
              List.getElem?_eq_none (by simp [hxs_len]; omega)
            simp [List.getD_eq_getElem?_getD, hnone_d, hnone_c]
    rw [heval_eq, hc_spec (xs ++ fixed) hlen8 hcnt8]
    exact hclq
