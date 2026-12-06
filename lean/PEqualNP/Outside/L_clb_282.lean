import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_282

lemma two_mul_tri (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  have hev : Even (m * (m - 1)) := Nat.even_mul_pred_self m
  rcases hev with ⟨t, ht⟩
  omega

lemma tri_strictMono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    a * (a - 1) / 2 < b * (b - 1) / 2 := by
  have h1 := two_mul_tri a
  have h2 := two_mul_tri b
  have h3 : a * (a - 1) + 2 ≤ b * (b - 1) := by
    have h4 : (a + 1) * a ≤ b * (b - 1) := by
      have : a + 1 ≤ b := hab
      have : a ≤ b - 1 := by omega
      exact Nat.mul_le_mul ‹a + 1 ≤ b› ‹a ≤ b - 1›
    have h5 : a * (a - 1) + 2 * a = (a + 1) * a := by
      cases a with
      | zero => omega
      | succ n => simp only [Nat.add_sub_cancel]; ring
    omega
  omega

lemma tri_ne_edge {j' i j : ℕ} (hi : 0 < i) (hij : i < j) :
    j' * (j' - 1) / 2 ≠ j * (j - 1) / 2 + i := by
  have h1 := two_mul_tri j'
  have h2 := two_mul_tri j
  intro heq
  have hmul : j' * (j' - 1) = j * (j - 1) + 2 * i := by omega
  by_cases hle : j' ≤ j
  · have : j' * (j' - 1) ≤ j * (j - 1) := Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 1)
    omega
  · have hge : j + 1 ≤ j' := by omega
    have hge1 : j ≤ j' - 1 := by omega
    have hprod : (j + 1) * j ≤ j' * (j' - 1) := Nat.mul_le_mul hge hge1
    have hstep : j * (j - 1) + 2 * j = (j + 1) * j := by
      cases j with
      | zero => omega
      | succ n => simp only [Nat.add_sub_cancel]; ring
    omega

lemma edge_lt_choose2 {i j v : ℕ} (hij : i < j) (hjv : j < v) :
    j * (j - 1) / 2 + i < v * (v - 1) / 2 := by
  have h1 := two_mul_tri j
  have h2 := two_mul_tri v
  have hprod : (j + 1) * j ≤ v * (v - 1) := Nat.mul_le_mul hjv (by omega)
  have hstep : j * (j - 1) + 2 * j = (j + 1) * j := by
    cases j with
    | zero => omega
    | succ n => simp only [Nat.add_sub_cancel]; ring
  omega

lemma count_ofFn_eq_card_filter {N : ℕ} (x : Fin N → Bool) :
    (List.ofFn x).count true = (Finset.univ.filter (fun e : Fin N => x e = true)).card := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons]
    have hcard : (Finset.univ.filter (fun e : Fin (n + 1) => x e = true)).card =
        (Finset.univ.filter (fun e : Fin n => x e.succ = true)).card + (if x 0 = true then 1 else 0) := by
      have hunion : Finset.univ.filter (fun e : Fin (n + 1) => x e = true) =
          (Finset.univ.filter (fun e : Fin n => x e.succ = true)).map ⟨Fin.succ, Fin.succ_injective n⟩ ∪
          if x 0 = true then {(0 : Fin (n + 1))} else ∅ := by
        ext e
        refine Fin.cases ?_ ?_ e
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          split_ifs with h0
          · simp [h0]
          · simp [h0]
        · intro i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
          split_ifs with h0
          · simp [Fin.succ_ne_zero]
          · simp
      rw [hunion, Finset.card_union_of_disjoint]
      · rw [Finset.card_map]
        split_ifs <;> simp
      · rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at he1
        rcases he1 with ⟨i, _, rfl⟩
        split_ifs at he2 with h0
        · simp only [Finset.mem_singleton] at he2
          exact Fin.succ_ne_zero i he2
        · simp at he2
    rw [hcard, ih (fun i => x i.succ)]
    cases hx : x 0 <;> simp

end PEqualNP.Outside.L_clb_282

theorem PEqualNP.Outside.L_clb_282 :
  ∀ (v k a b : ℕ), 2*b < v → 3 ≤ k → a < b → ∀ h : PEqualNP.CircuitLowerBounds.Circuit,
    (∀ x : Fin (v * (v - 1) / 2) → Bool, (List.ofFn x).count true = b → h.eval (List.ofFn x) = true) →
    let K := (fun (x : Fin (v * (v - 1) / 2) → Bool) => ∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)
    let bad := fun x : Fin (v * (v - 1) / 2) → Bool => a < (List.ofFn x).count true ∧ (List.ofFn x).count true ≤ b ∧ ¬ K x ∧ h.eval (List.ofFn x) = true
    2^b ≤ Nat.card {y : Fin (v * (v - 1) / 2) → Bool // bad y ∧ ∀ z, bad z → (∀ e, y e = true → z e = true) → z = y} := by
  intro v k a b hbv hk hab h hacc K bad
  let N := v * (v - 1) / 2
  let leaf : (Fin b → Bool) → Fin b → ℕ := fun f r => 2 * r.val + 1 + if f r then 1 else 0
  have hleaf_ge : ∀ f r, 1 ≤ leaf f r := fun f r => by dsimp only [leaf]; omega
  have hleaf_lt : ∀ f r, leaf f r < v := fun f r => by
    dsimp only [leaf]; have := r.isLt; split_ifs <;> omega
  let edgeIdx : (Fin b → Bool) → Fin b → Fin N := fun f r =>
    ⟨leaf f r * (leaf f r - 1) / 2, by
      have hlt := PEqualNP.Outside.L_clb_282.edge_lt_choose2 (i := 0) (j := leaf f r) (v := v)
        (by have := hleaf_ge f r; omega) (hleaf_lt f r)
      simpa [N] using hlt⟩
  have hleaf_inj_r : ∀ f, Function.Injective (leaf f) := by
    intro f r1 r2 heq
    dsimp only [leaf] at heq
    apply Fin.ext
    split_ifs at heq <;> omega
  have hedgeIdx_inj : ∀ f, Function.Injective (edgeIdx f) := by
    intro f r1 r2 heq
    have hval : leaf f r1 * (leaf f r1 - 1) / 2 = leaf f r2 * (leaf f r2 - 1) / 2 :=
      congrArg Fin.val heq
    have hleq : leaf f r1 = leaf f r2 := by
      rcases lt_trichotomy (leaf f r1) (leaf f r2) with hlt | heq' | hgt
      · exact absurd hval (ne_of_lt (PEqualNP.Outside.L_clb_282.tri_strictMono (hleaf_ge f r1) hlt))
      · exact heq'
      · exact absurd hval.symm (ne_of_lt (PEqualNP.Outside.L_clb_282.tri_strictMono (hleaf_ge f r2) hgt))
    exact hleaf_inj_r f hleq
  let star : (Fin b → Bool) → Fin N → Bool := fun f e =>
    decide (∃ r : Fin b, edgeIdx f r = e)
  have hstar_count : ∀ f, (List.ofFn (star f)).count true = b := by
    intro f
    rw [PEqualNP.Outside.L_clb_282.count_ofFn_eq_card_filter]
    have hfilt : Finset.univ.filter (fun e : Fin N => star f e = true) =
        Finset.univ.image (edgeIdx f) := by
      ext e
      simp [star]
    rw [hfilt, Finset.card_image_of_injective _ (hedgeIdx_inj f), Finset.card_univ, Fintype.card_fin]
  have hstar_noK : ∀ f, ¬ K (star f) := by
    intro f ⟨S, hScard, hSedge⟩
    have hv0 : 0 < v := by omega
    let z0 : Fin v := ⟨0, hv0⟩
    have hcard_erase : 2 ≤ (S.erase z0).card := by
      have := Finset.card_erase_le (a := z0) (s := S)
      by_cases hmem : z0 ∈ S
      · rw [Finset.card_erase_of_mem hmem]; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    have h1lt : 1 < (S.erase z0).card := by omega
    rcases Finset.one_lt_card.mp h1lt with ⟨u, hu, w, hw, huw⟩
    have huS : u ∈ S := Finset.mem_of_mem_erase hu
    have hwS : w ∈ S := Finset.mem_of_mem_erase hw
    have hu0 : 0 < u.val := by
      have hne : u ≠ z0 := Finset.ne_of_mem_erase hu
      have : u.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      omega
    have hw0 : 0 < w.val := by
      have hne : w ≠ z0 := Finset.ne_of_mem_erase hw
      have : w.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      omega
    have hpair : ∃ i j : Fin v, i ∈ S ∧ j ∈ S ∧ 0 < i.val ∧ i.val < j.val := by
      rcases lt_or_gt_of_ne (fun hval => huw (Fin.ext hval)) with hlt | hgt
      · exact ⟨u, w, huS, hwS, hu0, hlt⟩
      · exact ⟨w, u, hwS, huS, hw0, hgt⟩
    rcases hpair with ⟨i, j, hiS, hjS, hi0, hij⟩
    have hget := hSedge i hiS j hjS hij
    have hltN : j.val * (j.val - 1) / 2 + i.val < N :=
      PEqualNP.Outside.L_clb_282.edge_lt_choose2 hij j.isLt
    have hlen : (List.ofFn (star f)).length = N := List.length_ofFn
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_ofFn] at hget
    simp only [star, decide_eq_true_eq] at hget
    rcases hget with ⟨r, hr⟩
    have hval : leaf f r * (leaf f r - 1) / 2 = j.val * (j.val - 1) / 2 + i.val :=
      congrArg Fin.val hr
    exact PEqualNP.Outside.L_clb_282.tri_ne_edge hi0 hij hval
  have hstar_bad : ∀ f, bad (star f) := by
    intro f
    refine ⟨?_, ?_, hstar_noK f, hacc (star f) (hstar_count f)⟩
    · rw [hstar_count f]; exact hab
    · rw [hstar_count f]
  have hstar_max : ∀ f z, bad z → (∀ e, star f e = true → z e = true) → z = star f := by
    intro f z hz hle
    let A := Finset.univ.filter (fun e : Fin N => star f e = true)
    let B := Finset.univ.filter (fun e : Fin N => z e = true)
    have hAB : A ⊆ B := by
      intro e he
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact hle e he
    have hAcard : A.card = b := by
      rw [← PEqualNP.Outside.L_clb_282.count_ofFn_eq_card_filter, hstar_count f]
    have hBcard : B.card ≤ b := by
      rw [← PEqualNP.Outside.L_clb_282.count_ofFn_eq_card_filter]; exact hz.2.1
    have heqAB : A = B := Finset.eq_of_subset_of_card_le hAB (by omega)
    funext e
    have hmem : e ∈ A ↔ e ∈ B := by rw [heqAB]
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases hze : z e <;> cases hfe : star f e <;> simp_all
  let emb : (Fin b → Bool) → {y : Fin N → Bool // bad y ∧ ∀ z, bad z → (∀ e, y e = true → z e = true) → z = y} :=
    fun f => ⟨star f, hstar_bad f, hstar_max f⟩
  have hemb_inj : Function.Injective emb := by
    intro f1 f2 heq
    have hstar_eq : star f1 = star f2 := congrArg Subtype.val heq
    funext r
    have h1 : star f1 (edgeIdx f1 r) = true := by simp [star]
    rw [hstar_eq] at h1
    simp only [star, decide_eq_true_eq] at h1
    rcases h1 with ⟨r', hr'⟩
    have hval : leaf f2 r' * (leaf f2 r' - 1) / 2 = leaf f1 r * (leaf f1 r - 1) / 2 :=
      congrArg Fin.val hr'
    have hleq : leaf f2 r' = leaf f1 r := by
      rcases lt_trichotomy (leaf f2 r') (leaf f1 r) with hlt | heq' | hgt
      · exact absurd hval (ne_of_lt (PEqualNP.Outside.L_clb_282.tri_strictMono (hleaf_ge f2 r') hlt))
      · exact heq'
      · exact absurd hval.symm (ne_of_lt (PEqualNP.Outside.L_clb_282.tri_strictMono (hleaf_ge f1 r) hgt))
    dsimp only [leaf] at hleq
    have hr_eq : r' = r := Fin.ext (by split_ifs at hleq <;> omega)
    subst hr_eq
    cases hf1 : f1 r' <;> cases hf2 : f2 r' <;> simp_all
  have hcard_le : Nat.card (Fin b → Bool) ≤
      Nat.card {y : Fin N → Bool // bad y ∧ ∀ z, bad z → (∀ e, y e = true → z e = true) → z = y} :=
    Nat.card_le_card_of_injective emb hemb_inj
  have hcard_dom : Nat.card (Fin b → Bool) = 2 ^ b := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard_dom]
  exact hcard_le
