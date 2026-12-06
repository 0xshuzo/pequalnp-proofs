import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_822_aux
open PEqualNP.CircuitLowerBounds

lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

lemma tri_step (i j : ℕ) (h : i < j) : j * (j - 1) / 2 + i < (j + 1) * (j + 1 - 1) / 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e : (t + 1 + 1) * (t + 1) = (t + 1) * t + (t + 1) * 2 := by ring
  rw [e, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
  omega

lemma idx_lt {n i j : ℕ} (hij : i < j) (hj : j < n) : j * (j - 1) / 2 + i < n.choose 2 := by
  rw [Nat.choose_two_right]
  exact lt_of_lt_of_le (tri_step i j hij) (tri_mono (by omega))

lemma getD_rs (m p idx : ℕ) (b c : Bool) :
    ((List.replicate m b).set p c).getD idx false =
      if idx < m then (if idx = p then c else b) else false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : p = idx
  · subst h1
    by_cases h2 : p < m <;> simp [h2]
  · by_cases h2 : idx < m
    · simp [h1, h2, Ne.symm h1]
    · simp [h1, h2]

lemma getD_dbl (x : List Bool) (i : ℕ) :
    (x ++ x.map (fun b => !b)).getD i false =
      if i < x.length then x.getD i false
      else if i < 2 * x.length then !(x.getD (i - x.length) false) else false := by
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have : i - x.length < x.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem this]
    simp
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    rfl

lemma getD_Y (m p i : ℕ) (b c : Bool) :
    (((List.replicate m b).set p c) ++ ((List.replicate m b).set p c).map (fun b => !b)).getD
      i false =
      if i < m then (if i = p then c else b)
      else if i < 2 * m then !(if i - m = p then c else b) else false := by
  rw [getD_dbl, getD_rs, getD_rs]
  simp only [List.length_set, List.length_replicate]
  split_ifs <;> first | rfl | omega | simp_all | (exfalso; omega)

lemma getD_snoc (y : List Bool) (v : Bool) (o : ℕ) :
    (y ++ [v]).getD o false = if o < y.length then y.getD o false
      else if o = y.length then v else false := by
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · subst h2; rw [List.getD_append_right _ _ _ _ le_rfl]; simp
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    rfl

def emb (n k c : ℕ) (h : c + k ≤ n) : Fin k ↪ Fin n :=
  ⟨fun a => ⟨c + a.val, by omega⟩, by
    intro a b hab
    simp only [Fin.mk.injEq] at hab
    exact Fin.ext (by omega)⟩

lemma emb_card (n k c : ℕ) (h : c + k ≤ n) :
    (Finset.univ.map (emb n k c h)).card = k := by simp

lemma emb_mem (n k c : ℕ) (h : c + k ≤ n) (v : Fin n)
    (hv : v ∈ Finset.univ.map (emb n k c h)) : c ≤ v.val ∧ v.val < c + k := by
  rw [Finset.mem_map] at hv
  obtain ⟨a, _, rfl⟩ := hv
  change c ≤ c + a.val ∧ c + a.val < c + k
  exact ⟨by omega, by omega⟩

lemma F1 (n p : ℕ) (hn : 6 ≤ n) :
    ∃ S : Finset (Fin n), S.card = ((n + 1) / 2) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      ((List.replicate (n.choose 2) true).set p false).getD
        ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  set k := (n + 1) / 2 with hk
  by_cases hp : k * (k - 1) / 2 ≤ p
  · refine ⟨Finset.univ.map (emb n k 0 (by omega)), emb_card _ _ _ _, ?_⟩
    intro i hi j hj hij
    have hj' := emb_mem _ _ _ _ _ hj
    have h1 := idx_lt hij j.isLt
    have h2 : (j : ℕ) * ((j : ℕ) - 1) / 2 + i < k * (k - 1) / 2 :=
      lt_of_lt_of_le (tri_step _ _ hij) (tri_mono (by omega))
    rw [getD_rs]
    simp only [h1, if_true]
    rw [if_neg (by omega)]
  · refine ⟨Finset.univ.map (emb n k (n - k) (by omega)), emb_card _ _ _ _, ?_⟩
    intro i hi j hj hij
    have hi' := emb_mem _ _ _ _ _ hi
    have hj' := emb_mem _ _ _ _ _ hj
    have h1 := idx_lt hij j.isLt
    have h2 : k * (k - 1) / 2 ≤ (j : ℕ) * ((j : ℕ) - 1) / 2 := tri_mono (by omega)
    rw [getD_rs]
    simp only [h1, if_true]
    rw [if_neg (by omega)]

lemma three {n : ℕ} (S : Finset (Fin n)) (h : 3 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, u.val < w.val ∧ v.val < w.val ∧ u.val ≠ v.val := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 (by omega : 2 < S.card)
  have hab' : a.val ≠ b.val := fun e => hab (Fin.ext e)
  have hac' : a.val ≠ c.val := fun e => hac (Fin.ext e)
  have hbc' : b.val ≠ c.val := fun e => hbc (Fin.ext e)
  by_cases h1 : a.val < c.val ∧ b.val < c.val
  · exact ⟨a, ha, b, hb, c, hc, h1.1, h1.2, hab'⟩
  by_cases h2 : a.val < b.val ∧ c.val < b.val
  · exact ⟨a, ha, c, hc, b, hb, h2.1, h2.2, hac'⟩
  · exact ⟨b, hb, c, hc, a, ha, by omega, by omega, hbc'⟩

lemma F2 (n p : ℕ) (hn : 6 ≤ n) :
    ¬ ∃ S : Finset (Fin n), S.card = ((n + 1) / 2) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      ((List.replicate (n.choose 2) false).set p true).getD
        ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  rintro ⟨S, hS, hcl⟩
  obtain ⟨u, hu, v, hv, w, hw, huw, hvw, huv⟩ := three S (by omega)
  have e1 := hcl u hu w hw huw
  have e2 := hcl v hv w hw hvw
  rw [getD_rs] at e1 e2
  split_ifs at e1 e2 <;> simp_all <;> omega

lemma small (n : ℕ) (C : Circuit) (hn : 6 ≤ n)
    (hg : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hC : ∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = ((n + 1) / 2) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) :
    2 ≤ C.size := by
  have hm1 : 0 < n.choose 2 := Nat.choose_pos (by omega)
  have hT : ∀ p, C.eval (((List.replicate (n.choose 2) true).set p false) ++
      ((List.replicate (n.choose 2) true).set p false).map (fun b => !b)) = true :=
    fun p => (hC _ (by simp)).2 (F1 n p hn)
  have hF : ∀ p, C.eval (((List.replicate (n.choose 2) false).set p true) ++
      ((List.replicate (n.choose 2) false).set p true).map (fun b => !b)) = false := by
    intro p
    cases h : C.eval _
    · rfl
    · exact absurd ((hC _ (by simp)).1 h) (F2 n p hn)
  by_contra hlt'
  have hlt : C.gates.length < 2 := by unfold Circuit.size at hlt'; omega
  unfold Circuit.eval at hT hF
  rcases hgs : C.gates with _ | ⟨g, _ | ⟨g2, rest⟩⟩
  · have e := hT C.output
    rw [Circuit.wires, hgs, List.foldl_nil, getD_Y] at e
    split_ifs at e <;> simp_all <;> omega
  · have hg1 := hg g (by simp [hgs])
    have hw : ∀ y : List Bool, C.wires y =
        y ++ [g.op.eval (g.inputs.map fun i => y.getD i false)] := by
      intro y; simp [Circuit.wires, hgs]
    simp only [hw, getD_snoc, List.length_append, List.length_map, List.length_set,
      List.length_replicate] at hT hF
    by_cases ho : C.output = n.choose 2 + n.choose 2
    · simp only [ho, lt_irrefl, if_false, if_true] at hT hF
      rcases hg1 with hop | hop
      · rw [hop] at hT hF
        simp only [GateOp.eval] at hT hF
        have h0 := hF 0
        have hall := hT (n.choose 2)
        rw [List.all_eq_true] at hall
        rw [List.all_eq_false] at h0
        obtain ⟨b0, hb0, -⟩ := h0
        rw [List.mem_map] at hb0
        obtain ⟨i0, hi0, rfl⟩ := hb0
        have hi0m : i0 < n.choose 2 := by
          have := hall _ (List.mem_map_of_mem hi0)
          simp only [id, getD_Y] at this
          split_ifs at this <;> simp_all <;> omega
        have h2 := hT i0
        rw [List.all_eq_true] at h2
        have h3 := h2 _ (List.mem_map_of_mem hi0)
        simp only [id, getD_Y] at h3
        simp [hi0m] at h3
      · rw [hop] at hT hF
        simp only [GateOp.eval] at hT hF
        have hall := hT (n.choose 2)
        rw [List.any_eq_true] at hall
        obtain ⟨b0, hb0, hb0t⟩ := hall
        rw [List.mem_map] at hb0
        obtain ⟨i0, hi0, rfl⟩ := hb0
        have hi0m : i0 < n.choose 2 := by
          simp only [id, getD_Y] at hb0t
          split_ifs at hb0t <;> simp_all <;> omega
        have h2 := hF i0
        rw [List.any_eq_false] at h2
        have h3 := h2 _ (List.mem_map_of_mem hi0)
        simp only [id, getD_Y] at h3
        simp [hi0m] at h3
    · have e := hT C.output
      split_ifs at e with h1
      rw [getD_Y] at e; split_ifs at e <;> simp_all <;> omega
  · rw [hgs] at hlt; simp at hlt

end PEqualNP.Outside.L_clb_822_aux

open PEqualNP.Outside.L_clb_822_aux in
theorem PEqualNP.Outside.L_clb_822 : (
  (∀ (d n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ d → 1 ≤ k → k ≤ n →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    C.depth (2 * n.choose 2) ≤ d →
    (∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    min (k - 1) (n - k) < 33 * (max 1 (Nat.log 2 C.size) + 1) * (32 * max 1 (Nat.log 2 C.size) + 1) ^ (d - 2)) →
  (∃ a : ℝ, 0 < a ∧ ∀ (d n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ d → 6 ≤ n →
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
    C.depth (2 * n.choose 2) ≤ d →
    (∀ x : List Bool, x.length = n.choose 2 →
      (C.eval (x ++ x.map (fun b => !b)) = true ↔
        ∃ S : Finset (Fin n), S.card = ((n + 1) / 2) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
    (2 : ℝ) ^ (a * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))) ≤ (C.size : ℝ))
  ) := by
  intro H
  refine ⟨1 / 3267, by norm_num, ?_⟩
  intro d n C hd hn hg hdep hC
  have hs : 2 ≤ C.size := small n C hn hg hC
  have hH := H d n ((n + 1) / 2) C hd (by omega) (by omega) hg hdep hC
  have hlog : 1 ≤ Nat.log 2 C.size := Nat.le_log_of_pow_le (by norm_num) (by simpa using hs)
  have hWeq : max 1 (Nat.log 2 C.size) = Nat.log 2 C.size := max_eq_right hlog
  rw [hWeq] at hH
  set W := Nat.log 2 C.size with hW
  have hnat : n < (3267 * W) ^ (d - 1) := by
    have h1 : n ≤ 3 * min ((n + 1) / 2 - 1) (n - (n + 1) / 2) := by omega
    have h2 : 33 * (W + 1) * (32 * W + 1) ^ (d - 2) ≤ 33 * (33 * W) ^ (d - 1) := by
      have h5 : (32 * W + 1) ^ (d - 2) ≤ (33 * W) ^ (d - 2) := Nat.pow_le_pow_left (by omega) _
      have e : (33 * W) ^ (d - 1) = (33 * W) * (33 * W) ^ (d - 2) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]
      calc 33 * (W + 1) * (32 * W + 1) ^ (d - 2) ≤ 33 * (33 * W) * (33 * W) ^ (d - 2) := by
            gcongr; omega
        _ = _ := by ring
    have h3 : 99 ≤ 99 ^ (d - 1) := Nat.le_self_pow (by omega) 99
    have h4 : (3267 * W) ^ (d - 1) = 99 ^ (d - 1) * (33 * W) ^ (d - 1) := by
      rw [← mul_pow]; ring_nf
    calc n ≤ 3 * min ((n + 1) / 2 - 1) (n - (n + 1) / 2) := h1
      _ < 3 * (33 * (W + 1) * (32 * W + 1) ^ (d - 2)) := by omega
      _ ≤ 3 * (33 * (33 * W) ^ (d - 1)) := by omega
      _ = 99 * (33 * W) ^ (d - 1) := by ring
      _ ≤ 99 ^ (d - 1) * (33 * W) ^ (d - 1) := Nat.mul_le_mul_right _ h3
      _ = (3267 * W) ^ (d - 1) := h4.symm
  have hD : ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; simp
  have hDne : (d - 1) ≠ 0 := by omega
  have hE : (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) < 3267 * (W : ℝ) := by
    rw [hD, one_div]
    have hr : (n : ℝ) < ((3267 * W : ℕ) : ℝ) ^ (d - 1) := by exact_mod_cast hnat
    have hpos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ)⁻¹ := by
      apply inv_pos.2; exact_mod_cast Nat.pos_of_ne_zero hDne
    calc (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)
        < ((((3267 * W : ℕ) : ℝ)) ^ (d - 1)) ^ (((d - 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_lt_rpow (by positivity) hr hpos
      _ = ((3267 * W : ℕ) : ℝ) := Real.pow_rpow_inv_natCast (by positivity) hDne
      _ = 3267 * (W : ℝ) := by push_cast; ring
  calc (2 : ℝ) ^ (1 / 3267 * (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
      ≤ (2 : ℝ) ^ ((W : ℕ) : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith
    _ = ((2 ^ W : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ (C.size : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
