import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3125_aux

open PEqualNP.CircuitLowerBounds PEqualNP.EdgeOwnership PEqualNP.MetaComplexity.NestedCover
open PEqualNP.TopForm

lemma getD_append_left {α : Type*} (l1 l2 : List α) (k : ℕ) (d : α) (hk : k < l1.length) :
    (l1 ++ l2).getD k d = l1.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

lemma getD_append_right {α : Type*} (l1 l2 : List α) (k : ℕ) (d : α) (hk : l1.length ≤ k) :
    (l1 ++ l2).getD k d = l2.getD (k - l1.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

lemma getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (k : ℕ) (d : α) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hk]

lemma count_cons_eq (a b : ℕ) (l : List ℕ) :
    (a :: l).count b = l.count b + if a = b then 1 else 0 := by
  rw [List.count_cons]
  by_cases h : a = b
  · subst h; simp
  · simp [beq_iff_eq, h, Ne.symm h]

lemma foldl_wires_append (gs : List Gate) (w : List Bool) :
    ∃ ext : List Bool,
      gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w =
        w ++ ext ∧ ext.length = gs.length := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    simp only [List.foldl_cons]
    let b := g.op.eval (g.inputs.map fun i => w.getD i false)
    obtain ⟨ext, h1, h2⟩ := ih (w ++ [b])
    refine ⟨b :: ext, ?_, by simp [h2]⟩
    simpa [b, List.append_assoc] using h1

lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length := by
  unfold Circuit.wires
  obtain ⟨ext, h1, h2⟩ := foldl_wires_append C.gates x
  rw [h1, List.length_append, h2]

lemma foldl_wires_getD_lt (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < w.length) :
    (gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w).getD k false =
      w.getD k false := by
  obtain ⟨ext, h1, _⟩ := foldl_wires_append gs w
  rw [h1]
  exact getD_append_left w ext k false hk

lemma wires_getD_input (C : Circuit) (x : List Bool) (k : ℕ) (hk : k < x.length) :
    (C.wires x).getD k false = x.getD k false :=
  foldl_wires_getD_lt C.gates x k hk

lemma foldl_wires_take (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    let step := fun (acc : List Bool) (g : Gate) =>
      acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]
    let wj := (gs.take j).foldl step w
    (gs.foldl step w).getD (w.length + j) false =
      (gs.getD j ⟨GateOp.or, []⟩).op.eval
        ((gs.getD j ⟨GateOp.or, []⟩).inputs.map fun i => wj.getD i false) := by
  intro step wj
  have hsplit : gs = gs.take j ++ [gs[j]] ++ gs.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j gs]
    rw [List.drop_eq_getElem_cons hj, List.append_assoc, List.singleton_append]
  have hfold : gs.foldl step w =
      (gs.drop (j + 1)).foldl step (wj ++ [gs[j].op.eval (gs[j].inputs.map fun i => wj.getD i false)]) := by
    conv_lhs => rw [hsplit]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, wj, step]
  have hwj_len : wj.length = w.length + j := by
    obtain ⟨ext, h1, h2⟩ := foldl_wires_append (gs.take j) w
    change wj = w ++ ext at h1
    rw [h1, List.length_append, h2, List.length_take_of_le (Nat.le_of_lt hj)]
  rw [hfold]
  have hlt : w.length + j < (wj ++ [gs[j].op.eval (gs[j].inputs.map fun i => wj.getD i false)]).length := by
    simp [hwj_len]
  rw [foldl_wires_getD_lt _ _ _ hlt]
  have hgd : gs.getD j ⟨GateOp.or, []⟩ = gs[j] := by
    simp [List.getD_eq_getElem?_getD, hj]
  rw [hgd, getD_append_right _ _ _ _ (by omega : wj.length ≤ w.length + j)]
  simp [hwj_len]

lemma wires_getD_gate (C : Circuit) (x : List Bool) (hRB : ReadsBack x.length C)
    (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires x).getD i false) := by
  unfold Circuit.wires gateAt
  rw [foldl_wires_take C.gates x j hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < x.length + j := hRB j hj i hi
  set step := fun (acc : List Bool) (g : Gate) =>
    acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]
  set wj := (C.gates.take j).foldl step x
  have hwj_len : wj.length = x.length + j := by
    obtain ⟨ext, h1, h2⟩ := foldl_wires_append (C.gates.take j) x
    change wj = x ++ ext at h1
    rw [h1, List.length_append, h2, List.length_take_of_le (Nat.le_of_lt hj)]
  have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
  have hfold : C.gates.foldl step x = (C.gates.drop j).foldl step wj := by
    conv_lhs => rw [hsplit]
    simp only [List.foldl_append, wj]
  change wj.getD i false = (C.gates.foldl step x).getD i false
  rw [hfold, foldl_wires_getD_lt (C.gates.drop j) wj i (by rw [hwj_len]; exact hilt)]

lemma gateOp_eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l1 l2 : List Bool) (hlen : l1.length = l2.length)
    (hle : ∀ k, l1.getD k false ≤ l2.getD k false) :
    op.eval l1 ≤ op.eval l2 := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval]
    cases h : l1.all id with
    | false => exact Bool.false_le _
    | true =>
      have h2 : l2.all id = true := by
        rw [List.all_eq_true]
        intro b hb
        rw [List.mem_iff_getElem] at hb
        obtain ⟨k, hk, rfl⟩ := hb
        have hk1 : k < l1.length := by omega
        have h1k : l1.getD k false = true := by
          have := List.all_eq_true.mp h l1[k] (List.getElem_mem hk1)
          simpa [List.getD_eq_getElem?_getD, hk1] using this
        have hle_k := hle k
        rw [h1k] at hle_k
        have h2k : l2.getD k false = true := Bool.eq_true_of_true_le hle_k
        simpa [List.getD_eq_getElem?_getD, hk] using h2k
      simp [h2]
  · simp only [GateOp.eval]
    cases h : l1.any id with
    | false => exact Bool.false_le _
    | true =>
      have h2 : l2.any id = true := by
        rw [List.any_eq_true] at h ⊢
        obtain ⟨b, hb, rfl⟩ := h
        rw [List.mem_iff_getElem] at hb
        obtain ⟨k, hk, hbk⟩ := hb
        have hk2 : k < l2.length := by omega
        have h1k : l1.getD k false = true := by
          simpa [List.getD_eq_getElem?_getD, hk] using hbk
        have h2k : l2.getD k false = true := Bool.eq_true_of_true_le (h1k ▸ hle k)
        refine ⟨l2[k], List.getElem_mem hk2, ?_⟩
        simpa [List.getD_eq_getElem?_getD, hk2] using h2k
      simp [h2]

lemma foldl_wires_mono (gs : List Gate) (hAO : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (hle : ∀ k, w1.getD k false ≤ w2.getD k false) :
    let step := fun (acc : List Bool) (g : Gate) =>
      acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]
    ∀ k, (gs.foldl step w1).getD k false ≤ (gs.foldl step w2).getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact hle
  | cons g gs ih =>
    intro step
    simp only [List.foldl_cons]
    apply ih (fun g' hg' => hAO g' (List.mem_cons_of_mem g hg'))
    · simp [step, hlen]
    · intro k
      by_cases hk : k < w1.length
      · rw [getD_append_left _ _ _ _ hk, getD_append_left _ _ _ _ (by omega : k < w2.length)]
        exact hle k
      · by_cases heq : k = w1.length
        · subst heq
          rw [getD_append_right _ _ _ _ le_rfl, getD_append_right _ _ _ _ (by omega : w2.length ≤ w1.length)]
          simp only [Nat.sub_self, hlen, List.getD_cons_zero]
          apply gateOp_eval_mono g.op (hAO g List.mem_cons_self)
          · simp
          · intro idx
            by_cases hidx : idx < g.inputs.length
            · simpa [List.getD_eq_getElem?_getD, hidx] using hle g.inputs[idx]
            · have : g.inputs.length ≤ idx := Nat.le_of_not_lt hidx
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using this)]
        · have hgt1 : (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)]).length ≤ k := by
            simp; omega
          have hgt2 : (w2 ++ [g.op.eval (g.inputs.map fun i => w2.getD i false)]).length ≤ k := by
            simp; omega
          change (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)]).getD k false ≤
                 (w2 ++ [g.op.eval (g.inputs.map fun i => w2.getD i false)]).getD k false
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none hgt1, List.getElem?_eq_none hgt2]

lemma eval_mono (C : Circuit) (hAO : AndOrOnly C) (x1 x2 : List Bool)
    (hlen : x1.length = x2.length) (hle : ∀ k, x1.getD k false ≤ x2.getD k false) :
    C.eval x1 ≤ C.eval x2 :=
  foldl_wires_mono C.gates hAO x1 x2 hlen hle C.output

lemma eval_eq_of_irrel (C : Circuit) (x1 x2 : List Bool) (k : ℕ)
    (hlen : x1.length = x2.length)
    (hdiff : ∀ m, m ≠ k → x1.getD m false = x2.getD m false)
    (hno_gate : ∀ g ∈ C.gates, k ∉ g.inputs)
    (hno_out : k ≠ C.output) :
    C.eval x1 = C.eval x2 := by
  have hgen : ∀ (gs : List Gate) (w1 w2 : List Bool),
      w1.length = w2.length →
      (∀ m, m ≠ k → w1.getD m false = w2.getD m false) →
      (∀ g ∈ gs, k ∉ g.inputs) →
      ∀ m, m ≠ k →
        (gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w1).getD m false =
        (gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w2).getD m false := by
    intro gs
    induction gs with
    | nil => intro w1 w2 _ hd _ m hm; exact hd m hm
    | cons g gs ih =>
      intro w1 w2 hl hd hng
      simp only [List.foldl_cons]
      have hval : g.op.eval (g.inputs.map fun i => w1.getD i false) =
                  g.op.eval (g.inputs.map fun i => w2.getD i false) := by
        congr 1
        apply List.map_congr_left
        intro i hi
        exact hd i (fun hik => hng g List.mem_cons_self (hik ▸ hi))
      apply ih
      · simp [hl]
      · intro m hm
        by_cases hlt : m < w1.length
        · rw [getD_append_left _ _ _ _ hlt, getD_append_left _ _ _ _ (by omega : m < w2.length)]
          exact hd m hm
        · by_cases heq : m = w1.length
          · subst heq
            rw [getD_append_right _ _ _ _ le_rfl, getD_append_right _ _ _ _ (by omega : w2.length ≤ w1.length)]
            simp only [← hl, Nat.sub_self, List.getD_cons_zero]
            exact hval
          · have hg1 : (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)]).length ≤ m := by
              simp; omega
            have hg2 : (w2 ++ [g.op.eval (g.inputs.map fun i => w2.getD i false)]).length ≤ m := by
              simp; omega
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none hg1, List.getElem?_eq_none hg2]
      · intro g' hg'; exact hng g' (List.mem_cons_of_mem g hg')
  exact hgen C.gates x1 x2 hlen hdiff hno_gate C.output hno_out.symm

def wt {n : ℕ} (y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun u => y u = true).card

lemma wt_le_of_mono_inj {n : ℕ} (G : (Fin n → Bool) → (Fin n → Bool))
    (hmono : ∀ y1 y2, (∀ u, y1 u ≤ y2 u) → ∀ i, G y1 i ≤ G y2 i)
    (hinj : Function.Injective G) :
    ∀ k : ℕ, ∀ y : Fin n → Bool, wt y = k → k ≤ wt (G y) := by
  intro k
  induction k with
  | zero => intro _ _; exact Nat.zero_le _
  | succ k ih =>
    intro y hy
    have hpos : 0 < (Finset.univ.filter fun u => y u = true).card := by
      unfold wt at hy; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hyu : y u = true := (Finset.mem_filter.mp hu).2
    let y' : Fin n → Bool := Function.update y u false
    have hle_y : ∀ v, y' v ≤ y v := by
      intro v
      by_cases hv : v = u
      · subst hv; simp [y', hyu]
      · simp [y', hv]
    have hne_y : y' ≠ y := by
      intro heq
      have := congrFun heq u
      simp [y', hyu] at this
    have hfilt : Finset.univ.filter (fun v => y' v = true) =
        (Finset.univ.filter fun v => y v = true).erase u := by
      ext v
      by_cases hv : v = u
      · subst hv; simp [y']
      · simp [y', hv]
    have hwt' : wt y' = k := by
      unfold wt at hy ⊢
      rw [hfilt, Finset.card_erase_of_mem hu, hy]
      simp
    have hk_le : k ≤ wt (G y') := ih y' hwt'
    have hsub : Finset.univ.filter (fun i => G y' i = true) ⊆
                Finset.univ.filter (fun i => G y i = true) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Bool.eq_true_of_true_le (hi ▸ hmono y' y hle_y i)
    have hssub : Finset.univ.filter (fun i => G y' i = true) ⊂
                 Finset.univ.filter (fun i => G y i = true) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hsub, ?_⟩
      intro heq
      apply hne_y
      apply hinj
      funext i
      have hiff : G y' i = true ↔ G y i = true := by
        have := Finset.ext_iff.mp heq i
        simpa using this
      cases h1 : G y' i <;> cases h2 : G y i <;> simp_all
    have hlt := Finset.card_lt_card hssub
    unfold wt at hk_le ⊢
    omega

lemma mono_bij_perm {n : ℕ} (G : (Fin n → Bool) → (Fin n → Bool))
    (hmono : ∀ y1 y2, (∀ u, y1 u ≤ y2 u) → ∀ i, G y1 i ≤ G y2 i)
    (hbij : Function.Bijective G) :
    ∃ π : Fin n ≃ Fin n, ∀ y u, G y (π u) = y u := by
  have hle_wt : ∀ y, wt y ≤ wt (G y) := fun y =>
    wt_le_of_mono_inj G hmono hbij.1 (wt y) y rfl
  have hsum_eq : ∑ y : Fin n → Bool, wt (G y) = ∑ y : Fin n → Bool, wt y :=
    Fintype.sum_bijective G hbij _ _ (fun _ => rfl)
  have hwt_eq : ∀ y, wt (G y) = wt y := by
    have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun y => wt y) (g := fun y => wt (G y)) (fun y _ => hle_wt y)).mp hsum_eq.symm
    intro y
    exact (h y (Finset.mem_univ y)).symm
  let unit : Fin n → (Fin n → Bool) := fun u v => decide (v = u)
  have hwt_unit : ∀ u : Fin n, wt (unit u) = 1 := by
    intro u
    unfold wt unit
    have : Finset.univ.filter (fun v : Fin n => decide (v = u) = true) = {u} := by
      ext v; simp
    rw [this, Finset.card_singleton]
  have hex : ∀ u : Fin n, ∃ i : Fin n, Finset.univ.filter (fun j => G (unit u) j = true) = {i} := by
    intro u
    have hcard : (Finset.univ.filter (fun j => G (unit u) j = true)).card = 1 := by
      change wt (G (unit u)) = 1
      rw [hwt_eq, hwt_unit]
    exact Finset.card_eq_one.mp hcard
  choose f hf using hex
  have hGunit : ∀ u j, G (unit u) j = decide (j = f u) := by
    intro u j
    have hmem : j ∈ Finset.univ.filter (fun j => G (unit u) j = true) ↔ j ∈ ({f u} : Finset (Fin n)) := by
      rw [hf u]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hmem
    cases h : G (unit u) j <;> simp_all
  have hfinj : Function.Injective f := by
    intro u1 u2 hfu
    have hgu : G (unit u1) = G (unit u2) := by
      funext j; rw [hGunit, hGunit, hfu]
    have hu : unit u1 = unit u2 := hbij.1 hgu
    have := congrFun hu u1
    simpa [unit] using this
  let π : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨π, ?_⟩
  intro y u
  have hsub : (Finset.univ.filter fun v => y v = true).image π ⊆
              Finset.univ.filter fun i => G y i = true := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
    have hyv : y v = true := (Finset.mem_filter.mp hv).2
    have hle_uv : ∀ w, unit v w ≤ y w := by
      intro w
      by_cases hw : w = v
      · subst hw; simp [unit, hyv]
      · simp [unit, hw]
    have hgv : G (unit v) (π v) = true := by
      change G (unit v) (f v) = true
      rw [hGunit]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Bool.eq_true_of_true_le (hgv ▸ hmono (unit v) y hle_uv (π v))
  have hcard_eq : ((Finset.univ.filter fun v => y v = true).image π).card =
                  (Finset.univ.filter fun i => G y i = true).card := by
    rw [Finset.card_image_of_injective _ π.injective]
    exact (hwt_eq y).symm
  have heq_set := Finset.eq_of_subset_of_card_le hsub (Nat.le_of_eq hcard_eq.symm)
  have hiff : π u ∈ Finset.univ.filter (fun i => G y i = true) ↔
              π u ∈ (Finset.univ.filter fun v => y v = true).image π := by
    rw [heq_set]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hiff
  have hiff2 : G y (π u) = true ↔ y u = true := by
    constructor
    · intro h
      rcases hiff.mp h with ⟨v, hv, hvu⟩
      have : v = u := π.injective hvu
      subst this; exact hv
    · intro h
      exact hiff.mpr ⟨u, h, rfl⟩
  cases h1 : G y (π u) <;> cases h2 : y u <;> simp_all

lemma pins_count_eq_sum (C : Circuit) (k : ℕ) :
    (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count k =
      (∑ j ∈ Finset.range C.size, (gateAt C j).inputs.count k) + (if C.output = k then 1 else 0) := by
  rw [List.count_append]
  have h1 : ([C.output].count k) = if C.output = k then 1 else 0 := by
    by_cases h : C.output = k
    · subst h; simp
    · simp [List.count_cons, beq_iff_eq, h, Ne.symm h]
  rw [h1]
  congr 1
  unfold Circuit.size gateAt
  have hgen : ∀ (gs : List Gate),
      (gs.flatMap fun g => g.inputs).count k =
        ∑ j ∈ Finset.range gs.length, (gs.getD j ⟨GateOp.or, []⟩).inputs.count k := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
      rw [List.flatMap_cons, List.count_append, ih, List.length_cons, Finset.sum_range_succ']
      simp [Nat.add_comm]
  exact hgen C.gates

lemma length_filter_lt_eq_sum_count (l : List ℕ) (n : ℕ) :
    (l.filter (fun w => w < n)).length = ∑ k ∈ Finset.range n, l.count k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    by_cases ha : a < n
    · simp only [decide_eq_true ha, ↓reduceIte, List.length_cons, ih]
      have hcount : ∀ k, (a :: l).count k = l.count k + (if k = a then 1 else 0) := by
        intro k
        rw [List.count_cons]
        by_cases hka : k = a
        · subst hka; simp
        · simp [beq_iff_eq, hka, Ne.symm hka]
      simp_rw [hcount]
      rw [Finset.sum_add_distrib]
      have hsum1 : ∑ k ∈ Finset.range n, (if k = a then 1 else 0) = 1 := by
        rw [Finset.sum_ite_eq' (Finset.range n) a (fun _ => 1)]
        simp [Finset.mem_range, ha]
      rw [hsum1]
    · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte, ih]
      apply Finset.sum_congr rfl
      intro k hk
      have hka : a ≠ k := by
        have := Finset.mem_range.mp hk
        omega
      rw [count_cons_eq, if_neg hka, Nat.add_zero]

section Forward

variable {n h : ℕ} {C : Circuit}

def nextWire (n h : ℕ) (C : Circuit) (R : Finset ℕ) (k : ℕ) : Option ℕ :=
  let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
  if k ∈ R ∨ pins.count k ≠ 1 then none
  else
    match (List.range C.size).find? (fun j => decide (k ∈ (gateAt C j).inputs)) with
    | some j => some (n + h + j)
    | none => none

lemma nextWire_spec {R : Finset ℕ} {k m : ℕ}
    (hRB : ReadsBack (n + h) C)
    (hstep : nextWire n h C R k = some m) :
    k ∉ R ∧
    (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count k = 1 ∧
    ∃ j < C.size, m = n + h + j ∧ k < m ∧
      (gateAt C j).inputs.count k = 1 ∧
      (∀ j' < C.size, j' ≠ j → k ∉ (gateAt C j').inputs) ∧
      k ≠ C.output := by
  unfold nextWire at hstep
  dsimp only at hstep
  set pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
  by_cases hcond : k ∈ R ∨ pins.count k ≠ 1
  · simp [hcond] at hstep
  · simp only [hcond, ↓reduceIte] at hstep
    push_neg at hcond
    rcases hcond with ⟨hkR, hcnt⟩
    cases hf : (List.range C.size).find? (fun j => decide (k ∈ (gateAt C j).inputs)) with
    | none => rw [hf] at hstep; cases hstep
    | some j =>
      rw [hf] at hstep
      injection hstep with hm
      have hmem : j ∈ List.range C.size := List.mem_of_find?_eq_some hf
      have hj : j < C.size := List.mem_range.mp hmem
      have hkin : k ∈ (gateAt C j).inputs := by
        have := List.find?_some hf
        simpa using this
      have hklt : k < n + h + j := hRB j hj k hkin
      have hsum := pins_count_eq_sum C k
      rw [hcnt] at hsum
      have hj_pos : 1 ≤ (gateAt C j).inputs.count k :=
        List.count_pos_iff.mpr hkin
      have hj_le : (gateAt C j).inputs.count k ≤ ∑ t ∈ Finset.range C.size, (gateAt C t).inputs.count k :=
        Finset.single_le_sum (f := fun t => (gateAt C t).inputs.count k) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
      have hj_eq : (gateAt C j).inputs.count k = 1 := by omega
      have hne_out : k ≠ C.output := by
        intro heq
        rw [if_pos heq.symm] at hsum
        omega
      have hother : ∀ j' < C.size, j' ≠ j → k ∉ (gateAt C j').inputs := by
        intro j' hj' hne hmem'
        have hj'_pos : 1 ≤ (gateAt C j').inputs.count k := List.count_pos_iff.mpr hmem'
        have hpair : (gateAt C j).inputs.count k + (gateAt C j').inputs.count k ≤
            ∑ t ∈ Finset.range C.size, (gateAt C t).inputs.count k := by
          have hsub : ({j, j'} : Finset ℕ) ⊆ Finset.range C.size := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by assumption)
          have hle := Finset.sum_le_sum_of_subset (f := fun t => (gateAt C t).inputs.count k) hsub
          rw [Finset.sum_pair hne.symm] at hle
          exact hle
        omega
      exact ⟨hkR, hcnt, j, hj, hm.symm, by omega, hj_eq, hother, hne_out⟩

lemma nextWire_eq_none_iff {R : Finset ℕ} (hRB : ReadsBack (n + h) C) (hOutR : C.output ∈ R) (k : ℕ) :
    nextWire n h C R k = none ↔
      k ∈ R ∨ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count k ≠ 1 := by
  unfold nextWire
  dsimp only
  set pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
  split_ifs with hcond
  · simp [hcond]
  · push_neg at hcond
    rcases hcond with ⟨hkR, hcnt⟩
    have hne_out : C.output ≠ k := fun h => hkR (h ▸ hOutR)
    have hsum := pins_count_eq_sum C k
    rw [hcnt, if_neg hne_out, Nat.add_zero] at hsum
    have hex : ∃ j ∈ List.range C.size, decide (k ∈ (gateAt C j).inputs) = true := by
      by_contra hall
      push_neg at hall
      have hzero : ∑ j ∈ Finset.range C.size, (gateAt C j).inputs.count k = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have := hall j (List.mem_range.mpr (Finset.mem_range.mp hj))
        have hnot : k ∉ (gateAt C j).inputs := by simpa using this
        exact List.count_eq_zero.mpr hnot
      omega
    cases hf : (List.range C.size).find? (fun j => decide (k ∈ (gateAt C j).inputs)) with
    | none =>
      rcases hex with ⟨j, hj, hdec⟩
      exact absurd (List.find?_eq_none.mp hf j hj) (by simp [hdec])
    | some j =>
      simp [hkR, hcnt]

def ancAux (n h : ℕ) (C : Circuit) (R : Finset ℕ) : ℕ → ℕ → List ℕ
  | 0, k => [k]
  | fuel + 1, k =>
    match nextWire n h C R k with
    | none => [k]
    | some m => k :: ancAux n h C R fuel m

lemma ancAux_head (n h : ℕ) (C : Circuit) (R : Finset ℕ) (fuel k : ℕ) :
    (ancAux n h C R fuel k).head? = some k := by
  cases fuel with
  | zero => rfl
  | succ f =>
    unfold ancAux
    cases nextWire n h C R k <;> rfl

lemma ancAux_ne_nil (n h : ℕ) (C : Circuit) (R : Finset ℕ) (fuel k : ℕ) :
    ancAux n h C R fuel k ≠ [] := by
  intro hnil
  have := ancAux_head n h C R fuel k
  rw [hnil] at this
  cases this

lemma ancAux_self_mem (n h : ℕ) (C : Circuit) (R : Finset ℕ) (fuel k : ℕ) :
    k ∈ ancAux n h C R fuel k := by
  cases fuel with
  | zero => simp [ancAux]
  | succ f =>
    unfold ancAux
    cases nextWire n h C R k <;> simp

lemma ancAux_ge_start {R : Finset ℕ} (hRB : ReadsBack (n + h) C) :
    ∀ fuel k x, x ∈ ancAux n h C R fuel k → k ≤ x := by
  intro fuel
  induction fuel with
  | zero =>
    intro k x hx; simp [ancAux] at hx; omega
  | succ f ih =>
    intro k x hx
    unfold ancAux at hx
    cases hs : nextWire n h C R k with
    | none => rw [hs] at hx; simp at hx; omega
    | some m =>
      rw [hs] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl _
      · have hlt := (nextWire_spec hRB hs).2.2.choose_spec.2.2.1
        have hmx := ih m x hx'
        omega

lemma ancAux_lt_bound {R : Finset ℕ} (hRB : ReadsBack (n + h) C) :
    ∀ fuel k x, k < n + h + C.size → x ∈ ancAux n h C R fuel k → x < n + h + C.size := by
  intro fuel
  induction fuel with
  | zero => intro k x hk hx; simp [ancAux] at hx; omega
  | succ f ih =>
    intro k x hk hx
    unfold ancAux at hx
    cases hs : nextWire n h C R k with
    | none => rw [hs] at hx; simp at hx; omega
    | some m =>
      rw [hs] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hk
      · obtain ⟨j, hj, rfl, _⟩ := (nextWire_spec hRB hs).2.2
        exact ih (n + h + j) x (by omega) hx'

lemma ancAux_strict {R : Finset ℕ} (hRB : ReadsBack (n + h) C) :
    ∀ fuel k, (ancAux n h C R fuel k).Pairwise (· < ·) := by
  intro fuel
  induction fuel with
  | zero => intro k; simp [ancAux]
  | succ f ih =>
    intro k
    unfold ancAux
    cases hs : nextWire n h C R k with
    | none => simp
    | some m =>
      refine List.pairwise_cons.mpr ⟨?_, ih m⟩
      intro x hx
      have hlt := (nextWire_spec hRB hs).2.2.choose_spec.2.2.1
      have hmx := ancAux_ge_start hRB f m x hx
      omega

lemma ancAux_indep_fuel {R : Finset ℕ} (hRB : ReadsBack (n + h) C) :
    ∀ fuel1 fuel2 k, k + fuel1 ≥ n + h + C.size → k + fuel2 ≥ n + h + C.size →
      k < n + h + C.size →
      ancAux n h C R fuel1 k = ancAux n h C R fuel2 k := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 k h1 _ hlt; omega
  | succ f1 ih =>
    intro fuel2 k h1 h2 hlt
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      unfold ancAux
      cases hs : nextWire n h C R k with
      | none => simp [hs]
      | some m =>
        obtain ⟨j, hj, rfl, hkm, _⟩ := (nextWire_spec hRB hs).2.2
        simp only [hs]
        congr 1
        exact ih f2 (n + h + j) (by omega) (by omega) (by omega)

lemma ancAux_last_none {R : Finset ℕ} (hRB : ReadsBack (n + h) C) :
    ∀ fuel k, k + fuel ≥ n + h + C.size → k < n + h + C.size →
      nextWire n h C R ((ancAux n h C R fuel k).getLast (ancAux_ne_nil n h C R fuel k)) = none := by
  intro fuel
  induction fuel with
  | zero => intro k h1 h2; omega
  | succ f ih =>
    intro k h1 h2
    have hdef : ancAux n h C R (f + 1) k =
        match nextWire n h C R k with
        | none => [k]
        | some m => k :: ancAux n h C R f m := rfl
    cases hs : nextWire n h C R k with
    | none =>
      have : (ancAux n h C R (f + 1) k).getLast (ancAux_ne_nil n h C R (f + 1) k) = k := by
        simp [ancAux, hs]
      rw [this, hs]
    | some m =>
      obtain ⟨j, hj, rfl, hkm, _⟩ := (nextWire_spec hRB hs).2.2
      have hlast : (ancAux n h C R (f + 1) k).getLast (ancAux_ne_nil n h C R (f + 1) k) =
          (ancAux n h C R f (n + h + j)).getLast (ancAux_ne_nil n h C R f (n + h + j)) := by
        simp [ancAux, hs, List.getLast_cons (ancAux_ne_nil n h C R f (n + h + j))]
      rw [hlast]
      exact ih (n + h + j) (by omega) (by omega)

lemma ancAux_step_mem {R : Finset ℕ} (hRB : ReadsBack (n + h) C) :
    ∀ fuel k x, x ∈ ancAux n h C R fuel k →
      (x = (ancAux n h C R fuel k).getLast (ancAux_ne_nil n h C R fuel k) ∨
       ∃ y ∈ ancAux n h C R fuel k, nextWire n h C R x = some y) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k x hx
    left; simp [ancAux] at hx ⊢; exact hx
  | succ f ih =>
    intro k x hx
    unfold ancAux at hx
    cases hs : nextWire n h C R k with
    | none =>
      rw [hs] at hx; left; simp [ancAux, hs] at hx ⊢; exact hx
    | some m =>
      rw [hs] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · right
        refine ⟨m, ?_, hs⟩
        simp [ancAux, hs, ancAux_self_mem]
      · rcases ih m x hx' with hlast | ⟨y, hy, hxy⟩
        · left
          rw [hlast]
          simp [ancAux, hs, List.getLast_cons (ancAux_ne_nil n h C R f m)]
        · right
          refine ⟨y, ?_, hxy⟩
          simp [ancAux, hs, hy]

lemma ancAux_suffix {R : Finset ℕ} (hRB : ReadsBack (n + h) C) :
    ∀ fuel k x, k + fuel ≥ n + h + C.size → k < n + h + C.size →
      x ∈ ancAux n h C R fuel k →
      ∀ y, (y ∈ ancAux n h C R fuel x ↔ (y ∈ ancAux n h C R fuel k ∧ x ≤ y)) := by
  intro fuel
  induction fuel with
  | zero => intro k x h1 h2; omega
  | succ f ih =>
    intro k x h1 h2 hx y
    unfold ancAux at hx
    cases hs : nextWire n h C R k with
    | none =>
      rw [hs] at hx
      have hxk : x = k := by simpa using hx
      subst hxk
      constructor
      · intro hyx
        exact ⟨hyx, ancAux_ge_start hRB (f + 1) x y hyx⟩
      · intro hyk
        exact hyk.1
    | some m =>
      rw [hs] at hx
      obtain ⟨j, hj, rfl, hkm, _⟩ := (nextWire_spec hRB hs).2.2
      rcases List.mem_cons.mp hx with rfl | hx'
      · constructor
        · intro hy; exact ⟨hy, ancAux_ge_start hRB (f + 1) x y hy⟩
        · intro hy; exact hy.1
      · have hxm : n + h + j ≤ x := ancAux_ge_start hRB f (n + h + j) x hx'
        have hxlt : x < n + h + C.size := ancAux_lt_bound hRB f (n + h + j) x (by omega) hx'
        have heq_x : ancAux n h C R (f + 1) x = ancAux n h C R f x :=
          ancAux_indep_fuel hRB (f + 1) f x (by omega) (by omega) hxlt
        rw [heq_x, ih (n + h + j) x (by omega) (by omega) hx' y]
        constructor
        · rintro ⟨hy, hxy⟩
          exact ⟨by simp [ancAux, hs, hy], hxy⟩
        · rintro ⟨hy, hxy⟩
          simp only [ancAux, hs, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · omega
          · exact ⟨hy', hxy⟩

lemma ancAux_pred {R : Finset ℕ} (hRB : ReadsBack (n + h) C) :
    ∀ fuel k m, m ∈ ancAux n h C R fuel k → k < m →
      ∃ p ∈ ancAux n h C R fuel k, nextWire n h C R p = some m := by
  intro fuel
  induction fuel with
  | zero => intro k m hm hlt; simp [ancAux] at hm; omega
  | succ f ih =>
    intro k m hm hlt
    unfold ancAux at hm
    cases hs : nextWire n h C R k with
    | none => rw [hs] at hm; simp at hm; omega
    | some next =>
      rw [hs] at hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · omega
      · by_cases hmn : next = m
        · subst hmn
          exact ⟨k, ancAux_self_mem n h C R (f + 1) k, hs⟩
        · have hle : next ≤ m := ancAux_ge_start hRB f next m hm'
          obtain ⟨p, hp, hpm⟩ := ih next m hm' (by omega)
          exact ⟨p, by simp [ancAux, hs, hp], hpm⟩

lemma ancAux_gt_ge_next {R : Finset ℕ} (hRB : ReadsBack (n + h) C) :
    ∀ fuel k p y m, nextWire n h C R p = some m →
      p ∈ ancAux n h C R fuel k → y ∈ ancAux n h C R fuel k → p < y → m ≤ y := by
  intro fuel
  induction fuel with
  | zero => intro k p y m _ hp hy hpy; simp [ancAux] at hp hy; omega
  | succ f ih =>
    intro k p y m hpm hp hy hpy
    unfold ancAux at hp hy
    cases hs : nextWire n h C R k with
    | none => rw [hs] at hp hy; simp at hp hy; omega
    | some next =>
      rw [hs] at hp hy
      rcases List.mem_cons.mp hp with rfl | hp'
      · rw [hs] at hpm; injection hpm with hnm; subst hnm
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact ancAux_ge_start hRB f next y hy'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · have := ancAux_ge_start hRB f next p hp'
          have := (nextWire_spec hRB hs).2.2.choose_spec.2.2.1
          omega
        · exact ih next p y m hpm hp' hy' hpy

lemma ancAux_in_tail_gate {R : Finset ℕ} (hRB : ReadsBack (n + h) C) :
    ∀ fuel k m, m ∈ ancAux n h C R fuel k → k < m → n + h ≤ m := by
  intro fuel k m hm hlt
  obtain ⟨p, _, hpm⟩ := ancAux_pred hRB fuel k m hm hlt
  obtain ⟨j, _, rfl, _⟩ := (nextWire_spec hRB hpm).2.2
  omega

lemma wires_eq_outside_anc {R : Finset ℕ} (hRB : ReadsBack (n + h) C)
    (x1 x2 : List Bool) (hx1 : x1.length = n + h) (hx2 : x2.length = n + h)
    (k : ℕ) (hk : k < n + h)
    (hdiff : ∀ m < n + h, m ≠ k → x1.getD m false = x2.getD m false)
    (fuel : ℕ) (hfuel : k + fuel ≥ n + h + C.size)
    (bound : ℕ)
    (hbound : ∀ a ∈ ancAux n h C R fuel k, a < bound →
      nextWire n h C R a ≠ none) :
    ∀ w < bound, w < n + h + C.size → w ∉ ancAux n h C R fuel k →
      (C.wires x1).getD w false = (C.wires x2).getD w false := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw_b hw_sz hw_not
    by_cases hwin : w < n + h
    · rw [wires_getD_input C x1 w (by omega), wires_getD_input C x2 w (by omega)]
      have hwk : w ≠ k := fun hwk => hw_not (hwk ▸ ancAux_self_mem n h C R fuel k)
      exact hdiff w hwin hwk
    · set j := w - (n + h)
      have hj : j < C.gates.length := by unfold Circuit.size at hw_sz; omega
      have hw_eq : w = n + h + j := by omega
      have h1 := wires_getD_gate C x1 (hx1.symm ▸ hRB) j hj
      have h2 := wires_getD_gate C x2 (hx2.symm ▸ hRB) j hj
      rw [hx1] at h1; rw [hx2] at h2
      rw [hw_eq, h1, h2]
      congr 1
      apply List.map_congr_left
      intro u hu
      have hult : u < w := by
        have := hRB j hj u hu
        omega
      have hunot : u ∉ ancAux n h C R fuel k := by
        intro huanc
        have hstep_ne := hbound u huanc (by omega)
        cases hs : nextWire n h C R u with
        | none => exact hstep_ne hs
        | some next =>
          obtain ⟨_, _, j0, hj0, hnext, _, _, hother, _⟩ := nextWire_spec hRB hs
          have hjeq : j = j0 := by
            by_contra hne
            exact hother j hj hne hu
          subst hjeq
          rcases ancAux_step_mem hRB fuel k u huanc with hlast | ⟨y, hy, hsy⟩
          · have hnone := ancAux_last_none (R := R) hRB fuel k hfuel (by omega)
            rw [← hlast] at hnone
            exact hstep_ne hnone
          · rw [hs] at hsy
            injection hsy with hy_eq
            rw [← hy_eq, hnext] at hy
            exact hw_not (hw_eq ▸ hy)
      exact ih u hult (by omega) (by omega) hunot

lemma wires_eq_above_lca {R : Finset ℕ} (hRB : ReadsBack (n + h) C)
    (x1 x2 : List Bool) (hx1 : x1.length = n + h) (hx2 : x2.length = n + h)
    (k1 k2 : ℕ) (hk1 : k1 < n + h) (hk2 : k2 < n + h)
    (hdiff : ∀ m < n + h, m ≠ k1 → m ≠ k2 → x1.getD m false = x2.getD m false)
    (fuel : ℕ) (hfuel1 : k1 + fuel ≥ n + h + C.size) (hfuel2 : k2 + fuel ≥ n + h + C.size)
    (M : ℕ) (hM1 : M ∈ ancAux n h C R fuel k1) (hM2 : M ∈ ancAux n h C R fuel k2)
    (hMeq : (C.wires x1).getD M false = (C.wires x2).getD M false) :
    ∀ w < n + h + C.size,
      (M ≤ w ∨ (w < M ∧ w ∉ ancAux n h C R fuel k1 ∧ w ∉ ancAux n h C R fuel k2)) →
      (C.wires x1).getD w false = (C.wires x2).getD w false := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw_sz hcond
    by_cases hwM : w = M
    · subst hwM; exact hMeq
    · by_cases hwin : w < n + h
      · have hk1_le : k1 ≤ M := ancAux_ge_start hRB fuel k1 M hM1
        have hk2_le : k2 ≤ M := ancAux_ge_start hRB fuel k2 M hM2
        have hwk1 : w ≠ k1 := by
          intro hwk; subst hwk
          rcases hcond with hge | ⟨_, hn1, _⟩
          · omega
          · exact hn1 (ancAux_self_mem n h C R fuel w)
        have hwk2 : w ≠ k2 := by
          intro hwk; subst hwk
          rcases hcond with hge | ⟨_, _, hn2⟩
          · omega
          · exact hn2 (ancAux_self_mem n h C R fuel w)
        rw [wires_getD_input C x1 w (by omega), wires_getD_input C x2 w (by omega)]
        exact hdiff w hwin hwk1 hwk2
      · set j := w - (n + h)
        have hj : j < C.gates.length := by unfold Circuit.size at hw_sz; omega
        have hw_eq : w = n + h + j := by omega
        have h1 := wires_getD_gate C x1 (hx1.symm ▸ hRB) j hj
        have h2 := wires_getD_gate C x2 (hx2.symm ▸ hRB) j hj
        rw [hx1] at h1; rw [hx2] at h2
        rw [hw_eq, h1, h2]
        congr 1
        apply List.map_congr_left
        intro u hu
        have hult : u < w := by
          have := hRB j hj u hu; omega
        apply ih u hult (by omega)
        by_cases huM : M ≤ u
        · exact Or.inl huM
        · right
          refine ⟨by omega, ?_, ?_⟩
          · intro hu1
            rcases ancAux_step_mem hRB fuel k1 u hu1 with hlast | ⟨y, hy, hsy⟩
            · have hM_le_last : M ≤ u := by
                have hgt : ¬ u < M := by
                  intro hlt
                  have hlast_eq : u = (ancAux n h C R fuel k1).getLast (ancAux_ne_nil n h C R fuel k1) := hlast
                  have hle_all : ∀ z ∈ ancAux n h C R fuel k1, z ≤ u := by
                    intro z hz
                    have hsub := ancAux_suffix hRB fuel k1 u hfuel1 (by omega) hu1 z
                    by_contra hzu
                    have hzy : z ∈ ancAux n h C R fuel u := hsub.mpr ⟨hz, by omega⟩
                    have hnone := ancAux_last_none (R := R) hRB fuel k1 hfuel1 (by omega)
                    rw [← hlast_eq] at hnone
                    have hu_only : ancAux n h C R fuel u = [u] := by
                      cases fuel with
                      | zero => rfl
                      | succ ff => simp [ancAux, hnone]
                    rw [hu_only] at hzy
                    simp at hzy; omega
                  have := hle_all M hM1; omega
                omega
              omega
            · obtain ⟨_, _, j0, hj0, hy_eq, _, _, hother, _⟩ := nextWire_spec hRB hsy
              have hjeq : j = j0 := by
                by_contra hne; exact hother j hj hne hu
              subst hjeq
              have hw_mem : w ∈ ancAux n h C R fuel k1 := by
                rw [hw_eq, ← hy_eq]; exact hy
              have hwm_le : w ≤ M := by
                have hge := ancAux_gt_ge_next hRB fuel k1 u M w (by rw [hw_eq, ← hy_eq]; exact hsy) hu1 hM1 (by omega)
                exact hge
              rcases hcond with hge | ⟨_, hn1, _⟩
              · omega
              · exact hn1 hw_mem
          · intro hu2
            rcases ancAux_step_mem hRB fuel k2 u hu2 with hlast | ⟨y, hy, hsy⟩
            · have hle_all : ∀ z ∈ ancAux n h C R fuel k2, z ≤ u := by
                intro z hz
                have hsub := ancAux_suffix hRB fuel k2 u hfuel2 (by omega) hu2 z
                by_contra hzu
                have hzy : z ∈ ancAux n h C R fuel u := hsub.mpr ⟨hz, by omega⟩
                have hnone := ancAux_last_none (R := R) hRB fuel k2 hfuel2 (by omega)
                rw [← hlast] at hnone
                have hu_only : ancAux n h C R fuel u = [u] := by
                  cases fuel with
                  | zero => rfl
                  | succ ff => simp [ancAux, hnone]
                rw [hu_only] at hzy
                simp at hzy; omega
              have := hle_all M hM2; omega
            · obtain ⟨_, _, j0, hj0, hy_eq, _, _, hother, _⟩ := nextWire_spec hRB hsy
              have hjeq : j = j0 := by
                by_contra hne; exact hother j hj hne hu
              subst hjeq
              have hw_mem : w ∈ ancAux n h C R fuel k2 := by
                rw [hw_eq, ← hy_eq]; exact hy
              have hwm_le : w ≤ M :=
                ancAux_gt_ge_next hRB fuel k2 u M w (by rw [hw_eq, ← hy_eq]; exact hsy) hu2 hM2 (by omega)
              rcases hcond with hge | ⟨_, _, hn2⟩
              · omega
              · exact hn2 hw_mem

lemma forward_dir (n : ℕ) (hn : 0 < n) (E : Fin n → Fin n → Bool)
    (hE_irref : ∀ i, E i i = false) (hE_symm : ∀ i j, E i j = E j i)
    (r f : ℕ)
    (hcan : ∃ h : ℕ, ∃ A : Fin n → (Fin n → Bool) → Bool,
      ∃ B : Fin h → Fin n → Fin n → Bool, ∃ C : Circuit,
        IsAO2 (n+h) C ∧ C.output < n+h+C.size ∧
        let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
        (pins.filter (fun w => w < n)).length ≤ n+r ∧
        (Finset.range C.size).sum (fun j => pins.count (n+h+j) - 1) ≤ f ∧
        ∀ x : Fin n → Bool, ∀ i j : Fin n,
          C.eval (List.ofFn (fun u => A u x) ++ List.ofFn (fun v => B v i j)) =
            (if E i j then (x i && x j) else (x i || x j))) :
    ∃ keep : Finset (Fin n), n ≤ keep.card + r ∧
      ∃ c : Fin n → Fin (f+1),
        ¬ ∃ i j u v : Fin n, i ∈ keep ∧ j ∈ keep ∧ u ∈ keep ∧ v ∈ keep ∧
          [i,j,u,v].Nodup ∧ c i = c j ∧ c j = c u ∧ c u = c v ∧
          E i j = true ∧ E j u = true ∧ E u v = true ∧
          E i u = false ∧ E i v = false ∧ E j v = false := by
  rcases hcan with ⟨h, A, B, C, ⟨hAO, hRB, hLen2⟩, hOutLt, hDataLe, hGateLe, hEval⟩
  set pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
  let F : (Fin n → Bool) → (Fin n → Bool) := fun x u => A u x
  let G : (Fin n → Bool) → (Fin n → Bool) := fun y i =>
    C.eval (List.ofFn y ++ List.ofFn (fun v => B v i i))
  have hGF : ∀ x, G (F x) = x := by
    intro x; funext i
    simp only [G, F, hEval, hE_irref, Bool.false_eq_true, ↓reduceIte, Bool.or_self]
  have hG_surj : Function.Surjective G := fun x => ⟨F x, hGF x⟩
  have hG_bij : Function.Bijective G := Finite.surjective_iff_bijective.mp hG_surj
  have hG_mono : ∀ y1 y2, (∀ u, y1 u ≤ y2 u) → ∀ i, G y1 i ≤ G y2 i := by
    intro y1 y2 hle i
    apply eval_mono C hAO
    · simp
    · intro k
      by_cases hk : k < n
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hk]), List.getElem?_append_left (by simp [hk])]
        simp [hk, hle ⟨k, hk⟩]
      · by_cases hk2 : k < n + h
        · have hge : (List.ofFn y1).length ≤ k := by simp; omega
          have hge2 : (List.ofFn y2).length ≤ k := by simp; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
            List.getElem?_append_right hge2]
        · have hge1 : (List.ofFn y1 ++ List.ofFn (fun v => B v i i)).length ≤ k := by simp; omega
          have hge2 : (List.ofFn y2 ++ List.ofFn (fun v => B v i i)).length ≤ k := by simp; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
  obtain ⟨π, hπ⟩ := mono_bij_perm G hG_mono hG_bij
  have hA_eq : ∀ x u, A u x = x (π u) := by
    intro x u
    have := hπ (F x) u
    rw [hGF x] at this
    exact this.symm
  let w : Fin n → ℕ := fun i => (π.symm i).val
  have hw_lt : ∀ i, w i < n := fun i => (π.symm i).isLt
  have hw_inj : Function.Injective w := fun i j hij =>
    π.symm.injective (Fin.ext hij)
  have hEvalX : ∀ (x : Fin n → Bool) (i j : Fin n),
      C.eval (List.ofFn (fun u => x (π u)) ++ List.ofFn (fun v => B v i j)) =
        (if E i j then (x i && x j) else (x i || x j)) := by
    intro x i j
    have hfn : (fun u => A u x) = (fun u => x (π u)) := funext (hA_eq x)
    rw [← hfn]
    exact hEval x i j
  have hcnt_pos : ∀ i : Fin n, 1 ≤ pins.count (w i) := by
    intro i
    by_contra hzero
    have hc0 : pins.count (w i) = 0 := by omega
    have hnot_mem : w i ∉ pins := List.count_eq_zero.mp hc0
    have hno_gate : ∀ g ∈ C.gates, w i ∉ g.inputs := by
      intro g hg hmem
      apply hnot_mem
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, hg, hmem⟩)
    have hno_out : w i ≠ C.output := by
      intro heq; apply hnot_mem; exact List.mem_append_right _ (by simp [heq])
    let x0 : Fin n → Bool := fun _ => false
    let x1 : Fin n → Bool := fun u => decide (u = i)
    have heq := eval_eq_of_irrel C
      (List.ofFn (fun u => x0 (π u)) ++ List.ofFn (fun v => B v i i))
      (List.ofFn (fun u => x1 (π u)) ++ List.ofFn (fun v => B v i i))
      (w i) (by simp) ?_ hno_gate hno_out
    · rw [hEvalX x0 i i, hEvalX x1 i i, hE_irref] at heq
      simp [x0, x1] at heq
    · intro m hm
      by_cases hmn : m < n
      · rw [getD_append_left _ _ _ _ (by simp [hmn]), getD_append_left _ _ _ _ (by simp [hmn]),
          getD_ofFn _ _ _ hmn, getD_ofFn _ _ _ hmn]
        have hne : π ⟨m, hmn⟩ ≠ i := by
          intro heq
          apply hm
          have : (⟨m, hmn⟩ : Fin n) = π.symm i := by
            apply π.injective; simpa using heq
          simpa [w] using congrArg Fin.val this
        simp [x0, x1, hne]
      · rw [getD_append_right _ _ _ _ (by simp; omega), getD_append_right _ _ _ _ (by simp; omega)]
        simp
  let keep : Finset (Fin n) := Finset.univ.filter (fun i => pins.count (w i) = 1)
  have hkeep_card : n ≤ keep.card + r := by
    have hsum_all : ∑ i : Fin n, pins.count (w i) = (pins.filter (fun k => k < n)).length := by
      rw [length_filter_lt_eq_sum_count]
      have h1 : ∑ i : Fin n, pins.count (w i) = ∑ u : Fin n, pins.count u.val := by
        exact Fintype.sum_equiv π.symm _ _ (fun _ => rfl)
      rw [h1, Fin.sum_univ_eq_sum_range (fun k => pins.count k) n]
    have hle_sum : keep.card + 2 * (Finset.univ \ keep).card ≤ ∑ i : Fin n, pins.count (w i) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ keep)]
      have h1 : keep.card ≤ ∑ i ∈ keep, pins.count (w i) := by
        calc keep.card = ∑ _i ∈ keep, 1 := by simp
        _ ≤ ∑ i ∈ keep, pins.count (w i) := Finset.sum_le_sum fun i _ => hcnt_pos i
      have h2 : 2 * (Finset.univ \ keep).card ≤ ∑ i ∈ Finset.univ \ keep, pins.count (w i) := by
        calc 2 * (Finset.univ \ keep).card = ∑ _i ∈ Finset.univ \ keep, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ i ∈ Finset.univ \ keep, pins.count (w i) := by
          apply Finset.sum_le_sum
          intro i hi
          have hne1 : pins.count (w i) ≠ 1 := by
            have := (Finset.mem_sdiff.mp hi).2
            simpa [keep] using this
          have hpos := hcnt_pos i
          omega
      omega
    have hcard_sdiff : (Finset.univ \ keep).card = n - keep.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ keep), Finset.card_univ, Fintype.card_fin]
    have hkeep_le : keep.card ≤ n := by
      calc keep.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Fintype.card_fin n
    omega
  let R_gates : Finset ℕ := (Finset.range C.size).filter (fun j => 2 ≤ pins.count (n + h + j))
  have hRg_card : R_gates.card ≤ f := by
    calc R_gates.card = ∑ _j ∈ R_gates, 1 := by simp
      _ ≤ ∑ j ∈ R_gates, (pins.count (n + h + j) - 1) := by
        apply Finset.sum_le_sum
        intro j hj
        have := (Finset.mem_filter.mp hj).2
        omega
      _ ≤ ∑ j ∈ Finset.range C.size, (pins.count (n + h + j) - 1) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ f := hGateLe
  let R : Finset ℕ := insert C.output (R_gates.image (fun j => n + h + j))
  have hR_card : R.card ≤ f + 1 := by
    calc R.card ≤ (R_gates.image (fun j => n + h + j)).card + 1 := Finset.card_insert_le _ _
      _ ≤ R_gates.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ f + 1 := Nat.add_le_add_right hRg_card 1
  have hOutR : C.output ∈ R := Finset.mem_insert_self _ _
  let fuel := n + h + C.size
  have hfuel_eq : fuel = n + h + C.size := rfl
  let anc : Fin n → List ℕ := fun i => ancAux n h C R fuel (w i)
  let top : Fin n → ℕ := fun i => (anc i).getLast (ancAux_ne_nil n h C R fuel (w i))
  have htop_R : ∀ i ∈ keep, top i ∈ R := by
    intro i hi
    have hwi_lt := hw_lt i
    by_contra hnotR
    have hnone := ancAux_last_none (R := R) hRB fuel (w i) (by omega) (by omega)
    have hnot_out : C.output ∉ anc i := by
      intro hout
      rcases ancAux_step_mem hRB fuel (w i) C.output hout with hlast | ⟨y, _, hsy⟩
      · exact hnotR (by change (anc i).getLast _ ∈ R; rw [← hlast]; exact hOutR)
      · exact (nextWire_spec hRB hsy).1 hOutR
    let x0 : Fin n → Bool := fun _ => false
    let x1 : Fin n → Bool := fun u => decide (u = i)
    have htop_cnt0 : pins.count (top i) = 0 := by
      have hne1 : pins.count (top i) ≠ 1 := by
        have := (nextWire_eq_none_iff hRB hOutR (top i)).mp hnone
        rcases this with hR | hne1
        · exact absurd hR hnotR
        · exact hne1
      by_cases htw : top i = w i
      · have hw1 : pins.count (w i) = 1 := (Finset.mem_filter.mp hi).2
        rw [htw] at hne1; exact absurd hw1 hne1
      · have hgt : w i < top i := by
          have := ancAux_ge_start hRB fuel (w i) (top i) (List.getLast_mem _)
          omega
        have hge_nh : n + h ≤ top i := ancAux_in_tail_gate hRB fuel (w i) (top i) (List.getLast_mem _) hgt
        have hlt_sz : top i < n + h + C.size := ancAux_lt_bound hRB fuel (w i) (top i) (by omega) (List.getLast_mem _)
        set j0 := top i - (n + h)
        have hj0 : j0 < C.size := by omega
        have htop_eq : top i = n + h + j0 := by omega
        have hnot_ge2 : ¬ (2 ≤ pins.count (n + h + j0)) := by
          intro hge2
          apply hnotR
          apply Finset.mem_insert_of_mem
          exact Finset.mem_image.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj0, hge2⟩, htop_eq.symm⟩
        rw [htop_eq] at hne1 ⊢
        omega
    have hwire_eq : ∀ z < n + h + C.size, z ∉ anc i →
        (C.wires (List.ofFn (fun u => x0 (π u)) ++ List.ofFn (fun v => B v i i))).getD z false =
        (C.wires (List.ofFn (fun u => x1 (π u)) ++ List.ofFn (fun v => B v i i))).getD z false := by
      intro z
      induction z using Nat.strongRecOn with
      | ind z ih =>
        intro hz_sz hz_not
        by_cases hzin : z < n + h
        · rw [wires_getD_input C _ z (by simp; omega), wires_getD_input C _ z (by simp; omega)]
          have hzk : z ≠ w i := fun hzk => hz_not (hzk ▸ ancAux_self_mem n h C R fuel (w i))
          by_cases hzn : z < n
          · rw [getD_append_left _ _ _ _ (by simp [hzn]), getD_append_left _ _ _ _ (by simp [hzn]),
              getD_ofFn _ _ _ hzn, getD_ofFn _ _ _ hzn]
            have hne : π ⟨z, hzn⟩ ≠ i := by
              intro heq; apply hzk
              have : (⟨z, hzn⟩ : Fin n) = π.symm i := π.injective (by simpa using heq)
              simpa [w] using congrArg Fin.val this
            simp [x0, x1, hne]
          · rw [getD_append_right _ _ _ _ (by simp; omega), getD_append_right _ _ _ _ (by simp; omega)]
            simp
        · set j := z - (n + h)
          have hj : j < C.gates.length := by unfold Circuit.size at hz_sz; omega
          have hz_eq : z = n + h + j := by omega
          have hl1 : (List.ofFn (fun u => x0 (π u)) ++ List.ofFn (fun v => B v i i)).length = n + h := by simp
          have hl2 : (List.ofFn (fun u => x1 (π u)) ++ List.ofFn (fun v => B v i i)).length = n + h := by simp
          have h1 := wires_getD_gate C _ (hl1.symm ▸ hRB) j hj
          have h2 := wires_getD_gate C _ (hl2.symm ▸ hRB) j hj
          rw [hl1] at h1; rw [hl2] at h2
          rw [hz_eq, h1, h2]
          congr 1
          apply List.map_congr_left
          intro u hu
          have hult : u < z := by have := hRB j hj u hu; omega
          have hunot : u ∉ anc i := by
            intro huanc
            rcases ancAux_step_mem hRB fuel (w i) u huanc with hlast | ⟨y, hy, hsy⟩
            · rw [hlast] at hu
              have : top i ∈ pins := List.mem_append_left _ (List.mem_flatMap.mpr ⟨gateAt C j, ?_, hu⟩)
              · exact absurd (List.count_pos_iff.mpr this) (by omega)
              · unfold gateAt
                have : C.gates.getD j ⟨GateOp.or, []⟩ = C.gates[j] := by
                  simp [List.getD_eq_getElem?_getD, hj]
                rw [this]; exact List.getElem_mem hj
            · obtain ⟨_, _, j0, hj0, hy_eq, _, _, hother, _⟩ := nextWire_spec hRB hsy
              have hjeq : j = j0 := by by_contra hne; exact hother j hj hne hu
              subst hjeq
              exact hz_not (hz_eq ▸ hy_eq ▸ hy)
          exact ih u hult (by omega) hunot
    have heval_eq : C.eval (List.ofFn (fun u => x0 (π u)) ++ List.ofFn (fun v => B v i i)) =
        C.eval (List.ofFn (fun u => x1 (π u)) ++ List.ofFn (fun v => B v i i)) :=
      hwire_eq C.output hOutLt hnot_out
    rw [hEvalX x0 i i, hEvalX x1 i i, hE_irref] at heval_eq
    simp [x0, x1] at heval_eq
  let embR : R ↪ Fin (f + 1) :=
    (R.equivFin.toEmbedding).trans (Fin.castLEOrderEmb hR_card).toEmbedding
  let c : Fin n → Fin (f + 1) := fun i =>
    if hmem : top i ∈ R then embR ⟨top i, hmem⟩ else ⟨0, Nat.zero_lt_succ f⟩
  refine ⟨keep, hkeep_card, c, ?_⟩
  have htop_eq_of_c : ∀ i ∈ keep, ∀ j ∈ keep, c i = c j → top i = top j := by
    intro i hi j hj hcij
    simp only [c, dif_pos (htop_R i hi), dif_pos (htop_R j hj)] at hcij
    exact congrArg Subtype.val (embR.injective hcij)
  have hlca_exists : ∀ i ∈ keep, ∀ j ∈ keep, i ≠ j → top i = top j →
      ∃ M : ℕ, M ∈ anc i ∧ M ∈ anc j ∧
        (∀ z ∈ anc i, z ∈ anc j → M ≤ z) ∧
        (∃ idx < C.size, M = n + h + idx ∧
          (gateAt C idx).op = if E i j then GateOp.and else GateOp.or) := by
    intro i hi j hj hne htop_eq
    have hwi_lt_n := hw_lt i
    have hwj_lt_n := hw_lt j
    let common := (anc i).filter (fun z => decide (z ∈ anc j))
    have hcommon_ne : common ≠ [] := by
      intro hnil
      have hmem : top i ∈ common := List.mem_filter.mpr
        ⟨List.getLast_mem _, by rw [decide_eq_true_eq, htop_eq]; exact List.getLast_mem _⟩
      rw [hnil] at hmem; cases hmem
    let M := common.head hcommon_ne
    have hM_mem : M ∈ common := List.head_mem hcommon_ne
    have hMi : M ∈ anc i := (List.mem_filter.mp hM_mem).1
    have hMj : M ∈ anc j := by simpa using (List.mem_filter.mp hM_mem).2
    have hM_min : ∀ z ∈ anc i, z ∈ anc j → M ≤ z := by
      intro z hzi hzj
      have hz_mem : z ∈ common := List.mem_filter.mpr ⟨hzi, by simpa using hzj⟩
      have hpw : common.Pairwise (· < ·) := (ancAux_strict (R := R) hRB fuel (w i)).filter _
      cases hc : common with
      | nil => exact absurd hc hcommon_ne
      | cons a rest =>
        have hMa : M = a := by simp [M, hc]
        rw [hc] at hz_mem hpw
        rcases List.mem_cons.mp hz_mem with rfl | hz'
        · omega
        · exact Nat.le_of_lt ((List.pairwise_cons.mp hpw).1 z hz' |> fun h => hMa ▸ h)
    have hwi_lt_M : w i < M := by
      have hle := ancAux_ge_start hRB fuel (w i) M hMi
      have hneM : w i ≠ M := by
        intro heq
        have hMj' : w i ∈ anc j := heq ▸ hMj
        have hle2 := ancAux_ge_start hRB fuel (w j) (w i) hMj'
        by_cases hlt2 : w j < w i
        · have := ancAux_in_tail_gate hRB fuel (w j) (w i) hMj' hlt2
          omega
        · have : w i = w j := by omega
          exact hne (hw_inj this)
      omega
    have hwj_lt_M : w j < M := by
      have hle := ancAux_ge_start hRB fuel (w j) M hMj
      have hneM : w j ≠ M := by
        intro heq
        have hMi' : w j ∈ anc i := heq ▸ hMi
        have := ancAux_in_tail_gate hRB fuel (w i) (w j) hMi' (heq ▸ hwi_lt_M)
        omega
      omega
    obtain ⟨pi, hpi_mem, hpi_step⟩ := ancAux_pred hRB fuel (w i) M hMi hwi_lt_M
    obtain ⟨pj, hpj_mem, hpj_step⟩ := ancAux_pred hRB fuel (w j) M hMj hwj_lt_M
    obtain ⟨idx, hidx, hM_eq, hpi_lt, hpi_cnt, _, _⟩ := (nextWire_spec hRB hpi_step).2.2
    obtain ⟨idx', hidx', hM_eq', hpj_lt, hpj_cnt, _, _⟩ := (nextWire_spec hRB hpj_step).2.2
    have hidx_eq : idx = idx' := by omega
    subst hidx_eq
    have hidx_len : idx < C.gates.length := hidx
    have hpi_ne_pj : pi ≠ pj := by
      intro heq; subst heq
      have := hM_min pi hpi_mem hpj_mem
      omega
    have hpi_in : pi ∈ (gateAt C idx).inputs := List.count_pos_iff.mp (by omega)
    have hpj_in : pj ∈ (gateAt C idx).inputs := List.count_pos_iff.mp (by omega)
    have hinputs_len : (gateAt C idx).inputs.length = 2 := by
      apply hLen2
      unfold gateAt
      have : C.gates.getD idx ⟨GateOp.or, []⟩ = C.gates[idx] := by
        simp [List.getD_eq_getElem?_getD, hidx_len]
      rw [this]; exact List.getElem_mem hidx_len
    have hinputs_cases : (gateAt C idx).inputs = [pi, pj] ∨ (gateAt C idx).inputs = [pj, pi] := by
      cases hin : (gateAt C idx).inputs with
      | nil => rw [hin] at hinputs_len; cases hinputs_len
      | cons a rest =>
        cases rest with
        | nil => rw [hin] at hinputs_len; cases hinputs_len
        | cons b rest2 =>
          cases rest2 with
          | cons _ _ => rw [hin] at hinputs_len; simp at hinputs_len
          | nil =>
            rw [hin] at hpi_in hpj_in
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpi_in hpj_in
            rcases hpi_in with rfl | rfl <;> rcases hpj_in with rfl | rfl
            · exact absurd rfl hpi_ne_pj
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hpi_ne_pj
    let mkIn : Bool → Bool → List Bool := fun a b =>
      List.ofFn (fun u => (fun t => if t = i then a else if t = j then b else false) (π u)) ++
      List.ofFn (fun v => B v i j)
    have hmkLen : ∀ a b, (mkIn a b).length = n + h := fun _ _ => by simp [mkIn]
    have hmkEval : ∀ a b, C.eval (mkIn a b) = if E i j then (a && b) else (a || b) := by
      intro a b
      have := hEvalX (fun t => if t = i then a else if t = j then b else false) i j
      simpa [mkIn, hne.symm] using this
    have hpi_indep_b : ∀ a b1 b2,
        (C.wires (mkIn a b1)).getD pi false = (C.wires (mkIn a b2)).getD pi false := by
      intro a b1 b2
      apply wires_eq_outside_anc (R := R) (fuel := fuel) (bound := M)
        hRB (mkIn a b1) (mkIn a b2) (hmkLen a b1) (hmkLen a b2) (w j) (by omega)
      · intro m hmn hmwj
        by_cases hm_n : m < n
        · simp only [mkIn]
          rw [getD_append_left _ _ _ _ (by simp [hm_n]), getD_append_left _ _ _ _ (by simp [hm_n]),
            getD_ofFn _ _ _ hm_n, getD_ofFn _ _ _ hm_n]
          have hne_j : π ⟨m, hm_n⟩ ≠ j := by
            intro heq; apply hmwj
            have : (⟨m, hm_n⟩ : Fin n) = π.symm j := π.injective (by simpa using heq)
            simpa [w] using congrArg Fin.val this
          simp [hne_j]
        · simp only [mkIn]
          rw [getD_append_right _ _ _ _ (by simp; omega), getD_append_right _ _ _ _ (by simp; omega)]
          simp
      · omega
      · intro z hz hzlt
        rcases ancAux_step_mem hRB fuel (w j) z hz with hlast | ⟨y, _, hsy⟩
        · have hle_all : M ≤ z := by
            have hnone := ancAux_last_none (R := R) hRB fuel (w j) (by omega) (by omega)
            rw [← hlast] at hnone
            by_contra hltM
            have hsub := ancAux_suffix hRB fuel (w j) z (by omega) (by omega) hz M
            have hM_in_z : M ∈ ancAux n h C R fuel z := hsub.mpr ⟨hMj, by omega⟩
            have hz_only : ancAux n h C R fuel z = [z] := by
              cases hfz : fuel with
              | zero => omega
              | succ ff => simp [ancAux, hnone]
            rw [hz_only] at hM_in_z
            simp at hM_in_z; omega
          omega
        · rw [hsy]; simp
      · exact hpi_lt
      · omega
      · intro hpi_j
        have := hM_min pi hpi_mem hpi_j
        omega
    have hpj_indep_a : ∀ a1 a2 b,
        (C.wires (mkIn a1 b)).getD pj false = (C.wires (mkIn a2 b)).getD pj false := by
      intro a1 a2 b
      apply wires_eq_outside_anc (R := R) (fuel := fuel) (bound := M)
        hRB (mkIn a1 b) (mkIn a2 b) (hmkLen a1 b) (hmkLen a2 b) (w i) (by omega)
      · intro m hmn hmwi
        by_cases hm_n : m < n
        · simp only [mkIn]
          rw [getD_append_left _ _ _ _ (by simp [hm_n]), getD_append_left _ _ _ _ (by simp [hm_n]),
            getD_ofFn _ _ _ hm_n, getD_ofFn _ _ _ hm_n]
          have hne_i : π ⟨m, hm_n⟩ ≠ i := by
            intro heq; apply hmwi
            have : (⟨m, hm_n⟩ : Fin n) = π.symm i := π.injective (by simpa using heq)
            simpa [w] using congrArg Fin.val this
          simp [hne_i]
        · simp only [mkIn]
          rw [getD_append_right _ _ _ _ (by simp; omega), getD_append_right _ _ _ _ (by simp; omega)]
          simp
      · omega
      · intro z hz hzlt
        rcases ancAux_step_mem hRB fuel (w i) z hz with hlast | ⟨y, _, hsy⟩
        · have hnone := ancAux_last_none (R := R) hRB fuel (w i) (by omega) (by omega)
          rw [← hlast] at hnone
          by_contra _
          have hsub := ancAux_suffix hRB fuel (w i) z (by omega) (by omega) hz M
          have hM_in_z : M ∈ ancAux n h C R fuel z := hsub.mpr ⟨hMi, by omega⟩
          have hz_only : ancAux n h C R fuel z = [z] := by
            cases hfz : fuel with
            | zero => omega
            | succ ff => simp [ancAux, hnone]
          rw [hz_only] at hM_in_z
          simp at hM_in_z; omega
        · rw [hsy]; simp
      · exact hpj_lt
      · omega
      · intro hpj_i
        have := hM_min pj hpj_i hpj_mem
        omega
    have hM_val : ∀ a b,
        (C.wires (mkIn a b)).getD M false =
          (gateAt C idx).op.eval
            [(C.wires (mkIn a b)).getD pi false, (C.wires (mkIn a b)).getD pj false] := by
      intro a b
      have hg := wires_getD_gate C (mkIn a b) ((hmkLen a b).symm ▸ hRB) idx hidx_len
      rw [hmkLen a b, ← hM_eq] at hg
      rw [hg]
      have hop : (gateAt C idx).op = GateOp.and ∨ (gateAt C idx).op = GateOp.or := by
        apply hAO
        unfold gateAt
        have : C.gates.getD idx ⟨GateOp.or, []⟩ = C.gates[idx] := by
          simp [List.getD_eq_getElem?_getD, hidx_len]
        rw [this]; exact List.getElem_mem hidx_len
      rcases hinputs_cases with h1 | h2
      · rw [h1]; rfl
      · rw [h2]
        rcases hop with hop | hop <;> simp [hop, GateOp.eval, Bool.and_comm, Bool.or_comm]
    have hOut_of_M : ∀ a1 b1 a2 b2,
        (C.wires (mkIn a1 b1)).getD M false = (C.wires (mkIn a2 b2)).getD M false →
        C.eval (mkIn a1 b1) = C.eval (mkIn a2 b2) := by
      intro a1 b1 a2 b2 hMeq
      have hdiff : ∀ m < n + h, m ≠ w i → m ≠ w j →
          (mkIn a1 b1).getD m false = (mkIn a2 b2).getD m false := by
        intro m hmn hmwi hmwj
        by_cases hm_n : m < n
        · simp only [mkIn]
          rw [getD_append_left _ _ _ _ (by simp [hm_n]), getD_append_left _ _ _ _ (by simp [hm_n]),
            getD_ofFn _ _ _ hm_n, getD_ofFn _ _ _ hm_n]
          have hne_i : π ⟨m, hm_n⟩ ≠ i := by
            intro heq; apply hmwi
            have : (⟨m, hm_n⟩ : Fin n) = π.symm i := π.injective (by simpa using heq)
            simpa [w] using congrArg Fin.val this
          have hne_j : π ⟨m, hm_n⟩ ≠ j := by
            intro heq; apply hmwj
            have : (⟨m, hm_n⟩ : Fin n) = π.symm j := π.injective (by simpa using heq)
            simpa [w] using congrArg Fin.val this
          simp [hne_i, hne_j]
        · simp only [mkIn]
          rw [getD_append_right _ _ _ _ (by simp; omega), getD_append_right _ _ _ _ (by simp; omega)]
          simp
      have hall := wires_eq_above_lca (R := R) hRB (mkIn a1 b1) (mkIn a2 b2) (hmkLen a1 b1) (hmkLen a2 b2)
        (w i) (w j) (by omega) (by omega) hdiff fuel (by omega) (by omega) M hMi hMj hMeq
      apply hall C.output hOutLt
      by_cases hMle : M ≤ C.output
      · exact Or.inl hMle
      · right
        refine ⟨by omega, ?_, ?_⟩
        · intro hout_i
          rcases ancAux_step_mem hRB fuel (w i) C.output hout_i with hlast | ⟨_, _, hsy⟩
          · have hnone := ancAux_last_none (R := R) hRB fuel (w i) (by omega) (by omega)
            rw [← hlast] at hnone
            have hsub := ancAux_suffix hRB fuel (w i) C.output (by omega) (by omega) hout_i M
            have hM_in : M ∈ ancAux n h C R fuel C.output := hsub.mpr ⟨hMi, by omega⟩
            have ho_only : ancAux n h C R fuel C.output = [C.output] := by
              cases hfz : fuel with
              | zero => omega
              | succ ff => simp [ancAux, hnone]
            rw [ho_only] at hM_in; simp at hM_in; omega
          · exact (nextWire_spec hRB hsy).1 hOutR
        · intro hout_j
          rcases ancAux_step_mem hRB fuel (w j) C.output hout_j with hlast | ⟨_, _, hsy⟩
          · have hnone := ancAux_last_none (R := R) hRB fuel (w j) (by omega) (by omega)
            rw [← hlast] at hnone
            have hsub := ancAux_suffix hRB fuel (w j) C.output (by omega) (by omega) hout_j M
            have hM_in : M ∈ ancAux n h C R fuel C.output := hsub.mpr ⟨hMj, by omega⟩
            have ho_only : ancAux n h C R fuel C.output = [C.output] := by
              cases hfz : fuel with
              | zero => omega
              | succ ff => simp [ancAux, hnone]
            rw [ho_only] at hM_in; simp at hM_in; omega
          · exact (nextWire_spec hRB hsy).1 hOutR
    have hop_AO : (gateAt C idx).op = GateOp.and ∨ (gateAt C idx).op = GateOp.or := by
      apply hAO
      unfold gateAt
      have : C.gates.getD idx ⟨GateOp.or, []⟩ = C.gates[idx] := by
        simp [List.getD_eq_getElem?_getD, hidx_len]
      rw [this]; exact List.getElem_mem hidx_len
    let fi : Bool → Bool := fun a => (C.wires (mkIn a false)).getD pi false
    let fj : Bool → Bool := fun b => (C.wires (mkIn false b)).getD pj false
    have hfi_mono : fi false ≤ fi true := by
      apply foldl_wires_mono C.gates hAO (mkIn false false) (mkIn true false) (by simp [mkIn])
      intro m
      by_cases hm : m < n
      · simp only [mkIn]
        rw [getD_append_left _ _ _ _ (by simp [hm]), getD_append_left _ _ _ _ (by simp [hm]),
          getD_ofFn _ _ _ hm, getD_ofFn _ _ _ hm]
        split_ifs <;> simp
      · simp only [mkIn]
        rw [getD_append_right _ _ _ _ (by simp; omega), getD_append_right _ _ _ _ (by simp; omega)]
        simp only [List.length_ofFn]
        exact le_rfl
    have hfj_mono : fj false ≤ fj true := by
      apply foldl_wires_mono C.gates hAO (mkIn false false) (mkIn false true) (by simp [mkIn])
      intro m
      by_cases hm : m < n
      · simp only [mkIn]
        rw [getD_append_left _ _ _ _ (by simp [hm]), getD_append_left _ _ _ _ (by simp [hm]),
          getD_ofFn _ _ _ hm, getD_ofFn _ _ _ hm]
        split_ifs <;> simp
      · simp only [mkIn]
        rw [getD_append_right _ _ _ _ (by simp; omega), getD_append_right _ _ _ _ (by simp; omega)]
        simp only [List.length_ofFn]
        exact le_rfl
    have hM_ff : (C.wires (mkIn false false)).getD M false =
        (gateAt C idx).op.eval [fi false, fj false] := hM_val false false
    have hM_ft : (C.wires (mkIn false true)).getD M false =
        (gateAt C idx).op.eval [fi false, fj true] := by
      rw [hM_val, hpi_indep_b false true false]
    have hM_tf : (C.wires (mkIn true false)).getD M false =
        (gateAt C idx).op.eval [fi true, fj false] := by
      rw [hM_val, hpj_indep_a true false false]
    have hM_tt : (C.wires (mkIn true true)).getD M false =
        (gateAt C idx).op.eval [fi true, fj true] := by
      rw [hM_val, hpi_indep_b true true false, hpj_indep_a true false true]
    have hop_eq : (gateAt C idx).op = if E i j then GateOp.and else GateOp.or := by
      have hff := hmkEval false false
      have hft := hmkEval false true
      have htf := hmkEval true false
      have htt := hmkEval true true
      cases hE : E i j with
      | true =>
        simp only [hE, ↓reduceIte] at hff hft htf htt ⊢
        rcases hop_AO with h_and | h_or
        · exact h_and
        · exfalso
          have h1 : (C.wires (mkIn false true)).getD M false ≠ (C.wires (mkIn true true)).getD M false := by
            intro heq; have := hOut_of_M false true true true heq; rw [hft, htt] at this; cases this
          have h2 : (C.wires (mkIn true false)).getD M false ≠ (C.wires (mkIn true true)).getD M false := by
            intro heq; have := hOut_of_M true false true true heq; rw [htf, htt] at this; cases this
          have h3 : (C.wires (mkIn false false)).getD M false ≠ (C.wires (mkIn true true)).getD M false := by
            intro heq; have := hOut_of_M false false true true heq; rw [hff, htt] at this; cases this
          rw [hM_ft, hM_tt, h_or] at h1
          rw [hM_tf, hM_tt, h_or] at h2
          rw [hM_ff, hM_tt, h_or] at h3
          simp only [GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false] at h1 h2 h3
          have hm1 := hfi_mono; have hm2 := hfj_mono
          generalize fi false = a0 at h1 h2 h3 hm1
          generalize fi true = a1 at h1 h2 h3 hm1
          generalize fj false = b0 at h1 h2 h3 hm2
          generalize fj true = b1 at h1 h2 h3 hm2
          cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp [Bool.le_iff_imp] at h1 h2 h3 hm1 hm2
      | false =>
        simp only [hE, Bool.false_eq_true, ↓reduceIte] at hff hft htf htt ⊢
        rcases hop_AO with h_and | h_or
        · exfalso
          have h1 : (C.wires (mkIn false false)).getD M false ≠ (C.wires (mkIn false true)).getD M false := by
            intro heq; have := hOut_of_M false false false true heq; rw [hff, hft] at this; cases this
          have h2 : (C.wires (mkIn false false)).getD M false ≠ (C.wires (mkIn true false)).getD M false := by
            intro heq; have := hOut_of_M false false true false heq; rw [hff, htf] at this; cases this
          have h3 : (C.wires (mkIn false false)).getD M false ≠ (C.wires (mkIn true true)).getD M false := by
            intro heq; have := hOut_of_M false false true true heq; rw [hff, htt] at this; cases this
          rw [hM_ff, hM_ft, h_and] at h1
          rw [hM_ff, hM_tf, h_and] at h2
          rw [hM_ff, hM_tt, h_and] at h3
          simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true] at h1 h2 h3
          have hm1 := hfi_mono; have hm2 := hfj_mono
          generalize fi false = a0 at h1 h2 h3 hm1
          generalize fi true = a1 at h1 h2 h3 hm1
          generalize fj false = b0 at h1 h2 h3 hm2
          generalize fj true = b1 at h1 h2 h3 hm2
          cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp [Bool.le_iff_imp] at h1 h2 h3 hm1 hm2
        · exact h_or
    exact ⟨M, hMi, hMj, hM_min, idx, hidx, hM_eq, hop_eq⟩

  have hultrametric : ∀ a b d : Fin n, a ∈ keep → b ∈ keep → d ∈ keep →
      a ≠ b → b ≠ d → a ≠ d → top a = top b → top b = top d →
      ∀ mab mbd mad : ℕ,
        (mab ∈ anc a ∧ mab ∈ anc b ∧ ∀ z ∈ anc a, z ∈ anc b → mab ≤ z) →
        (mbd ∈ anc b ∧ mbd ∈ anc d ∧ ∀ z ∈ anc b, z ∈ anc d → mbd ≤ z) →
        (mad ∈ anc a ∧ mad ∈ anc d ∧ ∀ z ∈ anc a, z ∈ anc d → mad ≤ z) →
        (mab < mbd ∧ mad = mbd) ∨ (mbd < mab ∧ mad = mab) ∨ (mab = mbd ∧ mad < mab) := by
    intro a b d _ _ _ hab hbd had _ _ mab mbd mad ⟨hmab_a, hmab_b, hmab_min⟩
      ⟨hmbd_b, hmbd_d, hmbd_min⟩ ⟨hmad_a, hmad_d, hmad_min⟩
    have hwa_n := hw_lt a
    have hwb_n := hw_lt b
    have hwd_n := hw_lt d
    have hlt_or : mab < mbd ∨ mbd < mab ∨ mab = mbd := by omega
    rcases hlt_or with h1 | h2 | h3
    · left
      refine ⟨h1, ?_⟩
      have hmbd_a : mbd ∈ anc a := by
        have h1' := (ancAux_suffix hRB fuel (w b) mab (by omega) (by omega) hmab_b mbd).mpr ⟨hmbd_b, by omega⟩
        exact ((ancAux_suffix hRB fuel (w a) mab (by omega) (by omega) hmab_a mbd).mp h1').1
      have hle1 : mad ≤ mbd := hmad_min mbd hmbd_a hmbd_d
      have hle2 : mbd ≤ mad := by
        by_cases hmad_ge : mab ≤ mad
        · have hmad_b : mad ∈ anc b := by
            have h1' := (ancAux_suffix hRB fuel (w a) mab (by omega) (by omega) hmab_a mad).mpr ⟨hmad_a, hmad_ge⟩
            exact ((ancAux_suffix hRB fuel (w b) mab (by omega) (by omega) hmab_b mad).mp h1').1
          exact hmbd_min mad hmad_b hmad_d
        · have hmab_d : mab ∈ anc d := by
            have h1' := (ancAux_suffix hRB fuel (w a) mad (by omega) (by omega) hmad_a mab).mpr ⟨hmab_a, by omega⟩
            exact ((ancAux_suffix hRB fuel (w d) mad (by omega) (by omega) hmad_d mab).mp h1').1
          have := hmbd_min mab hmab_b hmab_d
          omega
      omega
    · right; left
      refine ⟨h2, ?_⟩
      have hmab_d : mab ∈ anc d := by
        have h1' := (ancAux_suffix hRB fuel (w b) mbd (by omega) (by omega) hmbd_b mab).mpr ⟨hmab_b, by omega⟩
        exact ((ancAux_suffix hRB fuel (w d) mbd (by omega) (by omega) hmbd_d mab).mp h1').1
      have hle1 : mad ≤ mab := hmad_min mab hmab_a hmab_d
      have hle2 : mab ≤ mad := by
        by_cases hmad_ge : mbd ≤ mad
        · have hmad_b : mad ∈ anc b := by
            have h1' := (ancAux_suffix hRB fuel (w d) mbd (by omega) (by omega) hmbd_d mad).mpr ⟨hmad_d, hmad_ge⟩
            exact ((ancAux_suffix hRB fuel (w b) mbd (by omega) (by omega) hmbd_b mad).mp h1').1
          exact hmab_min mad hmad_a hmad_b
        · have hmbd_a : mbd ∈ anc a := by
            have h1' := (ancAux_suffix hRB fuel (w d) mad (by omega) (by omega) hmad_d mbd).mpr ⟨hmbd_d, by omega⟩
            exact ((ancAux_suffix hRB fuel (w a) mad (by omega) (by omega) hmad_a mbd).mp h1').1
          have := hmab_min mbd hmbd_a hmbd_b
          omega
      omega
    · right; right
      subst h3
      refine ⟨rfl, ?_⟩
      have hwa_lt : w a < mab := by
        have hle := ancAux_ge_start hRB fuel (w a) mab hmab_a
        have hne : w a ≠ mab := by
          intro heq
          have hmab_b' : w a ∈ anc b := heq ▸ hmab_b
          have hle2 := ancAux_ge_start hRB fuel (w b) (w a) hmab_b'
          by_cases hlt : w b < w a
          · have := ancAux_in_tail_gate hRB fuel (w b) (w a) hmab_b' hlt; omega
          · exact hab (hw_inj (by omega))
        omega
      have hwb_lt : w b < mab := by
        have hle := ancAux_ge_start hRB fuel (w b) mab hmab_b
        have hne : w b ≠ mab := by
          intro heq
          have hmab_a' : w b ∈ anc a := heq ▸ hmab_a
          have := ancAux_in_tail_gate hRB fuel (w a) (w b) hmab_a' (heq ▸ hwa_lt); omega
        omega
      have hwd_lt : w d < mab := by
        have hle := ancAux_ge_start hRB fuel (w d) mab hmbd_d
        have hne : w d ≠ mab := by
          intro heq
          have hmbd_b' : w d ∈ anc b := heq ▸ hmbd_b
          have := ancAux_in_tail_gate hRB fuel (w b) (w d) hmbd_b' (heq ▸ hwb_lt); omega
        omega
      obtain ⟨pa, hpa_mem, hpa_step⟩ := ancAux_pred hRB fuel (w a) mab hmab_a hwa_lt
      obtain ⟨pb, hpb_mem, hpb_step⟩ := ancAux_pred hRB fuel (w b) mab hmab_b hwb_lt
      obtain ⟨pd, hpd_mem, hpd_step⟩ := ancAux_pred hRB fuel (w d) mab hmbd_d hwd_lt
      obtain ⟨idx, hidx, hmab_eq, hpa_lt, hpa_cnt, _, _⟩ := (nextWire_spec hRB hpa_step).2.2
      obtain ⟨idx2, _, hmab_eq2, _, hpb_cnt, _, _⟩ := (nextWire_spec hRB hpb_step).2.2
      obtain ⟨idx3, _, hmab_eq3, _, hpd_cnt, _, _⟩ := (nextWire_spec hRB hpd_step).2.2
      have h2 : idx = idx2 := by omega
      have h3 : idx = idx3 := by omega
      subst h2; subst h3
      have hidx_len : idx < C.gates.length := hidx
      have hpa_in : pa ∈ (gateAt C idx).inputs := List.count_pos_iff.mp (by omega)
      have hpb_in : pb ∈ (gateAt C idx).inputs := List.count_pos_iff.mp (by omega)
      have hpd_in : pd ∈ (gateAt C idx).inputs := List.count_pos_iff.mp (by omega)
      have hpa_ne_pb : pa ≠ pb := fun heq => by
        have := hmab_min pa hpa_mem (heq ▸ hpb_mem); omega
      have hpb_ne_pd : pb ≠ pd := fun heq => by
        have := hmbd_min pb hpb_mem (heq ▸ hpd_mem); omega
      have hlen2 : (gateAt C idx).inputs.length = 2 := by
        apply hLen2
        unfold gateAt
        have : C.gates.getD idx ⟨GateOp.or, []⟩ = C.gates[idx] := by
          simp [List.getD_eq_getElem?_getD, hidx_len]
        rw [this]; exact List.getElem_mem hidx_len
      have hpa_eq_pd : pa = pd := by
        cases hin : (gateAt C idx).inputs with
        | nil => rw [hin] at hlen2; cases hlen2
        | cons x rest =>
          cases rest with
          | nil => rw [hin] at hlen2; cases hlen2
          | cons y rest2 =>
            cases rest2 with
            | cons _ _ => rw [hin] at hlen2; simp at hlen2
            | nil =>
              rw [hin] at hpa_in hpb_in hpd_in
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hpa_in hpb_in hpd_in
              rcases hpa_in with rfl | rfl <;> rcases hpb_in with h1 | h1 <;> rcases hpd_in with h2 | h2
              all_goals subst_vars; try rfl
              all_goals first | exact absurd rfl hpa_ne_pb | exact absurd rfl hpb_ne_pd
      subst hpa_eq_pd
      have hle := hmad_min pa hpa_mem hpd_mem
      omega

  rintro ⟨i, j, u, v, hi, hj, hu, hv, hnodup, hcij, hcju, hcuv, hEij, hEju, hEuv, hEiu, hEiv, hEjv⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hij, hiu, hiv⟩, ⟨hju, hjv⟩, ⟨huv, _⟩⟩
  have htij := htop_eq_of_c i hi j hj hcij
  have htju := htop_eq_of_c j hj u hu hcju
  have htuv := htop_eq_of_c u hu v hv hcuv
  obtain ⟨mij, hmij_i, hmij_j, hmij_min, idx_ij, _, hmij_eq, hop_ij⟩ := hlca_exists i hi j hj hij htij
  obtain ⟨mju, hmju_j, hmju_u, hmju_min, idx_ju, _, hmju_eq, hop_ju⟩ := hlca_exists j hj u hu hju htju
  obtain ⟨muv, hmuv_u, hmuv_v, hmuv_min, idx_uv, _, hmuv_eq, hop_uv⟩ := hlca_exists u hu v hv huv htuv
  obtain ⟨miu, hmiu_i, hmiu_u, hmiu_min, idx_iu, _, hmiu_eq, hop_iu⟩ := hlca_exists i hi u hu hiu (htij.trans htju)
  obtain ⟨mjv, hmjv_j, hmjv_v, hmjv_min, idx_jv, _, hmjv_eq, hop_jv⟩ := hlca_exists j hj v hv hjv (htju.trans htuv)
  obtain ⟨miv, hmiv_i, hmiv_v, hmiv_min, idx_iv, _, hmiv_eq, hop_iv⟩ := hlca_exists i hi v hv hiv ((htij.trans htju).trans htuv)
  rw [hEij] at hop_ij; rw [hEju] at hop_ju; rw [hEuv] at hop_uv
  rw [hEiu] at hop_iu; rw [hEjv] at hop_jv; rw [hEiv] at hop_iv
  simp only [↓reduceIte, Bool.false_eq_true] at hop_ij hop_ju hop_uv hop_iu hop_jv hop_iv
  have hne_op : ∀ a b, (∃ idx1, a = n + h + idx1 ∧ (gateAt C idx1).op = GateOp.and) →
      (∃ idx2, b = n + h + idx2 ∧ (gateAt C idx2).op = GateOp.or) → a ≠ b := by
    rintro a b ⟨i1, rfl, h1⟩ ⟨i2, heq, h2⟩ hab
    have : i1 = i2 := by omega
    subst this; rw [h1] at h2; cases h2
  have h1 := hultrametric i j u hi hj hu hij hju hiu htij htju mij mju miu
    ⟨hmij_i, hmij_j, hmij_min⟩ ⟨hmju_j, hmju_u, hmju_min⟩ ⟨hmiu_i, hmiu_u, hmiu_min⟩
  have h2 := hultrametric j u v hj hu hv hju huv hjv htju htuv mju muv mjv
    ⟨hmju_j, hmju_u, hmju_min⟩ ⟨hmuv_u, hmuv_v, hmuv_min⟩ ⟨hmjv_j, hmjv_v, hmjv_min⟩
  have h3 := hultrametric i j v hi hj hv hij hjv hiv htij (htju.trans htuv) mij mjv miv
    ⟨hmij_i, hmij_j, hmij_min⟩ ⟨hmjv_j, hmjv_v, hmjv_min⟩ ⟨hmiv_i, hmiv_v, hmiv_min⟩
  have hmij_eq_mju : mij = mju := by
    rcases h1 with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨heq, _⟩
    · exact absurd heq.symm (hne_op mju miu ⟨idx_ju, hmju_eq, hop_ju⟩ ⟨idx_iu, hmiu_eq, hop_iu⟩)
    · exact absurd heq.symm (hne_op mij miu ⟨idx_ij, hmij_eq, hop_ij⟩ ⟨idx_iu, hmiu_eq, hop_iu⟩)
    · exact heq
  have hmjv_lt_mju : mjv < mju := by
    rcases h2 with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, hlt⟩
    · exact absurd heq.symm (hne_op muv mjv ⟨idx_uv, hmuv_eq, hop_uv⟩ ⟨idx_jv, hmjv_eq, hop_jv⟩)
    · exact absurd heq.symm (hne_op mju mjv ⟨idx_ju, hmju_eq, hop_ju⟩ ⟨idx_jv, hmjv_eq, hop_jv⟩)
    · exact hlt
  have hmij_lt_mjv : mij < mjv := by
    rcases h3 with ⟨hlt, _⟩ | ⟨_, heq⟩ | ⟨heq, _⟩
    · exact hlt
    · exact absurd heq.symm (hne_op mij miv ⟨idx_ij, hmij_eq, hop_ij⟩ ⟨idx_iv, hmiv_eq, hop_iv⟩)
    · exact absurd heq (hne_op mij mjv ⟨idx_ij, hmij_eq, hop_ij⟩ ⟨idx_jv, hmjv_eq, hop_jv⟩)
  omega

end Forward

section Backward

def NoP4 {n : ℕ} (E : Fin n → Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  ¬ ∃ i j u v : Fin n, i ∈ S ∧ j ∈ S ∧ u ∈ S ∧ v ∈ S ∧
    [i,j,u,v].Nodup ∧
    E i j = true ∧ E j u = true ∧ E u v = true ∧
    E i u = false ∧ E i v = false ∧ E j v = false

lemma noP4_subset {n : ℕ} {E : Fin n → Fin n → Bool} {S T : Finset (Fin n)}
    (hsub : T ⊆ S) (h : NoP4 E S) : NoP4 E T := by
  rintro ⟨i, j, u, v, hi, hj, hu, hv, rest⟩
  exact h ⟨i, j, u, v, hsub hi, hsub hj, hsub hu, hsub hv, rest⟩

lemma noP4_compl {n : ℕ} {E : Fin n → Fin n → Bool}
    (hE_symm : ∀ i j, E i j = E j i) {S : Finset (Fin n)} (h : NoP4 E S) :
    NoP4 (fun a b => if a = b then false else !E a b) S := by
  rintro ⟨i, j, u, v, hi, hj, hu, hv, hnd, hij, hju, huv, hiu, hiv, hjv⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨hne_ij, hne_iu, hne_iv⟩, ⟨hne_ju, hne_jv⟩, ⟨hne_uv, _⟩⟩
  simp only [hne_ij, hne_ju, hne_uv, hne_iu, hne_iv, hne_jv, ↓reduceIte,
    Bool.not_eq_true', Bool.not_eq_false'] at hij hju huv hiu hiv hjv
  apply h
  refine ⟨u, i, v, j, hu, hi, hv, hj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Ne.symm hne_iu, hne_uv, Ne.symm hne_ju, hne_iv, hne_ij, Ne.symm hne_jv]
  · rw [hE_symm]; exact hiu
  · exact hiv
  · rw [hE_symm]; exact hjv
  · exact huv
  · rw [hE_symm]; exact hju
  · exact hij

lemma seinsche_step_true {n : ℕ} (E : Fin n → Fin n → Bool)
    (hE_symm : ∀ i j, E i j = E j i)
    (S A B : Finset (Fin n)) (x : Fin n)
    (hP4 : NoP4 E S)
    (hxS : x ∈ S) (hxA : x ∉ A) (hxB : x ∉ B)
    (hAB_disj : Disjoint A B) (hAB_union : A ∪ B = S.erase x)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hAB_true : ∀ a ∈ A, ∀ b ∈ B, E a b = true) :
    ∃ S1 S2 : Finset (Fin n), S1.Nonempty ∧ S2.Nonempty ∧ Disjoint S1 S2 ∧ S1 ∪ S2 = S ∧
      ∃ op : Bool, ∀ a ∈ S1, ∀ b ∈ S2, E a b = op := by
  let A1 := A.filter (fun a => E x a = true)
  let A0 := A.filter (fun a => E x a = false)
  let B1 := B.filter (fun b => E x b = true)
  let B0 := B.filter (fun b => E x b = false)
  have hA_sub : A ⊆ S := fun a ha => Finset.mem_of_mem_erase (hAB_union ▸ Finset.mem_union_left B ha)
  have hB_sub : B ⊆ S := fun b hb => Finset.mem_of_mem_erase (hAB_union ▸ Finset.mem_union_right A hb)
  by_cases h1 : A1 = ∅ ∧ B1 = ∅
  · refine ⟨{x}, S.erase x, Finset.singleton_nonempty x, ?_, Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x S),
      Finset.insert_erase hxS, false, ?_⟩
    · rw [← hAB_union]; exact hA_ne.mono Finset.subset_union_left
    · intro a ha b hb
      rw [Finset.mem_singleton.mp ha]
      rw [← hAB_union, Finset.mem_union] at hb
      rcases hb with hbA | hbB
      · cases h : E x b with
        | false => rfl
        | true =>
          have : b ∈ A1 := Finset.mem_filter.mpr ⟨hbA, h⟩
          rw [h1.1] at this; exact absurd this (Finset.notMem_empty _)
      · cases h : E x b with
        | false => rfl
        | true =>
          have : b ∈ B1 := Finset.mem_filter.mpr ⟨hbB, h⟩
          rw [h1.2] at this; exact absurd this (Finset.notMem_empty _)
  · by_cases hA0 : A0 = ∅
    · refine ⟨A, insert x B, hA_ne, Finset.insert_nonempty x B, ?_, ?_, true, ?_⟩
      · exact Finset.disjoint_insert_right.mpr ⟨hxA, hAB_disj⟩
      · rw [Finset.union_insert, hAB_union, Finset.insert_erase hxS]
      · intro a ha b hb
        rcases Finset.mem_insert.mp hb with hbx | hbB
        · rw [hbx, hE_symm]
          cases h : E x a with
          | true => rfl
          | false =>
            have : a ∈ A0 := Finset.mem_filter.mpr ⟨ha, h⟩
            rw [hA0] at this; exact absurd this (Finset.notMem_empty _)
        · exact hAB_true a ha b hbB
    · by_cases hB0 : B0 = ∅
      · refine ⟨B, insert x A, hB_ne, Finset.insert_nonempty x A, ?_, ?_, true, ?_⟩
        · exact Finset.disjoint_insert_right.mpr ⟨hxB, hAB_disj.symm⟩
        · rw [Finset.union_insert, Finset.union_comm, hAB_union, Finset.insert_erase hxS]
        · intro b hb a ha
          rcases Finset.mem_insert.mp ha with hax | haA
          · rw [hax, hE_symm]
            cases h : E x b with
            | true => rfl
            | false =>
              have : b ∈ B0 := Finset.mem_filter.mpr ⟨hb, h⟩
              rw [hB0] at this; exact absurd this (Finset.notMem_empty _)
          · rw [hE_symm]; exact hAB_true a haA b hb
      · obtain ⟨a0_wit, ha0_wit⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
        obtain ⟨b0_wit, hb0_wit⟩ := Finset.nonempty_iff_ne_empty.mpr hB0
        have ha0_A : a0_wit ∈ A := (Finset.mem_filter.mp ha0_wit).1
        have ha0_F : E x a0_wit = false := (Finset.mem_filter.mp ha0_wit).2
        have hb0_B : b0_wit ∈ B := (Finset.mem_filter.mp hb0_wit).1
        have hb0_F : E x b0_wit = false := (Finset.mem_filter.mp hb0_wit).2
        refine ⟨A1 ∪ B1, insert x (A0 ∪ B0), ?_, Finset.insert_nonempty _ _, ?_, ?_, true, ?_⟩
        · rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          apply h1
          exact ⟨Finset.union_eq_empty.mp hempty |>.1, Finset.union_eq_empty.mp hempty |>.2⟩
        · rw [Finset.disjoint_insert_right]
          refine ⟨?_, ?_⟩
          · intro hx1
            rcases Finset.mem_union.mp hx1 with hA1 | hB1
            · exact hxA (Finset.mem_filter.mp hA1).1
            · exact hxB (Finset.mem_filter.mp hB1).1
          · rw [Finset.disjoint_left]
            intro y hy1 hy0
            rcases Finset.mem_union.mp hy1 with hA1 | hB1 <;>
            rcases Finset.mem_union.mp hy0 with hA0' | hB0'
            · have := (Finset.mem_filter.mp hA1).2; have := (Finset.mem_filter.mp hA0').2; simp_all
            · exact Finset.disjoint_left.mp hAB_disj (Finset.mem_filter.mp hA1).1 (Finset.mem_filter.mp hB0').1
            · exact Finset.disjoint_left.mp hAB_disj (Finset.mem_filter.mp hA0').1 (Finset.mem_filter.mp hB1).1
            · have := (Finset.mem_filter.mp hB1).2; have := (Finset.mem_filter.mp hB0').2; simp_all
        · ext y
          constructor
          · intro hy
            rcases Finset.mem_union.mp hy with h1' | h2'
            · rcases Finset.mem_union.mp h1' with hA1 | hB1
              · exact hA_sub (Finset.mem_filter.mp hA1).1
              · exact hB_sub (Finset.mem_filter.mp hB1).1
            · rcases Finset.mem_insert.mp h2' with rfl | h0'
              · exact hxS
              · rcases Finset.mem_union.mp h0' with hA0' | hB0'
                · exact hA_sub (Finset.mem_filter.mp hA0').1
                · exact hB_sub (Finset.mem_filter.mp hB0').1
          · intro hyS
            by_cases hyx : y = x
            · subst hyx; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
            · have hy_er : y ∈ A ∪ B := hAB_union.symm ▸ Finset.mem_erase.mpr ⟨hyx, hyS⟩
              rcases Finset.mem_union.mp hy_er with hyA | hyB
              · cases h : E x y with
                | true => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyA, h⟩))
                | false => exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyA, h⟩)))
              · cases h : E x y with
                | true => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyB, h⟩))
                | false => exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyB, h⟩)))
        · intro u hu v hv
          rcases Finset.mem_union.mp hu with huA1 | huB1
          · have huA := (Finset.mem_filter.mp huA1).1
            have huT := (Finset.mem_filter.mp huA1).2
            rcases Finset.mem_insert.mp hv with rfl | hv0
            · rw [hE_symm]; exact huT
            · rcases Finset.mem_union.mp hv0 with hvA0 | hvB0
              · have hvA := (Finset.mem_filter.mp hvA0).1
                have hvF := (Finset.mem_filter.mp hvA0).2
                cases huv : E u v with
                | true => rfl
                | false =>
                  exfalso
                  apply hP4
                  have hx_ne_u : x ≠ u := fun h => hxA (h ▸ huA)
                  have hx_ne_b : x ≠ b0_wit := fun h => hxB (h ▸ hb0_B)
                  have hx_ne_v : x ≠ v := fun h => hxA (h ▸ hvA)
                  have hu_ne_b : u ≠ b0_wit := fun h => Finset.disjoint_left.mp hAB_disj huA (h ▸ hb0_B)
                  have hu_ne_v : u ≠ v := fun h => by subst h; rw [huT] at hvF; cases hvF
                  have hb_ne_v : b0_wit ≠ v := fun h => Finset.disjoint_left.mp hAB_disj hvA (h ▸ hb0_B)
                  refine ⟨x, u, b0_wit, v, hxS, hA_sub huA, hB_sub hb0_B, hA_sub hvA, ?_,
                    huT, hAB_true u huA b0_wit hb0_B, (hE_symm b0_wit v ▸ hAB_true v hvA b0_wit hb0_B),
                    hb0_F, hvF, huv⟩
                  simp [hx_ne_u, hx_ne_b, hx_ne_v, hu_ne_b, hu_ne_v, hb_ne_v]
              · exact hAB_true u huA v (Finset.mem_filter.mp hvB0).1
          · have huB := (Finset.mem_filter.mp huB1).1
            have huT := (Finset.mem_filter.mp huB1).2
            rcases Finset.mem_insert.mp hv with rfl | hv0
            · rw [hE_symm]; exact huT
            · rcases Finset.mem_union.mp hv0 with hvA0 | hvB0
              · rw [hE_symm]; exact hAB_true v (Finset.mem_filter.mp hvA0).1 u huB
              · have hvB := (Finset.mem_filter.mp hvB0).1
                have hvF := (Finset.mem_filter.mp hvB0).2
                cases huv : E u v with
                | true => rfl
                | false =>
                  exfalso
                  apply hP4
                  have hx_ne_u : x ≠ u := fun h => hxB (h ▸ huB)
                  have hx_ne_a : x ≠ a0_wit := fun h => hxA (h ▸ ha0_A)
                  have hx_ne_v : x ≠ v := fun h => hxB (h ▸ hvB)
                  have hu_ne_a : u ≠ a0_wit := fun h => Finset.disjoint_left.mp hAB_disj ha0_A (h ▸ huB)
                  have hu_ne_v : u ≠ v := fun h => by subst h; rw [huT] at hvF; cases hvF
                  have ha_ne_v : a0_wit ≠ v := fun h => Finset.disjoint_left.mp hAB_disj ha0_A (h ▸ hvB)
                  refine ⟨x, u, a0_wit, v, hxS, hB_sub huB, hA_sub ha0_A, hB_sub hvB, ?_,
                    huT, (hE_symm u a0_wit ▸ hAB_true a0_wit ha0_A u huB), hAB_true a0_wit ha0_A v hvB,
                    ha0_F, hvF, huv⟩
                  simp [hx_ne_u, hx_ne_a, hx_ne_v, hu_ne_a, hu_ne_v, ha_ne_v]

lemma seinsche_split {n : ℕ} (E : Fin n → Fin n → Bool)
    (hE_symm : ∀ i j, E i j = E j i) :
    ∀ k : ℕ, ∀ S : Finset (Fin n), S.card = k → 2 ≤ k → NoP4 E S →
      ∃ S1 S2 : Finset (Fin n), S1.Nonempty ∧ S2.Nonempty ∧ Disjoint S1 S2 ∧ S1 ∪ S2 = S ∧
        ∃ op : Bool, ∀ a ∈ S1, ∀ b ∈ S2, E a b = op := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro S hcard hk2 hP4
    by_cases hk2_eq : k = 1
    · subst hk2_eq
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      refine ⟨{a}, {b}, Finset.singleton_nonempty a, Finset.singleton_nonempty b,
        Finset.disjoint_singleton.mpr hab, rfl, E a b, ?_⟩
      intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    · have hk_ge2 : 2 ≤ k := by omega
      obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hcard' : (S.erase x).card = k := by
        rw [Finset.card_erase_of_mem hxS, hcard]; simp
      have hP4' : NoP4 E (S.erase x) := noP4_subset (Finset.erase_subset x S) hP4
      obtain ⟨A, B, hA_ne, hB_ne, hAB_disj, hAB_union, op, hAB_op⟩ := ih (S.erase x) hcard' hk_ge2 hP4'
      have hxA : x ∉ A := fun h => (Finset.notMem_erase x S) (hAB_union ▸ Finset.mem_union_left B h)
      have hxB : x ∉ B := fun h => (Finset.notMem_erase x S) (hAB_union ▸ Finset.mem_union_right A h)
      cases op with
      | true =>
        exact seinsche_step_true E hE_symm S A B x hP4 hxS hxA hxB hAB_disj hAB_union hA_ne hB_ne hAB_op
      | false =>
        let E' : Fin n → Fin n → Bool := fun a b => if a = b then false else !E a b
        have hE'_symm : ∀ a b, E' a b = E' b a := by
          intro a b; simp only [E']
          by_cases h : a = b
          · subst h; simp
          · simp [h, Ne.symm h, hE_symm]
        have hAB_true' : ∀ a ∈ A, ∀ b ∈ B, E' a b = true := by
          intro a ha b hb
          have hne : a ≠ b := fun h => Finset.disjoint_left.mp hAB_disj ha (h ▸ hb)
          simp [E', hne, hAB_op a ha b hb]
        obtain ⟨S1, S2, h1, h2, hdisj, hunion, op', hop'⟩ :=
          seinsche_step_true E' hE'_symm S A B x (noP4_compl hE_symm hP4) hxS hxA hxB hAB_disj hAB_union hA_ne hB_ne hAB_true'
        refine ⟨S1, S2, h1, h2, hdisj, hunion, !op', ?_⟩
        intro a ha b hb
        have hne : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
        have := hop' a ha b hb
        simp only [E', if_neg hne] at this
        cases h : E a b <;> cases op' <;> simp_all

inductive Cotree (n : ℕ) where
  | leaf (u : Fin n)
  | node (isAnd : Bool) (l r : Cotree n)

def Cotree.verts {n : ℕ} : Cotree n → Finset (Fin n)
  | .leaf u => {u}
  | .node _ l r => l.verts ∪ r.verts

def Cotree.Valid {n : ℕ} (E : Fin n → Fin n → Bool) : Cotree n → Prop
  | .leaf _ => True
  | .node isAnd l r =>
    l.Valid E ∧ r.Valid E ∧ Disjoint l.verts r.verts ∧
    ∀ a ∈ l.verts, ∀ b ∈ r.verts, E a b = isAnd

lemma exists_cotree {n : ℕ} (E : Fin n → Fin n → Bool) (hE_symm : ∀ i j, E i j = E j i) :
    ∀ k : ℕ, ∀ S : Finset (Fin n), S.card = k → S.Nonempty → NoP4 E S →
      ∃ T : Cotree n, T.verts = S ∧ T.Valid E := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hcard hne hP4
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨.leaf u, rfl, trivial⟩
    · have hk2 : 2 ≤ k := by
        have := Finset.card_pos.mpr hne; omega
      obtain ⟨S1, S2, h1, h2, hdisj, hunion, op, hop⟩ := seinsche_split E hE_symm k S hcard hk2 hP4
      have hcard_sum : S1.card + S2.card = k := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
      have h1lt : S1.card < k := by have := Finset.card_pos.mpr h2; omega
      have h2lt : S2.card < k := by have := Finset.card_pos.mpr h1; omega
      have hsub1 : S1 ⊆ S := hunion ▸ Finset.subset_union_left
      have hsub2 : S2 ⊆ S := hunion ▸ Finset.subset_union_right
      obtain ⟨T1, hv1, hval1⟩ := ih S1.card h1lt S1 rfl h1 (noP4_subset hsub1 hP4)
      obtain ⟨T2, hv2, hval2⟩ := ih S2.card h2lt S2 rfl h2 (noP4_subset hsub2 hP4)
      refine ⟨.node op T1 T2, ?_, hval1, hval2, ?_, ?_⟩
      · simp [Cotree.verts, hv1, hv2, hunion]
      · rw [hv1, hv2]; exact hdisj
      · rw [hv1, hv2]; exact hop

def Cotree.leafQuery {n : ℕ} (T : Cotree n) (i j : Fin n) (fb : Bool) (u : Fin n) : Bool × Bool :=
  match T with
  | .leaf v =>
    if i = v ∨ j = v then (false, true) else (fb, fb)
  | .node isAnd l r =>
    let inL := decide (i ∈ l.verts ∨ j ∈ l.verts)
    let inR := decide (i ∈ r.verts ∨ j ∈ r.verts)
    if u ∈ l.verts then
      if inL then l.leafQuery i j fb u
      else if inR then l.leafQuery i j isAnd u
      else l.leafQuery i j fb u
    else
      if inR then r.leafQuery i j fb u
      else if inL then r.leafQuery i j isAnd u
      else r.leafQuery i j fb u

def Cotree.eval {n : ℕ} (T : Cotree n) (x : Fin n → Bool) (q : Fin n → Bool × Bool) : Bool :=
  match T with
  | .leaf u => (x u || (q u).1) && (q u).2
  | .node isAnd l r =>
    if isAnd then l.eval x q && r.eval x q else l.eval x q || r.eval x q

lemma cotree_eval_congr {n : ℕ} (T : Cotree n) (x : Fin n → Bool) (q1 q2 : Fin n → Bool × Bool)
    (h : ∀ u ∈ T.verts, q1 u = q2 u) : T.eval x q1 = T.eval x q2 := by
  induction T with
  | leaf u =>
    simp [Cotree.eval, h u (by simp [Cotree.verts])]
  | node isAnd l r ihl ihr =>
    simp only [Cotree.eval]
    rw [ihl (fun u hu => h u (Finset.mem_union_left _ hu)),
        ihr (fun u hu => h u (Finset.mem_union_right _ hu))]

lemma cotree_eval_const {n : ℕ} (T : Cotree n) (x : Fin n → Bool) (fb : Bool)
    (q : Fin n → Bool × Bool) (hq : ∀ u ∈ T.verts, q u = (fb, fb)) :
    T.eval x q = fb := by
  induction T with
  | leaf u =>
    simp only [Cotree.eval, hq u (by simp [Cotree.verts])]
    cases fb <;> cases x u <;> rfl
  | node isAnd l r ihl ihr =>
    simp only [Cotree.eval, ihl (fun u hu => hq u (Finset.mem_union_left _ hu)),
      ihr (fun u hu => hq u (Finset.mem_union_right _ hu))]
    cases isAnd <;> cases fb <;> rfl

lemma cotree_leafQuery_disj {n : ℕ} (T : Cotree n) (i j : Fin n) (fb : Bool)
    (hi : i ∉ T.verts) (hj : j ∉ T.verts) :
    ∀ u ∈ T.verts, T.leafQuery i j fb u = (fb, fb) := by
  induction T generalizing fb with
  | leaf v =>
    intro u hu
    simp only [Cotree.verts, Finset.mem_singleton] at hi hj hu
    subst hu
    simp [Cotree.leafQuery, hi, hj]
  | node isAnd l r ihl ihr =>
    intro u hu
    have hil : i ∉ l.verts := fun h => hi (Finset.mem_union_left _ h)
    have hjl : j ∉ l.verts := fun h => hj (Finset.mem_union_left _ h)
    have hir : i ∉ r.verts := fun h => hi (Finset.mem_union_right _ h)
    have hjr : j ∉ r.verts := fun h => hj (Finset.mem_union_right _ h)
    simp only [Cotree.leafQuery, hil, hjl, hir, hjr, or_self, decide_false, Bool.false_eq_true, ↓reduceIte]
    rcases Finset.mem_union.mp hu with hul | hur
    · simp [hul, ihl fb hil hjl u hul]
    · by_cases hul : u ∈ l.verts
      · simp [hul, ihl fb hil hjl u hul]
      · simp [hul, ihr fb hir hjr u hur]

lemma cotree_eval_spec {n : ℕ} (E : Fin n → Fin n → Bool) (hE_irref : ∀ i, E i i = false)
    (hE_symm : ∀ i j, E i j = E j i) (T : Cotree n) (hval : T.Valid E)
    (x : Fin n → Bool) (i j : Fin n) (fb : Bool) :
    T.eval x (T.leafQuery i j fb) =
      if i ∈ T.verts ∧ j ∈ T.verts then (if E i j then x i && x j else x i || x j)
      else if i ∈ T.verts then x i
      else if j ∈ T.verts then x j
      else fb := by
  induction T generalizing fb with
  | leaf v =>
    simp only [Cotree.verts, Finset.mem_singleton, Cotree.eval, Cotree.leafQuery]
    by_cases hi : i = v <;> by_cases hj : j = v
    · subst hi; subst hj; simp [hE_irref]
    · subst hi; simp [hj]
    · subst hj; simp [hi]
    · simp only [hi, hj, or_self, ↓reduceIte, and_self]
      cases fb <;> cases x v <;> rfl
  | node isAnd l r ihl ihr =>
    rcases hval with ⟨hvl, hvr, hdisj, hcross⟩
    have hl_eq : l.eval x ((Cotree.node isAnd l r).leafQuery i j fb) =
        if i ∈ l.verts ∨ j ∈ l.verts then l.eval x (l.leafQuery i j fb)
        else if i ∈ r.verts ∨ j ∈ r.verts then l.eval x (l.leafQuery i j isAnd)
        else l.eval x (l.leafQuery i j fb) := by
      split_ifs with hL hR
      · apply cotree_eval_congr; intro u hu; simp [Cotree.leafQuery, hu, hL]
      · apply cotree_eval_congr; intro u hu; simp [Cotree.leafQuery, hu, hL, hR]
      · apply cotree_eval_congr; intro u hu; simp [Cotree.leafQuery, hu, hL, hR]
    have hr_eq : r.eval x ((Cotree.node isAnd l r).leafQuery i j fb) =
        if i ∈ r.verts ∨ j ∈ r.verts then r.eval x (r.leafQuery i j fb)
        else if i ∈ l.verts ∨ j ∈ l.verts then r.eval x (r.leafQuery i j isAnd)
        else r.eval x (r.leafQuery i j fb) := by
      split_ifs with hR hL
      · apply cotree_eval_congr; intro u hu
        have hnotl : u ∉ l.verts := Finset.disjoint_right.mp hdisj hu
        simp [Cotree.leafQuery, hnotl, hR]
      · apply cotree_eval_congr; intro u hu
        have hnotl : u ∉ l.verts := Finset.disjoint_right.mp hdisj hu
        simp [Cotree.leafQuery, hnotl, hR, hL]
      · apply cotree_eval_congr; intro u hu
        have hnotl : u ∉ l.verts := Finset.disjoint_right.mp hdisj hu
        simp [Cotree.leafQuery, hnotl, hR, hL]
    simp only [Cotree.eval, hl_eq, hr_eq, Cotree.verts, Finset.mem_union]
    by_cases hil : i ∈ l.verts <;> by_cases hjl : j ∈ l.verts <;>
    by_cases hir : i ∈ r.verts <;> by_cases hjr : j ∈ r.verts
    all_goals try exact absurd hir (Finset.disjoint_left.mp hdisj hil)
    all_goals try exact absurd hjr (Finset.disjoint_left.mp hdisj hjl)
    ·
      simp only [hil, hjl, hir, hjr, or_self, or_true, true_or, ↓reduceIte, and_self]
      rw [ihl hvl fb, ihr hvr isAnd]
      simp only [hil, hjl, hir, hjr, and_self, ↓reduceIte]
      cases isAnd <;> simp
    ·
      simp only [hil, hjl, hir, hjr, or_false, false_or, true_or, or_true, ↓reduceIte, and_self]
      rw [ihl hvl fb, ihr hvr fb]
      simp only [hil, hjl, hir, hjr, and_false, false_and, ↓reduceIte]
      have hEij : E i j = isAnd := hcross i hil j hjr
      rw [hEij]
    ·
      simp only [hil, hjl, hir, hjr, or_false, true_or, ↓reduceIte, and_false]
      rw [ihl hvl fb, ihr hvr isAnd]
      simp only [hil, hjl, hir, hjr, and_false, ↓reduceIte]
      cases isAnd <;> simp
    ·
      simp only [hil, hjl, hir, hjr, or_false, false_or, true_or, or_true, ↓reduceIte, and_self]
      rw [ihl hvl fb, ihr hvr fb]
      simp only [hil, hjl, hir, hjr, and_false, false_and, ↓reduceIte]
      have hEij : E i j = isAnd := by rw [hE_symm]; exact hcross j hjl i hir
      rw [hEij]
      cases isAnd <;> simp [Bool.and_comm, Bool.or_comm]
    ·
      simp only [hil, hjl, hir, hjr, or_false, false_or, ↓reduceIte, false_and]
      rw [ihl hvl fb, ihr hvr isAnd]
      simp only [hil, hjl, hir, hjr, false_and, ↓reduceIte]
      cases isAnd <;> simp
    ·
      simp only [hil, hjl, hir, hjr, or_self, false_or, ↓reduceIte, and_self]
      rw [ihl hvl isAnd, ihr hvr fb]
      simp only [hil, hjl, hir, hjr, and_self, ↓reduceIte]
      cases isAnd <;> simp
    ·
      simp only [hil, hjl, hir, hjr, or_self, false_or, ↓reduceIte, and_false]
      rw [ihl hvl isAnd, ihr hvr fb]
      simp only [hil, hjl, hir, hjr, and_false, ↓reduceIte]
      cases isAnd <;> simp
    ·
      simp only [hil, hjl, hir, hjr, or_self, false_or, ↓reduceIte, false_and]
      rw [ihl hvl isAnd, ihr hvr fb]
      simp only [hil, hjl, hir, hjr, false_and, ↓reduceIte]
      cases isAnd <;> simp
    ·
      simp only [hil, hjl, hir, hjr, or_self, ↓reduceIte, and_self]
      rw [ihl hvl fb, ihr hvr fb]
      simp only [hil, hjl, hir, hjr, and_self, ↓reduceIte]
      cases isAnd <;> cases fb <;> rfl

def compileCotree (n : ℕ) : Cotree n → ℕ → List Gate × ℕ
  | .leaf u, base =>
    let gOr : Gate := ⟨GateOp.or, [u.val, n + 2 * u.val]⟩
    let gAnd : Gate := ⟨GateOp.and, [5 * n + base, n + 2 * u.val + 1]⟩
    ([gOr, gAnd], 5 * n + base + 1)
  | .node isAnd l r, base =>
    let (gl, wl) := compileCotree n l base
    let (gr, wr) := compileCotree n r (base + gl.length)
    let gTop : Gate := ⟨if isAnd then GateOp.and else GateOp.or, [wl, wr]⟩
    (gl ++ gr ++ [gTop], 5 * n + base + gl.length + gr.length)

lemma compileCotree_props (n : ℕ) (E : Fin n → Fin n → Bool) (T : Cotree n) (hval : T.Valid E) (base : ℕ) :
    let (gs, outW) := compileCotree n T base
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
    (∀ j < gs.length, ∀ w ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, w < 5 * n + base + j) ∧
    (5 * n + base ≤ outW ∧ outW = 5 * n + base + gs.length - 1 ∧ 0 < gs.length) ∧
    (∀ k, k < n → (gs.flatMap (·.inputs)).count k =
      if hk : k < n then (if (⟨k, hk⟩ : Fin n) ∈ T.verts then 1 else 0) else 0) ∧
    (∀ j : ℕ, (gs.flatMap (·.inputs)).count (5 * n + j) =
      if base ≤ j ∧ j < base + gs.length - 1 then 1 else 0) := by
  induction T generalizing base with
  | leaf u =>
    simp only [compileCotree, Cotree.verts, Finset.mem_singleton]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp
    · intro j hj w hw
      have h01 : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases h01 with rfl | rfl
      · simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> omega
      · simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> omega
    · simp
    · intro k hk
      simp only [dif_pos hk, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, count_cons_eq, List.count_nil]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    · intro j
      have := u.isLt
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, count_cons_eq, List.count_nil, List.length_cons, List.length_nil]
      simp only [show u.val ≠ 5 * n + j by omega, show n + 2 * u.val ≠ 5 * n + j by omega,
        show n + 2 * u.val + 1 ≠ 5 * n + j by omega, ↓reduceIte, Nat.add_zero, Nat.zero_add]
      by_cases hjb : j = base
      · subst hjb; simp
      · simp only [show 5 * n + base ≠ 5 * n + j by omega,
          show ¬ (base ≤ j ∧ j < base + (0 + 1 + 1) - 1) by omega, ↓reduceIte]
  | node isAnd l r ihl ihr =>
    rcases hval with ⟨hvl, hvr, hdisj, _⟩
    obtain ⟨hl_op, hl_rb, ⟨hl_ge, hl_out, hl_pos⟩, hl_k, hl_j⟩ := ihl hvl base
    set gl := (compileCotree n l base).1
    set wl := (compileCotree n l base).2
    obtain ⟨hr_op, hr_rb, ⟨hr_ge, hr_out, hr_pos⟩, hr_k, hr_j⟩ := ihr hvr (base + gl.length)
    set gr := (compileCotree n r (base + gl.length)).1
    set wr := (compileCotree n r (base + gl.length)).2
    have hwl_eq : wl = 5 * n + base + gl.length - 1 := hl_out
    have hwr_eq : wr = 5 * n + (base + gl.length) + gr.length - 1 := hr_out
    let gTop : Gate := ⟨if isAnd then GateOp.and else GateOp.or, [wl, wr]⟩
    change (∀ g ∈ gl ++ gr ++ [gTop], (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
      (∀ j < (gl ++ gr ++ [gTop]).length, ∀ w ∈ ((gl ++ gr ++ [gTop]).getD j ⟨GateOp.or, []⟩).inputs, w < 5 * n + base + j) ∧
      (5 * n + base ≤ 5 * n + base + gl.length + gr.length ∧
       5 * n + base + gl.length + gr.length = 5 * n + base + (gl ++ gr ++ [gTop]).length - 1 ∧
       0 < (gl ++ gr ++ [gTop]).length) ∧
      (∀ k, k < n → ((gl ++ gr ++ [gTop]).flatMap (·.inputs)).count k =
        if hk : k < n then (if (⟨k, hk⟩ : Fin n) ∈ l.verts ∪ r.verts then 1 else 0) else 0) ∧
      (∀ j : ℕ, ((gl ++ gr ++ [gTop]).flatMap (·.inputs)).count (5 * n + j) =
        if base ≤ j ∧ j < base + (gl ++ gr ++ [gTop]).length - 1 then 1 else 0)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with (hg | hg) | rfl
      · exact hl_op g hg
      · exact hr_op g hg
      · cases isAnd <;> simp [gTop]
    · intro j hj w hw
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hj1 : j < gl.length
      · rw [getD_append_left _ _ _ _ (by simp; omega), getD_append_left _ _ _ _ hj1] at hw
        exact hl_rb j hj1 w hw
      · by_cases hj2 : j < gl.length + gr.length
        · rw [getD_append_left _ _ _ _ (by simp; omega), getD_append_right _ _ _ _ (by omega)] at hw
          have := hr_rb (j - gl.length) (by omega) w hw
          omega
        · have hjeq : j = gl.length + gr.length := by omega
          subst hjeq
          rw [getD_append_right _ _ _ _ (by simp)] at hw
          simp only [List.length_append, Nat.sub_self, List.getD_cons_zero, gTop,
            List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> omega
    · simp; omega
    · intro k hk
      simp only [dif_pos hk, List.flatMap_append, List.count_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, gTop, count_cons_eq, List.count_nil, Finset.mem_union]
      rw [hl_k k hk, hr_k k hk]
      simp only [dif_pos hk, show wl ≠ k by omega, show wr ≠ k by omega, ↓reduceIte, Nat.add_zero]
      by_cases h1 : (⟨k, hk⟩ : Fin n) ∈ l.verts <;> by_cases h2 : (⟨k, hk⟩ : Fin n) ∈ r.verts
      · exact absurd h2 (Finset.disjoint_left.mp hdisj h1)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · intro j
      simp only [List.flatMap_append, List.count_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append, List.length_singleton, gTop,
        count_cons_eq, List.count_nil]
      rw [hl_j j, hr_j j]
      split_ifs <;> omega

lemma compileCotree_eval (n : ℕ) (T : Cotree n) (base : ℕ)
    (x : Fin n → Bool) (q : Fin n → Bool × Bool)
    (C : Circuit) (inp : List Bool) (hinp : inp.length = 5 * n)
    (hRB : ReadsBack (5 * n) C)
    (hdata : ∀ u : Fin n, inp.getD u.val false = x u)
    (hqOr : ∀ u : Fin n, u ∈ T.verts → inp.getD (n + 2 * u.val) false = (q u).1)
    (hqAnd : ∀ u : Fin n, u ∈ T.verts → inp.getD (n + 2 * u.val + 1) false = (q u).2)
    (hslice : base + (compileCotree n T base).1.length ≤ C.gates.length ∧
      ∀ j < (compileCotree n T base).1.length,
        gateAt C (base + j) = (compileCotree n T base).1.getD j ⟨GateOp.or, []⟩) :
    (C.wires inp).getD (compileCotree n T base).2 false = T.eval x q := by
  induction T generalizing base with
  | leaf u =>
    have := u.isLt
    rcases hslice with ⟨hlen, hgates⟩
    simp only [compileCotree, List.length_cons, List.length_nil] at hlen hgates ⊢
    have h0 : gateAt C base = ⟨GateOp.or, [u.val, n + 2 * u.val]⟩ := by
      have := hgates 0 (by omega); simpa using this
    have h1 : gateAt C (base + 1) = ⟨GateOp.and, [5 * n + base, n + 2 * u.val + 1]⟩ := by
      have := hgates 1 (by omega); simpa using this
    have hw0 := wires_getD_gate C inp (hinp.symm ▸ hRB) base (by omega)
    have hw1 := wires_getD_gate C inp (hinp.symm ▸ hRB) (base + 1) (by omega)
    rw [hinp] at hw0 hw1
    rw [show 5 * n + base + 1 = 5 * n + (base + 1) by omega, hw1, h1]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [hw0, h0]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
    rw [wires_getD_input C inp u.val (by omega),
        wires_getD_input C inp (n + 2 * u.val) (by omega),
        wires_getD_input C inp (n + 2 * u.val + 1) (by omega),
        hdata u, hqOr u (by simp [Cotree.verts]), hqAnd u (by simp [Cotree.verts])]
    rfl
  | node isAnd l r ihl ihr =>
    set gl := (compileCotree n l base).1
    set wl := (compileCotree n l base).2
    set gr := (compileCotree n r (base + gl.length)).1
    set wr := (compileCotree n r (base + gl.length)).2
    have hgl_eq : (compileCotree n l base).1 = gl := rfl
    have hgr_eq : (compileCotree n r (base + gl.length)).1 = gr := rfl
    let gTop : Gate := ⟨if isAnd then GateOp.and else GateOp.or, [wl, wr]⟩
    have hcc1 : (compileCotree n (.node isAnd l r) base).1 = gl ++ gr ++ [gTop] := rfl
    have hcc2 : (compileCotree n (.node isAnd l r) base).2 = 5 * n + base + gl.length + gr.length := rfl
    rcases hslice with ⟨hlen, hgates⟩
    rw [hcc1] at hlen hgates
    rw [hcc2]
    have hlen' : base + gl.length + gr.length + 1 ≤ C.gates.length := by
      simp only [List.length_append, List.length_singleton] at hlen; omega
    have hL : (C.wires inp).getD wl false = l.eval x q := by
      apply ihl base (fun u hu => hqOr u (Finset.mem_union_left _ hu))
        (fun u hu => hqAnd u (Finset.mem_union_left _ hu))
      rw [hgl_eq]
      refine ⟨by omega, ?_⟩
      intro j hj
      have h1 := hgates j (by simp; omega)
      rw [h1, getD_append_left _ _ _ _ (by simp; omega), getD_append_left _ _ _ _ hj]
    have hR : (C.wires inp).getD wr false = r.eval x q := by
      apply ihr (base + gl.length) (fun u hu => hqOr u (Finset.mem_union_right _ hu))
        (fun u hu => hqAnd u (Finset.mem_union_right _ hu))
      rw [hgr_eq]
      refine ⟨by omega, ?_⟩
      intro j hj
      have h1 := hgates (gl.length + j) (by simp; omega)
      rw [show base + gl.length + j = base + (gl.length + j) by omega, h1,
        getD_append_left _ _ _ _ (by simp; omega), getD_append_right _ _ _ _ (by omega)]
      simp
    have htop_gate : gateAt C (base + gl.length + gr.length) = gTop := by
      have h1 := hgates (gl.length + gr.length) (by simp)
      rw [show base + gl.length + gr.length = base + (gl.length + gr.length) by omega, h1,
        getD_append_right _ _ _ _ (by simp)]
      simp
    have hwt := wires_getD_gate C inp (hinp.symm ▸ hRB) (base + gl.length + gr.length) (by omega)
    rw [hinp] at hwt
    rw [show 5 * n + base + gl.length + gr.length = 5 * n + (base + gl.length + gr.length) by omega,
        hwt, htop_gate]
    simp only [gTop, List.map_cons, List.map_nil, hL, hR, Cotree.eval]
    cases isAnd <;> simp [GateOp.eval]

inductive Item (n : ℕ) where
  | tree (T : Cotree n)
  | drop (u : Fin n)

def Item.verts {n : ℕ} : Item n → Finset (Fin n)
  | .tree T => T.verts
  | .drop u => {u}

def Item.Valid {n : ℕ} (E : Fin n → Fin n → Bool) : Item n → Prop
  | .tree T => T.Valid E
  | .drop _ => True

def compileItem (n : ℕ) : Item n → ℕ → List Gate × ℕ
  | .tree T, base => compileCotree n T base
  | .drop u, _ => ([], u.val)

def combineGates (n : ℕ) (base Z Y t : ℕ) : List Gate :=
  [ ⟨GateOp.and, [Y, 3 * n + 2 * t]⟩,
    ⟨GateOp.or,  [5 * n + base, Z]⟩,
    ⟨GateOp.or,  [Y, 3 * n + 2 * t + 1]⟩,
    ⟨GateOp.and, [5 * n + base + 1, 5 * n + base + 2]⟩ ]

lemma combine_eval_bool (Z Y a b : Bool) :
    (((Y && a) || Z) && (Y || b)) =
      match a, b with
      | true, true => Y || Z
      | false, false => Y && Z
      | true, false => Y
      | false, true => Z := by
  cases Z <;> cases Y <;> cases a <;> cases b <;> rfl

def combineStep (n : ℕ) (acc : List Gate × ℕ × Finset (Fin n) × ℕ) (it : Item n) :
    List Gate × ℕ × Finset (Fin n) × ℕ :=
  let (gs, Z, U, t) := acc
  let (gs_it, Y) := compileItem n it gs.length
  let b' := gs.length + gs_it.length
  let cg := combineGates n b' Z Y t
  (gs ++ gs_it ++ cg, 5 * n + b' + 3, U ∪ it.verts, t + 1)

def buildCircuit (n : ℕ) (first : Item n) (rest : List (Item n)) : List Gate × ℕ :=
  let (gs0, Z0) := compileItem n first 0
  let res := rest.foldl (combineStep n) (gs0, Z0, first.verts, 0)
  (res.1, res.2.1)

def combineQueryMode {n : ℕ} (E : Fin n → Fin n → Bool) (U V : Finset (Fin n)) (i j : Fin n) : Bool × Bool :=
  if i ∉ V ∧ j ∉ V then (false, true)
  else if (i ∈ U ∧ j ∈ V) ∨ (j ∈ U ∧ i ∈ V) then
    if E i j then (false, false) else (true, true)
  else (true, false)

lemma combine_four_excess (n b' t Y j : ℕ) (ht : t < n) (hY : Y < 5 * n + b')
    (hj : b' ≤ j ∧ j < b' + 4) :
    0 + 0 + (if Y = 5 * n + j then 2 else 0) +
    (if 3 * n + 2 * t = 5 * n + j then 1 else 0) +
    (if 3 * n + 2 * t + 1 = 5 * n + j then 1 else 0) +
    (if 5 * n + b' = 5 * n + j then 1 else 0) +
    (if 5 * n + b' + 1 = 5 * n + j then 1 else 0) +
    (if 5 * n + b' + 2 = 5 * n + j then 1 else 0) +
    (if 5 * n + b' + 3 = 5 * n + j then 1 else 0) - 1 = 0 := by
  have h1 : Y ≠ 5 * n + j := by omega
  have h2 : 3 * n + 2 * t ≠ 5 * n + j := by omega
  have h3 : 3 * n + 2 * t + 1 ≠ 5 * n + j := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  split_ifs <;> omega

lemma foldl_combine_invariants {n : ℕ} (E : Fin n → Fin n → Bool)
    (hE_irref : ∀ i, E i i = false) (hE_symm : ∀ i j, E i j = E j i) :
    ∀ (rest : List (Item n)) (gs : List Gate) (Z : ℕ) (U : Finset (Fin n)) (t : ℕ)
      (exG : ℕ) (exD : ℕ),
      (∀ it ∈ rest, it.Valid E) →
      (∀ it ∈ rest, Disjoint U it.verts) →
      rest.Pairwise (fun a b => Disjoint a.verts b.verts) →
      t + rest.length ≤ n →
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) →
      ReadsBack (5 * n) ⟨gs, Z⟩ →
      Z < 5 * n + gs.length →
      (∀ k < n, (gs.flatMap (·.inputs) ++ [Z]).count k ≥ if hk : k < n then (if (⟨k, hk⟩ : Fin n) ∈ U then 1 else 0) else 0) →
      ((gs.flatMap (·.inputs) ++ [Z]).filter (fun w => w < n)).length = U.card + exD →
      (∀ u : Fin n, u ∉ U → (gs.flatMap (·.inputs) ++ [Z]).count u.val = 0) →
      (∑ j ∈ Finset.range gs.length, ((gs.flatMap (·.inputs) ++ [Z]).count (5 * n + j) - 1)) = exG →
      (∀ j ≥ gs.length, (gs.flatMap (·.inputs) ++ [Z]).count (5 * n + j) = 0) →
      let res := rest.foldl (combineStep n) (gs, Z, U, t)
      let gs' := res.1
      let Z' := res.2.1
      let U' := res.2.2.1
      U' = U ∪ rest.foldr (fun it acc => it.verts ∪ acc) ∅ ∧
      (∀ g ∈ gs', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
      ReadsBack (5 * n) ⟨gs', Z'⟩ ∧
      Z' < 5 * n + gs'.length ∧
      ((gs'.flatMap (·.inputs) ++ [Z']).filter (fun w => w < n)).length =
        U'.card + exD + (rest.filter (fun it => match it with | .drop _ => true | .tree _ => false)).length ∧
      (∑ j ∈ Finset.range gs'.length, ((gs'.flatMap (·.inputs) ++ [Z']).count (5 * n + j) - 1)) =
        exG + (rest.filter (fun it => match it with | .tree _ => true | .drop _ => false)).length ∧
      gs.length ≤ gs'.length ∧
      (∀ j < gs.length, gs'.getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩) := by
  intro rest
  induction rest with
  | nil =>
    intro gs Z U t exG exD _ _ _ _ hAO hRB hZlt _ hData _ hGate _
    refine ⟨by simp, hAO, hRB, hZlt, by simpa using hData, by simpa using hGate, le_rfl, fun _ _ => rfl⟩
  | cons it rest ih =>
    intro gs Z U t exG exD hVal hDisjU hPW htn hAO hRB hZlt hDge hData hDzero hGate hGzero
    simp only [List.foldl_cons]
    have hit_val : it.Valid E := hVal it List.mem_cons_self
    have hit_disjU : Disjoint U it.verts := hDisjU it List.mem_cons_self
    have hrest_pw := List.pairwise_cons.mp hPW
    set p_it := compileItem n it gs.length
    set gs_it := p_it.1
    set Y := p_it.2
    set b' := gs.length + gs_it.length
    set cg := combineGates n b' Z Y t
    set gs1 := gs ++ gs_it ++ cg
    set Z1 := 5 * n + b' + 3
    set U1 := U ∪ it.verts
    have ht_lt_n : t < n := by simp at htn; omega
    have hcg_len : cg.length = 4 := rfl
    have hgs1_len : gs1.length = b' + 4 := by simp [gs1, b', hcg_len]; omega
    have hitem_props :
        (∀ g ∈ gs_it, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
        (∀ j < gs_it.length, ∀ w ∈ (gs_it.getD j ⟨GateOp.or, []⟩).inputs, w < 5 * n + gs.length + j) ∧
        Y < 5 * n + b' ∧
        (∀ k < n, (gs_it.flatMap (·.inputs)).count k =
          match it with
          | .tree T => if hk : k < n then (if (⟨k, hk⟩ : Fin n) ∈ T.verts then 1 else 0) else 0
          | .drop _ => 0) ∧
        (∀ j : ℕ, (gs_it.flatMap (·.inputs)).count (5 * n + j) =
          match it with
          | .tree _ => if gs.length ≤ j ∧ j < b' - 1 then 1 else 0
          | .drop _ => 0) ∧
        (match it with
         | .tree _ => Y = 5 * n + b' - 1 ∧ 0 < gs_it.length
         | .drop u => Y = u.val ∧ gs_it = []) := by
      cases it with
      | tree T =>
        obtain ⟨ho, hr, ⟨hge, hout, hpos⟩, hk, hj⟩ := compileCotree_props n E T hit_val gs.length
        have hY_def : Y = (compileCotree n T gs.length).2 := rfl
        have hgs_def : gs_it = (compileCotree n T gs.length).1 := rfl
        refine ⟨ho, hr, ?_, hk, hj, ?_, hpos⟩
        · change (compileCotree n T gs.length).2 < 5 * n + (gs.length + (compileCotree n T gs.length).1.length); omega
        · change (compileCotree n T gs.length).2 = 5 * n + (gs.length + (compileCotree n T gs.length).1.length) - 1; omega
      | drop u =>
        have := u.isLt
        refine ⟨by simp [gs_it, p_it, compileItem], by simp [gs_it, p_it, compileItem], ?_, ?_, ?_, rfl, rfl⟩
        · change u.val < 5 * n + (gs.length + 0); omega
        · intro k _; simp [gs_it, p_it, compileItem]
        · intro j; simp [gs_it, p_it, compileItem]
    obtain ⟨hit_op, hit_rb, hYlt, hit_k, hit_j, hit_Y⟩ := hitem_props
    have hAO1 : ∀ g ∈ gs1, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2 := by
      intro g hg
      simp only [gs1, List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · exact hAO g hg
      · exact hit_op g hg
      · simp only [cg, combineGates, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> simp
    have hRB1 : ReadsBack (5 * n) ⟨gs1, Z1⟩ := by
      intro j hj w hw
      unfold gateAt at hw
      change w ∈ (gs1.getD j ⟨GateOp.or, []⟩).inputs at hw
      by_cases hj1 : j < gs.length
      · have hgd : gs1.getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
          simp only [gs1]
          rw [getD_append_left _ _ _ _ (by simp; omega), getD_append_left _ _ _ _ hj1]
        rw [hgd] at hw
        exact hRB j hj1 w hw
      · by_cases hj2 : j < b'
        · have hgd : gs1.getD j ⟨GateOp.or, []⟩ = gs_it.getD (j - gs.length) ⟨GateOp.or, []⟩ := by
            simp only [gs1]
            rw [getD_append_left _ _ _ _ (by simp [b']; omega), getD_append_right _ _ _ _ (by omega)]
          rw [hgd] at hw
          have := hit_rb (j - gs.length) (by omega) w hw
          omega
        · have hgd : gs1.getD j ⟨GateOp.or, []⟩ = cg.getD (j - b') ⟨GateOp.or, []⟩ := by
            have hge1 : (gs ++ gs_it).length ≤ j := by simp [b']; omega
            simp only [gs1]
            rw [getD_append_right _ _ _ _ hge1]
            simp [b']
          rw [hgd] at hw
          have hcase : j - b' = 0 ∨ j - b' = 1 ∨ j - b' = 2 ∨ j - b' = 3 := by
            simp only [hgs1_len] at hj; omega
          rcases hcase with hc | hc | hc | hc <;> rw [hc] at hw <;>
            simp only [cg, combineGates, List.getD_cons_zero, List.getD_cons_succ,
              List.mem_cons, List.not_mem_nil, or_false] at hw <;>
            rcases hw with rfl | rfl <;> omega
    have hcnt1 : ∀ w : ℕ,
        (gs1.flatMap (·.inputs) ++ [Z1]).count w =
        (gs.flatMap (·.inputs) ++ [Z]).count w +
        (gs_it.flatMap (·.inputs)).count w +
        (if Y = w then 2 else 0) +
        (if 3 * n + 2 * t = w then 1 else 0) +
        (if 3 * n + 2 * t + 1 = w then 1 else 0) +
        (if 5 * n + b' = w then 1 else 0) +
        (if 5 * n + b' + 1 = w then 1 else 0) +
        (if 5 * n + b' + 2 = w then 1 else 0) +
        (if 5 * n + b' + 3 = w then 1 else 0) := by
      intro w
      simp only [gs1, Z1, cg, combineGates, List.flatMap_append, List.count_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        count_cons_eq, List.count_nil]
      by_cases hY : Y = w <;> simp only [hY, ↓reduceIte] <;> omega
    have hD1_cnt : ∀ k < n,
        (gs1.flatMap (·.inputs) ++ [Z1]).count k =
        (gs.flatMap (·.inputs) ++ [Z]).count k +
        match it with
        | .tree T => if hk : k < n then (if (⟨k, hk⟩ : Fin n) ∈ T.verts then 1 else 0) else 0
        | .drop u => if u.val = k then 2 else 0 := by
      intro k hk
      rw [hcnt1 k, hit_k k hk]
      have h1 : 3 * n + 2 * t ≠ k := by omega
      have h2 : 3 * n + 2 * t + 1 ≠ k := by omega
      have h3 : 5 * n + b' ≠ k := by omega
      have h4 : 5 * n + b' + 1 ≠ k := by omega
      have h5 : 5 * n + b' + 2 ≠ k := by omega
      have h6 : 5 * n + b' + 3 ≠ k := by omega
      simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, Nat.add_zero]
      cases it with
      | tree T =>
        have hYne : Y ≠ k := by omega
        simp [hYne]
      | drop u =>
        obtain ⟨hYu, _⟩ := hit_Y
        simp [hYu]
    have hU1_card : U1.card = U.card + it.verts.card := Finset.card_union_of_disjoint hit_disjU
    let exD1 := exD + match it with | .drop _ => 1 | .tree _ => 0
    let exG1 := exG + match it with | .tree _ => 1 | .drop _ => 0
    have hData1 : ((gs1.flatMap (·.inputs) ++ [Z1]).filter (fun w => w < n)).length = U1.card + exD1 := by
      rw [length_filter_lt_eq_sum_count]
      have hsum_eq : ∑ k ∈ Finset.range n, (gs1.flatMap (·.inputs) ++ [Z1]).count k =
          ∑ k ∈ Finset.range n, ((gs.flatMap (·.inputs) ++ [Z]).count k +
            match it with
            | .tree T => if hk : k < n then (if (⟨k, hk⟩ : Fin n) ∈ T.verts then 1 else 0) else 0
            | .drop u => if u.val = k then 2 else 0) := by
        apply Finset.sum_congr rfl
        intro k hk; exact hD1_cnt k (Finset.mem_range.mp hk)
      rw [hsum_eq, Finset.sum_add_distrib, ← length_filter_lt_eq_sum_count, hData, hU1_card]
      cases it with
      | tree T =>
        have hTsum : ∑ k ∈ Finset.range n,
            (if hk : k < n then (if (⟨k, hk⟩ : Fin n) ∈ T.verts then 1 else 0) else 0) = T.verts.card := by
          rw [← Fin.sum_univ_eq_sum_range]
          simp [Finset.sum_boole]
        rw [hTsum]
        simp [Item.verts, exD1]
        omega
      | drop u =>
        have huSum : ∑ k ∈ Finset.range n, (if u.val = k then 2 else 0) = 2 := by
          have : (fun k => if u.val = k then 2 else 0) = (fun k => if k = u.val then 2 else 0) := by
            funext k; by_cases h : k = u.val <;> simp [h, Ne.symm]
          rw [this, Finset.sum_ite_eq' (Finset.range n) u.val (fun _ => 2)]
          simp [Finset.mem_range, u.isLt]
        rw [huSum]
        simp [Item.verts, exD1]
        omega
    have hDzero1 : ∀ u : Fin n, u ∉ U1 → (gs1.flatMap (·.inputs) ++ [Z1]).count u.val = 0 := by
      intro u hu
      have huU : u ∉ U := fun h => hu (Finset.mem_union_left _ h)
      have huV : u ∉ it.verts := fun h => hu (Finset.mem_union_right _ h)
      rw [hD1_cnt u.val u.isLt, hDzero u huU]
      cases it with
      | tree T => simp [Item.verts] at huV; simp [u.isLt, huV]
      | drop v =>
        simp [Item.verts] at huV
        have : v.val ≠ u.val := fun h => huV (Fin.ext h.symm)
        simp [this]
    have hDge1 : ∀ k < n, (gs1.flatMap (·.inputs) ++ [Z1]).count k ≥
        if hk : k < n then (if (⟨k, hk⟩ : Fin n) ∈ U1 then 1 else 0) else 0 := by
      intro k hk
      rw [hD1_cnt k hk]
      have h0 := hDge k hk
      simp only [dif_pos hk] at h0 ⊢
      by_cases hU : (⟨k, hk⟩ : Fin n) ∈ U
      · simp only [hU, ↓reduceIte] at h0
        simp only [U1, Finset.mem_union, hU, true_or, ↓reduceIte]
        omega
      · cases it with
        | tree T =>
          by_cases hT : (⟨k, hk⟩ : Fin n) ∈ T.verts
          · simp [U1, Item.verts, hU, hT]
          · simp [U1, Item.verts, hU, hT]
        | drop v =>
          by_cases hv : (⟨k, hk⟩ : Fin n) = v
          · have : v.val = k := by rw [← hv]
            simp [U1, Item.verts, hU, hv, this]
          · simp [U1, Item.verts, hU, hv]
    have hGzero1 : ∀ j ≥ gs1.length, (gs1.flatMap (·.inputs) ++ [Z1]).count (5 * n + j) = 0 := by
      intro j hj
      rw [hcnt1 (5 * n + j), hGzero j (by omega), hit_j j]
      have h1 : 3 * n + 2 * t ≠ 5 * n + j := by omega
      have h2 : 3 * n + 2 * t + 1 ≠ 5 * n + j := by omega
      have h3 : 5 * n + b' ≠ 5 * n + j := by omega
      have h4 : 5 * n + b' + 1 ≠ 5 * n + j := by omega
      have h5 : 5 * n + b' + 2 ≠ 5 * n + j := by omega
      have h6 : 5 * n + b' + 3 ≠ 5 * n + j := by omega
      have hYne : Y ≠ 5 * n + j := by omega
      simp only [h1, h2, h3, h4, h5, h6, hYne, ↓reduceIte, Nat.add_zero, Nat.zero_add]
      cases it with
      | tree T =>
        have : ¬ (gs.length ≤ j ∧ j < b' - 1) := by omega
        simp [this]
      | drop _ => rfl
    have hGate1 : (∑ j ∈ Finset.range gs1.length, ((gs1.flatMap (·.inputs) ++ [Z1]).count (5 * n + j) - 1)) = exG1 := by
      have hsplit : Finset.range gs1.length = Finset.range gs.length ∪ (Finset.Ico gs.length gs1.length) := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj_r : Disjoint (Finset.range gs.length) (Finset.Ico gs.length gs1.length) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj_r]
      have hpart1 : ∑ j ∈ Finset.range gs.length, ((gs1.flatMap (·.inputs) ++ [Z1]).count (5 * n + j) - 1) = exG := by
        rw [← hGate]
        apply Finset.sum_congr rfl
        intro j hj
        have hjlt := Finset.mem_range.mp hj
        rw [hcnt1 (5 * n + j), hit_j j]
        have h1 : 3 * n + 2 * t ≠ 5 * n + j := by omega
        have h2 : 3 * n + 2 * t + 1 ≠ 5 * n + j := by omega
        have h3 : 5 * n + b' ≠ 5 * n + j := by omega
        have h4 : 5 * n + b' + 1 ≠ 5 * n + j := by omega
        have h5 : 5 * n + b' + 2 ≠ 5 * n + j := by omega
        have h6 : 5 * n + b' + 3 ≠ 5 * n + j := by omega
        have hYne : Y ≠ 5 * n + j := by
          cases it with
          | tree T => obtain ⟨hYeq, hpos⟩ := hit_Y; omega
          | drop u => obtain ⟨hYeq, _⟩ := hit_Y; omega
        simp only [h1, h2, h3, h4, h5, h6, hYne, ↓reduceIte, Nat.add_zero]
        cases it with
        | tree T =>
          have : ¬ (gs.length ≤ j ∧ j < b' - 1) := by omega
          simp [this]
        | drop _ => simp
      rw [hpart1]
      have hpart2 : ∑ j ∈ Finset.Ico gs.length gs1.length, ((gs1.flatMap (·.inputs) ++ [Z1]).count (5 * n + j) - 1) =
          match it with | .tree _ => 1 | .drop _ => 0 := by
        cases it with
        | drop u =>
          apply Finset.sum_eq_zero
          intro j hj
          have hjI := Finset.mem_Ico.mp hj
          rw [hcnt1 (5 * n + j), hGzero j hjI.1, hit_j j]
          obtain ⟨hYu, hgs0⟩ := hit_Y
          have : gs_it.length = 0 := by simp [hgs0]
          exact combine_four_excess n b' t Y j (by simp at htn; omega) (by omega) (by omega)
        | tree T =>
          obtain ⟨hYeq, hpos⟩ := hit_Y
          have hmem : b' - 1 ∈ Finset.Ico gs.length gs1.length := by
            simp only [Finset.mem_Ico]; omega
          rw [Finset.sum_eq_single (b' - 1)]
          · rw [hcnt1 (5 * n + (b' - 1)), hGzero (b' - 1) (by omega), hit_j (b' - 1)]
            simp only [show ¬ (gs.length ≤ b' - 1 ∧ b' - 1 < b' - 1) by omega,
              show Y = 5 * n + (b' - 1) by omega, show 3 * n + 2 * t ≠ 5 * n + (b' - 1) by omega,
              show 3 * n + 2 * t + 1 ≠ 5 * n + (b' - 1) by omega, show 5 * n + b' ≠ 5 * n + (b' - 1) by omega,
              show 5 * n + b' + 1 ≠ 5 * n + (b' - 1) by omega, show 5 * n + b' + 2 ≠ 5 * n + (b' - 1) by omega,
              show 5 * n + b' + 3 ≠ 5 * n + (b' - 1) by omega, ↓reduceIte]
          · intro j hj hne
            have hjI := Finset.mem_Ico.mp hj
            rw [hcnt1 (5 * n + j), hGzero j hjI.1, hit_j j]
            by_cases hlt : j < b' - 1
            · simp only [show gs.length ≤ j ∧ j < b' - 1 by omega, show Y ≠ 5 * n + j by omega,
                show 3 * n + 2 * t ≠ 5 * n + j by omega, show 3 * n + 2 * t + 1 ≠ 5 * n + j by omega,
                show 5 * n + b' ≠ 5 * n + j by omega, show 5 * n + b' + 1 ≠ 5 * n + j by omega,
                show 5 * n + b' + 2 ≠ 5 * n + j by omega, show 5 * n + b' + 3 ≠ 5 * n + j by omega,
                and_self, ↓reduceIte]
              omega
            · simp only [show ¬ (gs.length ≤ j ∧ j < b' - 1) by omega, ↓reduceIte]
              exact combine_four_excess n b' t Y j (by simp at htn; omega) (by omega) (by omega)
          · intro hnot; exact absurd hmem hnot
      rw [hpart2]
    have hstep := ih gs1 Z1 U1 (t + 1) exG1 exD1
      (fun it' h => hVal it' (List.mem_cons_of_mem _ h))
      (fun it' h => Finset.disjoint_union_left.mpr ⟨hDisjU it' (List.mem_cons_of_mem _ h), hrest_pw.1 it' h⟩)
      hrest_pw.2 (by simp at htn; omega)
      hAO1 hRB1 (by omega) hDge1 hData1 hDzero1 hGate1 hGzero1
    obtain ⟨hU', hAO', hRB', hZlt', hData', hGate', hlen_le', hpref'⟩ := hstep
    have hstep_eq : combineStep n (gs, Z, U, t) it = (gs1, Z1, U1, t + 1) := rfl
    rw [hstep_eq]
    refine ⟨?_, hAO', hRB', hZlt', ?_, ?_, ?_, ?_⟩
    · rw [hU']; simp [U1, Finset.union_assoc]
    · rw [hData']; cases it <;> simp [exD1] <;> omega
    · rw [hGate']; cases it <;> simp [exG1] <;> omega
    · simp only [hgs1_len] at hlen_le'; omega
    · intro j hj
      have h1 := hpref' j (by simp only [hgs1_len]; omega)
      rw [h1]
      simp only [gs1]
      rw [getD_append_left _ _ _ _ (by simp; omega), getD_append_left _ _ _ _ hj]

def targetVal {n : ℕ} (E : Fin n → Fin n → Bool) (x : Fin n → Bool) (i j : Fin n)
    (U : Finset (Fin n)) (val : Bool) : Prop :=
  (i ∈ U ∧ j ∈ U → val = if E i j then x i && x j else x i || x j) ∧
  (i ∈ U ∧ j ∉ U → val = x i) ∧
  (i ∉ U ∧ j ∈ U → val = x j)

lemma eval_item_at_offset {n : ℕ} (E : Fin n → Fin n → Bool)
    (hE_irref : ∀ i, E i i = false) (hE_symm : ∀ i j, E i j = E j i)
    (it : Item n) (hval : it.Valid E) (base : ℕ)
    (x : Fin n → Bool) (i j : Fin n)
    (C : Circuit) (inp : List Bool) (hinp : inp.length = 5 * n)
    (hRB : ReadsBack (5 * n) C)
    (hdata : ∀ u : Fin n, inp.getD u.val false = x u)
    (hq : ∀ u : Fin n, u ∈ it.verts →
      match it with
      | .tree T => inp.getD (n + 2 * u.val) false = (T.leafQuery i j false u).1 ∧
                   inp.getD (n + 2 * u.val + 1) false = (T.leafQuery i j false u).2
      | .drop _ => True)
    (hslice : base + (compileItem n it base).1.length ≤ C.gates.length ∧
      ∀ k < (compileItem n it base).1.length,
        gateAt C (base + k) = (compileItem n it base).1.getD k ⟨GateOp.or, []⟩) :
    targetVal E x i j it.verts ((C.wires inp).getD (compileItem n it base).2 false) := by
  cases it with
  | tree T =>
    simp only [compileItem, Item.verts] at hq hslice ⊢
    rw [compileCotree_eval n T base x (T.leafQuery i j false) C inp hinp hRB hdata
      (fun u hu => (hq u hu).1) (fun u hu => (hq u hu).2) hslice,
      cotree_eval_spec E hE_irref hE_symm T hval x i j false]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hi, hj⟩; simp [hi, hj]
    · rintro ⟨hi, hj⟩; simp [hi, hj]
    · rintro ⟨hi, hj⟩; simp [hi, hj]
  | drop u =>
    have := u.isLt
    unfold targetVal
    simp only [compileItem, Item.verts, Finset.mem_singleton]
    rw [wires_getD_input C inp u.val (by omega), hdata u]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩; simp [hE_irref]
    · rintro ⟨rfl, _⟩; rfl
    · rintro ⟨_, rfl⟩; rfl

lemma foldl_combine_eval {n : ℕ} (E : Fin n → Fin n → Bool)
    (hE_irref : ∀ i, E i i = false) (hE_symm : ∀ i j, E i j = E j i)
    (x : Fin n → Bool) (i j : Fin n)
    (C : Circuit) (inp : List Bool) (hinp : inp.length = 5 * n)
    (hRB : ReadsBack (5 * n) C)
    (hdata : ∀ u : Fin n, inp.getD u.val false = x u) :
    ∀ (rest : List (Item n)) (gs : List Gate) (Z : ℕ) (U : Finset (Fin n)) (t : ℕ),
      (∀ it ∈ rest, it.Valid E) →
      (∀ it ∈ rest, Disjoint U it.verts) →
      rest.Pairwise (fun a b => Disjoint a.verts b.verts) →
      t + rest.length ≤ n →
      (∀ it ∈ rest, ∀ u : Fin n, u ∈ it.verts →
        match it with
        | .tree T => inp.getD (n + 2 * u.val) false = (T.leafQuery i j false u).1 ∧
                     inp.getD (n + 2 * u.val + 1) false = (T.leafQuery i j false u).2
        | .drop _ => True) →
      (∀ (idx : ℕ) (hidx : idx < rest.length),
        let U_prev := U ∪ (rest.take idx).foldr (fun it acc => it.verts ∪ acc) ∅
        let V_cur := rest[idx].verts
        inp.getD (3 * n + 2 * (t + idx)) false = (combineQueryMode E U_prev V_cur i j).1 ∧
        inp.getD (3 * n + 2 * (t + idx) + 1) false = (combineQueryMode E U_prev V_cur i j).2) →
      let res := rest.foldl (combineStep n) (gs, Z, U, t)
      (res.1.length ≤ C.gates.length ∧
        ∀ k < res.1.length, gateAt C k = res.1.getD k ⟨GateOp.or, []⟩) →
      targetVal E x i j U ((C.wires inp).getD Z false) →
      targetVal E x i j res.2.2.1 ((C.wires inp).getD res.2.1 false) := by
  intro rest
  induction rest with
  | nil =>
    intro gs Z U t _ _ _ _ _ _ res _ hZ
    exact hZ
  | cons it rest ih =>
    intro gs Z U t hVal hDisjU hPW htn hqLeaf hqComb res hCslice hZ
    dsimp only [res, List.foldl_cons] at hCslice ⊢
    have hit_val : it.Valid E := hVal it List.mem_cons_self
    have hit_disj : Disjoint U it.verts := hDisjU it List.mem_cons_self
    have hpw := List.pairwise_cons.mp hPW
    set p_it := compileItem n it gs.length
    set gs_it := p_it.1
    set Y := p_it.2
    set b' := gs.length + gs_it.length
    set cg := combineGates n b' Z Y t
    set gs1 := gs ++ gs_it ++ cg
    set Z1 := 5 * n + b' + 3
    set U1 := U ∪ it.verts
    have ht_lt_n : t < n := by simp at htn; omega

    have hfold_pref : ∀ (l : List (Item n)) (acc : List Gate × ℕ × Finset (Fin n) × ℕ),
        acc.1.length ≤ (l.foldl (combineStep n) acc).1.length ∧
        ∀ k < acc.1.length, (l.foldl (combineStep n) acc).1.getD k ⟨GateOp.or, []⟩ = acc.1.getD k ⟨GateOp.or, []⟩ := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨le_rfl, fun _ _ => rfl⟩
      | cons hd tl ihtl =>
        intro acc
        simp only [List.foldl_cons]
        have h1 := ihtl (combineStep n acc hd)
        have hlen1 : acc.1.length ≤ (combineStep n acc hd).1.length := by
          simp [combineStep]
        refine ⟨le_trans hlen1 h1.1, ?_⟩
        intro k hk
        rw [h1.2 k (lt_of_lt_of_le hk hlen1)]
        simp only [combineStep]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp; omega), List.getElem?_append_left hk]
    have hstep_eq : combineStep n (gs, Z, U, t) it = (gs1, Z1, U1, t + 1) := rfl
    rw [hstep_eq] at hCslice ⊢
    have hpref := hfold_pref rest (gs1, Z1, U1, t + 1)
    have hgs1_len : gs1.length = b' + 4 := by simp [gs1, b', cg, combineGates]; omega
    have hgs1_le_C : gs1.length ≤ C.gates.length := le_trans hpref.1 hCslice.1
    have hgs1_gate : ∀ k < gs1.length, gateAt C k = gs1.getD k ⟨GateOp.or, []⟩ := by
      intro k hk
      rw [hCslice.2 k (lt_of_lt_of_le hk hpref.1), hpref.2 k hk]
    have hY_spec : targetVal E x i j it.verts ((C.wires inp).getD Y false) := by
      apply eval_item_at_offset E hE_irref hE_symm it hit_val gs.length x i j C inp hinp hRB hdata
        (hqLeaf it List.mem_cons_self)
      have hgs_it_eq : (compileItem n it gs.length).1 = gs_it := rfl
      rw [hgs_it_eq]
      refine ⟨by omega, ?_⟩
      intro k hk
      rw [hgs1_gate (gs.length + k) (by omega)]
      simp only [gs1]
      rw [getD_append_left _ _ _ _ (by simp; omega), getD_append_right _ _ _ _ (by omega)]
      simp

    have hg0 : gateAt C b' = ⟨GateOp.and, [Y, 3 * n + 2 * t]⟩ := by
      rw [hgs1_gate b' (by omega)]
      simp only [gs1]
      rw [getD_append_right _ _ _ _ (by simp [b'])]
      simp [b', cg, combineGates]
    have hg1 : gateAt C (b' + 1) = ⟨GateOp.or, [5 * n + b', Z]⟩ := by
      rw [hgs1_gate (b' + 1) (by omega)]
      simp only [gs1]
      rw [getD_append_right _ _ _ _ (by simp [b'])]
      simp [b', cg, combineGates]
    have hg2 : gateAt C (b' + 2) = ⟨GateOp.or, [Y, 3 * n + 2 * t + 1]⟩ := by
      rw [hgs1_gate (b' + 2) (by omega)]
      simp only [gs1]
      rw [getD_append_right _ _ _ _ (by simp [b'])]
      simp [b', cg, combineGates]
    have hg3 : gateAt C (b' + 3) = ⟨GateOp.and, [5 * n + b' + 1, 5 * n + b' + 2]⟩ := by
      rw [hgs1_gate (b' + 3) (by omega)]
      simp only [gs1]
      rw [getD_append_right _ _ _ _ (by simp [b'])]
      simp [b', cg, combineGates]
    have hw0 := wires_getD_gate C inp (hinp.symm ▸ hRB) b' (by omega)
    have hw1 := wires_getD_gate C inp (hinp.symm ▸ hRB) (b' + 1) (by omega)
    have hw2 := wires_getD_gate C inp (hinp.symm ▸ hRB) (b' + 2) (by omega)
    have hw3 := wires_getD_gate C inp (hinp.symm ▸ hRB) (b' + 3) (by omega)
    rw [hinp] at hw0 hw1 hw2 hw3
    have hmode := hqComb 0 (by simp)
    simp only [Nat.add_zero, List.take_zero, List.foldr_nil, Finset.union_empty, List.getElem_cons_zero] at hmode
    have hZ1_val : (C.wires inp).getD Z1 false =
        ((( (C.wires inp).getD Y false && (combineQueryMode E U it.verts i j).1 ) ||
          (C.wires inp).getD Z false) &&
         ((C.wires inp).getD Y false || (combineQueryMode E U it.verts i j).2)) := by
      rw [show Z1 = 5 * n + (b' + 3) by omega, hw3, hg3]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
      rw [show 5 * n + b' + 1 = 5 * n + (b' + 1) by omega,
          show 5 * n + b' + 2 = 5 * n + (b' + 2) by omega, hw1, hg1, hw2, hg2]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      rw [hw0, hg0]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
      rw [wires_getD_input C inp (3 * n + 2 * t) (by omega),
          wires_getD_input C inp (3 * n + 2 * t + 1) (by omega), hmode.1, hmode.2]
    have hZ1_spec : targetVal E x i j U1 ((C.wires inp).getD Z1 false) := by
      rw [hZ1_val, combine_eval_bool]
      rcases hZ with ⟨hZ_ij, hZ_i, hZ_j⟩
      rcases hY_spec with ⟨hY_ij, hY_i, hY_j⟩
      unfold targetVal combineQueryMode
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨hiU1, hjU1⟩
        simp only [U1, Finset.mem_union] at hiU1 hjU1
        rcases hiU1 with hiU | hiV <;> rcases hjU1 with hjU | hjV
        · have hiV : i ∉ it.verts := Finset.disjoint_left.mp hit_disj hiU
          have hjV : j ∉ it.verts := Finset.disjoint_left.mp hit_disj hjU
          simpa [hiV, hjV] using hZ_ij ⟨hiU, hjU⟩
        · have hiV : i ∉ it.verts := Finset.disjoint_left.mp hit_disj hiU
          have hjU : j ∉ U := Finset.disjoint_right.mp hit_disj hjV
          simp only [hiV, hjV, not_true_eq_false, and_false, ↓reduceIte, hiU, true_and, true_or]
          rw [hZ_i ⟨hiU, hjU⟩, hY_j ⟨hiV, hjV⟩]
          cases E i j <;> simp [Bool.and_comm, Bool.or_comm]
        · have hiU : i ∉ U := Finset.disjoint_right.mp hit_disj hiV
          have hjV : j ∉ it.verts := Finset.disjoint_left.mp hit_disj hjU
          simp only [hiV, hjV, not_true_eq_false, false_and, ↓reduceIte, hjU, true_and, or_true]
          rw [hZ_j ⟨hiU, hjU⟩, hY_i ⟨hiV, hjV⟩]
          cases E i j <;> simp
        · have hiU : i ∉ U := Finset.disjoint_right.mp hit_disj hiV
          have hjU : j ∉ U := Finset.disjoint_right.mp hit_disj hjV
          simpa [hiV, hjV, hiU, hjU] using hY_ij ⟨hiV, hjV⟩
      · rintro ⟨hiU1, hjNot⟩
        have hjU : j ∉ U := fun h => hjNot (Finset.mem_union_left _ h)
        have hjV : j ∉ it.verts := fun h => hjNot (Finset.mem_union_right _ h)
        rcases Finset.mem_union.mp hiU1 with hiU | hiV
        · have hiV : i ∉ it.verts := Finset.disjoint_left.mp hit_disj hiU
          simpa [hiV, hjV] using hZ_i ⟨hiU, hjU⟩
        · have hiU : i ∉ U := Finset.disjoint_right.mp hit_disj hiV
          simpa [hiV, hjV, hiU, hjU] using hY_i ⟨hiV, hjV⟩
      · rintro ⟨hiNot, hjU1⟩
        have hiU : i ∉ U := fun h => hiNot (Finset.mem_union_left _ h)
        have hiV : i ∉ it.verts := fun h => hiNot (Finset.mem_union_right _ h)
        rcases Finset.mem_union.mp hjU1 with hjU | hjV
        · have hjV : j ∉ it.verts := Finset.disjoint_left.mp hit_disj hjU
          simpa [hiV, hjV] using hZ_j ⟨hiU, hjU⟩
        · have hjU : j ∉ U := Finset.disjoint_right.mp hit_disj hjV
          simpa [hiV, hjV, hiU, hjU] using hY_j ⟨hiV, hjV⟩
    apply ih gs1 Z1 U1 (t + 1)
      (fun it' h => hVal it' (List.mem_cons_of_mem _ h))
      (fun it' h => Finset.disjoint_union_left.mpr ⟨hDisjU it' (List.mem_cons_of_mem _ h), hpw.1 it' h⟩)
      hpw.2 (by simp at htn; omega)
      (fun it' h => hqLeaf it' (List.mem_cons_of_mem _ h))
      ?_ hCslice hZ1_spec
    intro idx hidx
    have hprev := hqComb (idx + 1) (by simp; omega)
    have hidx_eq : t + 1 + idx = t + (idx + 1) := by omega
    have hU_eq : U1 ∪ (rest.take idx).foldr (fun it acc => it.verts ∪ acc) ∅ =
        U ∪ ((it :: rest).take (idx + 1)).foldr (fun it acc => it.verts ∪ acc) ∅ := by
      simp [U1, Finset.union_assoc]
    rw [hidx_eq, hU_eq]
    exact hprev

lemma list_disjoint_card_sum {n : ℕ} (l : List (Item n))
    (hne : ∀ it ∈ l, it.verts.Nonempty)
    (hpw : l.Pairwise (fun a b => Disjoint a.verts b.verts)) :
    l.length ≤ (l.foldr (fun (it : Item n) acc => it.verts ∪ acc) ∅).card := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    have hpw' := List.pairwise_cons.mp hpw
    have hdisj : Disjoint hd.verts (tl.foldr (fun it acc => it.verts ∪ acc) ∅) := by
      rw [Finset.disjoint_left]
      intro u hu hmem
      have hsub : ∀ (xs : List (Item n)), u ∈ xs.foldr (fun it acc => it.verts ∪ acc) ∅ →
          ∃ it ∈ xs, u ∈ it.verts := by
        intro xs
        induction xs with
        | nil => simp
        | cons a b ihb =>
          intro h
          rcases Finset.mem_union.mp h with ha | hb
          · exact ⟨a, List.mem_cons_self, ha⟩
          · obtain ⟨it, hit, hu'⟩ := ihb hb
            exact ⟨it, List.mem_cons_of_mem _ hit, hu'⟩
      obtain ⟨it, hit, hu'⟩ := hsub tl hmem
      exact Finset.disjoint_left.mp (hpw'.1 it hit) hu hu'
    simp only [List.length_cons, List.foldr_cons]
    rw [Finset.card_union_of_disjoint hdisj]
    have h1 : 1 ≤ hd.verts.card := Finset.card_pos.mpr (hne hd List.mem_cons_self)
    have h2 := ih (fun it h => hne it (List.mem_cons_of_mem _ h)) hpw'.2
    omega

lemma backward_dir (n : ℕ) (hn : 0 < n) (E : Fin n → Fin n → Bool)
    (hE_irref : ∀ i, E i i = false) (hE_symm : ∀ i j, E i j = E j i)
    (r f : ℕ)
    (hcol : ∃ keep : Finset (Fin n), n ≤ keep.card + r ∧
      ∃ c : Fin n → Fin (f+1),
        ¬ ∃ i j u v : Fin n, i ∈ keep ∧ j ∈ keep ∧ u ∈ keep ∧ v ∈ keep ∧
          [i,j,u,v].Nodup ∧ c i = c j ∧ c j = c u ∧ c u = c v ∧
          E i j = true ∧ E j u = true ∧ E u v = true ∧
          E i u = false ∧ E i v = false ∧ E j v = false) :
    ∃ h : ℕ, ∃ A : Fin n → (Fin n → Bool) → Bool,
      ∃ B : Fin h → Fin n → Fin n → Bool, ∃ C : Circuit,
        IsAO2 (n+h) C ∧ C.output < n+h+C.size ∧
        let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
        (pins.filter (fun w => w < n)).length ≤ n+r ∧
        (Finset.range C.size).sum (fun j => pins.count (n+h+j) - 1) ≤ f ∧
        ∀ x : Fin n → Bool, ∀ i j : Fin n,
          C.eval (List.ofFn (fun u => A u x) ++ List.ofFn (fun v => B v i j)) =
            (if E i j then (x i && x j) else (x i || x j)) := by
  classical
  rcases hcol with ⟨keep, hkeep_card, c, hNoP4⟩
  let cls : Fin (f + 1) → Finset (Fin n) := fun k => keep.filter (fun u => c u = k)
  have hcls_noP4 : ∀ k : Fin (f + 1), NoP4 E (cls k) := by
    intro k
    rintro ⟨i, j, u, v, hi, hj, hu, hv, hnd, hEij, hEju, hEuv, hEiu, hEiv, hEjv⟩
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    exact hNoP4 ⟨i, j, u, v, hi'.1, hj'.1, hu'.1, hv'.1, hnd,
      hi'.2.trans hj'.2.symm, hj'.2.trans hu'.2.symm, hu'.2.trans hv'.2.symm,
      hEij, hEju, hEuv, hEiu, hEiv, hEjv⟩
  let nonEmptyColors : List (Fin (f + 1)) := (List.finRange (f + 1)).filter (fun k => decide (cls k).Nonempty)
  have hne_nodup : nonEmptyColors.Nodup := (List.nodup_finRange (f + 1)).filter _
  have hne_len : nonEmptyColors.length ≤ f + 1 := by
    calc nonEmptyColors.length ≤ (List.finRange (f + 1)).length := List.length_filter_le _ _
      _ = f + 1 := List.length_finRange
  let treeOf (k : Fin (f + 1)) (hk : (cls k).Nonempty) : Cotree n :=
    (exists_cotree E hE_symm (cls k).card (cls k) rfl hk (hcls_noP4 k)).choose
  have htreeOf_spec : ∀ (k : Fin (f + 1)) (hk : (cls k).Nonempty),
      (treeOf k hk).verts = cls k ∧ (treeOf k hk).Valid E := fun k hk =>
    (exists_cotree E hE_symm (cls k).card (cls k) rfl hk (hcls_noP4 k)).choose_spec
  let treeItems : List (Item n) :=
    nonEmptyColors.attach.map (fun ⟨k, hk⟩ =>
      Item.tree (treeOf k (by
        have := (List.mem_filter.mp hk).2
        simpa using this)))
  let dropVerts : List (Fin n) := (Finset.univ \ keep).toList
  let dropItems : List (Item n) := dropVerts.map Item.drop
  let allItems : List (Item n) := treeItems ++ dropItems
  have htreeItems_len : treeItems.length ≤ f + 1 := by
    simpa [treeItems] using hne_len
  have hdropItems_len : dropItems.length = n - keep.card := by
    simp only [dropItems, dropVerts, List.length_map, Finset.length_toList,
      Finset.card_sdiff_of_subset (Finset.subset_univ keep), Finset.card_univ, Fintype.card_fin]
  have hall_valid : ∀ it ∈ allItems, it.Valid E := by
    intro it hit
    rcases List.mem_append.mp hit with ht | hd
    · rcases List.mem_map.mp ht with ⟨⟨k, hk⟩, _, rfl⟩
      exact (htreeOf_spec k (by simpa using (List.mem_filter.mp hk).2)).2
    · rcases List.mem_map.mp hd with ⟨u, _, rfl⟩
      trivial
  have hall_ne : ∀ it ∈ allItems, it.verts.Nonempty := by
    intro it hit
    rcases List.mem_append.mp hit with ht | hd
    · rcases List.mem_map.mp ht with ⟨⟨k, hk⟩, _, rfl⟩
      have hne' : (cls k).Nonempty := by simpa using (List.mem_filter.mp hk).2
      simpa [Item.verts, (htreeOf_spec k _).1] using hne'
    · rcases List.mem_map.mp hd with ⟨u, _, rfl⟩
      exact Finset.singleton_nonempty u
  have hall_pw : allItems.Pairwise (fun a b => Disjoint a.verts b.verts) := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    ·
      have h1 : nonEmptyColors.attach.Pairwise (fun a b => a.1 ≠ b.1) := by
        have hnd : nonEmptyColors.attach.Nodup := List.nodup_attach.mpr hne_nodup
        exact hnd.imp (fun {a b} hab => fun heq => hab (Subtype.ext heq))
      rw [List.pairwise_map]
      exact h1.imp (fun {a b} hab => by
        simp only [Item.verts, (htreeOf_spec a.1 _).1, (htreeOf_spec b.1 _).1]
        rw [Finset.disjoint_left]
        intro u hua hub
        have hca := (Finset.mem_filter.mp hua).2
        have hcb := (Finset.mem_filter.mp hub).2
        exact hab (hca.symm.trans hcb))
    ·
      have hnd : dropVerts.Nodup := Finset.nodup_toList _
      rw [List.pairwise_map]
      exact hnd.imp (fun {a b} hab => Finset.disjoint_singleton.mpr hab)
    ·
      intro a ha b hb
      rcases List.mem_map.mp ha with ⟨⟨k, hk⟩, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨u, hu, rfl⟩
      simp only [Item.verts, (htreeOf_spec k _).1]
      rw [Finset.disjoint_singleton_right]
      intro hmem
      have hu_keep : u ∈ keep := (Finset.mem_filter.mp hmem).1
      have hu_not : u ∉ keep := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hu)).2
      exact hu_not hu_keep
  have hall_union : allItems.foldr (fun it acc => it.verts ∪ acc) ∅ = Finset.univ := by
    ext u
    simp only [Finset.mem_univ, iff_true]
    have hmem_foldr : ∀ (xs : List (Item n)), (∃ it ∈ xs, u ∈ it.verts) →
        u ∈ xs.foldr (fun it acc => it.verts ∪ acc) ∅ := by
      intro xs
      induction xs with
      | nil => rintro ⟨_, h, _⟩; cases h
      | cons hd tl ih =>
        rintro ⟨it, hit, hu⟩
        rcases List.mem_cons.mp hit with rfl | hit'
        · exact Finset.mem_union_left _ hu
        · exact Finset.mem_union_right _ (ih ⟨it, hit', hu⟩)
    apply hmem_foldr
    by_cases huk : u ∈ keep
    · have hk_ne : (cls (c u)).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨huk, rfl⟩⟩
      have hk_mem : c u ∈ nonEmptyColors :=
        List.mem_filter.mpr ⟨List.mem_finRange (c u), by simpa using hk_ne⟩
      refine ⟨Item.tree (treeOf (c u) hk_ne), List.mem_append_left _ ?_, ?_⟩
      · exact List.mem_map.mpr ⟨⟨c u, hk_mem⟩, List.mem_attach _ _, rfl⟩
      · simp [Item.verts, (htreeOf_spec (c u) hk_ne).1, cls, huk]
    · have hu_drop : u ∈ dropVerts := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huk⟩)
      refine ⟨Item.drop u, List.mem_append_right _ (List.mem_map.mpr ⟨u, hu_drop, rfl⟩), ?_⟩
      simp [Item.verts]
  have hall_len_le : allItems.length ≤ n := by
    have h1 := list_disjoint_card_sum allItems hall_ne hall_pw
    rw [hall_union, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hall_nonempty : allItems ≠ [] := by
    intro hnil
    rw [hnil] at hall_union
    have : (∅ : Finset (Fin n)).card = (Finset.univ : Finset (Fin n)).card := congrArg Finset.card hall_union
    simp at this; omega
  cases hall_eq : allItems with
  | nil => exact absurd hall_eq hall_nonempty
  | cons first rest =>
    rw [hall_eq] at hall_valid hall_ne hall_pw hall_union hall_len_le
    have hfirst_val : first.Valid E := hall_valid first List.mem_cons_self
    have hpw_cons := List.pairwise_cons.mp hall_pw
    set p0 := compileItem n first 0
    set gs0 := p0.1
    set Z0 := p0.2
    have hbase_props :
        (∀ g ∈ gs0, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
        ReadsBack (5 * n) ⟨gs0, Z0⟩ ∧
        Z0 < 5 * n + gs0.length ∧
        (∀ k < n, (gs0.flatMap (·.inputs) ++ [Z0]).count k ≥
          if hk : k < n then (if (⟨k, hk⟩ : Fin n) ∈ first.verts then 1 else 0) else 0) ∧
        ((gs0.flatMap (·.inputs) ++ [Z0]).filter (fun w => w < n)).length = first.verts.card + 0 ∧
        (∀ u : Fin n, u ∉ first.verts → (gs0.flatMap (·.inputs) ++ [Z0]).count u.val = 0) ∧
        (∑ j ∈ Finset.range gs0.length, ((gs0.flatMap (·.inputs) ++ [Z0]).count (5 * n + j) - 1)) = 0 ∧
        (∀ j ≥ gs0.length, (gs0.flatMap (·.inputs) ++ [Z0]).count (5 * n + j) = 0) := by
      cases first with
      | tree T =>
        obtain ⟨ho, hr, ⟨hge, hout, hpos⟩, hk, hj⟩ := compileCotree_props n E T hfirst_val 0
        have hgs0_eq : gs0 = (compileCotree n T 0).1 := rfl
        have hZ0_eq : Z0 = (compileCotree n T 0).2 := rfl
        refine ⟨ho, ?_, by rw [hZ0_eq, hgs0_eq]; omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro j hjlt w hw
          have := hr j hjlt w hw; omega
        · intro k hkn
          rw [hgs0_eq, hZ0_eq, List.count_append, hk k hkn]
          simp only [dif_pos hkn, Item.verts]
          exact Nat.le_add_right _ _
        · rw [length_filter_lt_eq_sum_count]
          have hsum : ∑ k ∈ Finset.range n, (gs0.flatMap (·.inputs) ++ [Z0]).count k =
              ∑ k ∈ Finset.range n, (if hk : k < n then (if (⟨k, hk⟩ : Fin n) ∈ T.verts then 1 else 0) else 0) := by
            apply Finset.sum_congr rfl
            intro k hkmem
            have hkn := Finset.mem_range.mp hkmem
            rw [hgs0_eq, hZ0_eq, List.count_append, hk k hkn]
            have hZne : ([(compileCotree n T 0).2].count k) = 0 := by
              apply List.count_eq_zero.mpr; simp; omega
            rw [hZne, Nat.add_zero]
          rw [hsum, ← Fin.sum_univ_eq_sum_range]
          simp [Finset.sum_boole, Item.verts]
        · intro u hu
          rw [hgs0_eq, hZ0_eq, List.count_append, hk u.val u.isLt]
          have hZne : ([(compileCotree n T 0).2].count u.val) = 0 := by
            have := u.isLt; apply List.count_eq_zero.mpr; simp; omega
          simp [Item.verts] at hu
          simp [u.isLt, hu, hZne]
        · apply Finset.sum_eq_zero
          intro j hjmem
          have hjlt : j < (compileCotree n T 0).1.length := Finset.mem_range.mp hjmem
          rw [hgs0_eq, hZ0_eq, List.count_append, hj j]
          by_cases hlast : j = (compileCotree n T 0).1.length - 1
          · have h1 : ¬ (j < (compileCotree n T 0).1.length - 1) := by omega
            have h2 : (compileCotree n T 0).2 = 5 * n + j := by omega
            simp [h1, h2]
          · have h1 : j < (compileCotree n T 0).1.length - 1 := by omega
            have h2 : ([(compileCotree n T 0).2].count (5 * n + j)) = 0 := by
              apply List.count_eq_zero.mpr; simp; omega
            simp [h1, h2]
        · intro j hjge
          have hjge' : (compileCotree n T 0).1.length ≤ j := hjge
          rw [hgs0_eq, hZ0_eq, List.count_append, hj j]
          have h1 : ¬ (j < (compileCotree n T 0).1.length - 1) := by omega
          have h2 : ([(compileCotree n T 0).2].count (5 * n + j)) = 0 := by
            apply List.count_eq_zero.mpr; simp; omega
          simp [h1, h2]
      | drop u =>
        have := u.isLt
        refine ⟨by simp [gs0, p0, compileItem], by intro j hj; simp [gs0, p0, compileItem] at hj,
          by change u.val < 5 * n + 0; omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hkn
          simp only [gs0, Z0, p0, compileItem, Item.verts, List.flatMap_nil, List.nil_append,
            dif_pos hkn, Finset.mem_singleton]
          by_cases hku : (⟨k, hkn⟩ : Fin n) = u
          · have : u.val = k := by rw [← hku]
            simp [hku, this]
          · simp [hku]
        · simp [gs0, Z0, p0, compileItem, Item.verts, u.isLt]
        · intro v hv
          simp only [gs0, Z0, p0, compileItem, Item.verts, Finset.mem_singleton, List.flatMap_nil,
            List.nil_append] at hv ⊢
          apply List.count_eq_zero.mpr
          simp only [List.mem_singleton]
          exact fun h => hv (Fin.ext h)
        · simp [gs0, p0, compileItem]
        · intro j _
          simp only [gs0, Z0, p0, compileItem, List.flatMap_nil, List.nil_append]
          apply List.count_eq_zero.mpr; simp; omega
    obtain ⟨hAO0, hRB0, hZlt0, hDge0, hData0, hDzero0, hGate0, hGzero0⟩ := hbase_props
    have hinv := foldl_combine_invariants E hE_irref hE_symm rest gs0 Z0 first.verts 0 0 0
      (fun it h => hall_valid it (List.mem_cons_of_mem _ h))
      hpw_cons.1 hpw_cons.2 (by simp at hall_len_le; omega)
      hAO0 hRB0 hZlt0 hDge0 hData0 hDzero0 hGate0 hGzero0
    set res := rest.foldl (combineStep n) (gs0, Z0, first.verts, 0)
    obtain ⟨hU_res, hAO_res, hRB_res, hZlt_res, hData_res, hGate_res, hlen0_le, hpref0⟩ := hinv
    have hU_univ : res.2.2.1 = Finset.univ := by
      rw [hU_res]; simpa [List.foldr_cons] using hall_union
    let C : Circuit := ⟨res.1, res.2.1⟩

    let leafQ (u i j : Fin n) : Bool × Bool :=
      if huk : u ∈ keep then
        let hk_ne : (cls (c u)).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨huk, rfl⟩⟩
        (treeOf (c u) hk_ne).leafQuery i j false u
      else (false, false)
    let combQ (t : ℕ) (i j : Fin n) : Bool × Bool :=
      if ht : t < rest.length then
        let U_prev := first.verts ∪ (rest.take t).foldr (fun it acc => it.verts ∪ acc) ∅
        combineQueryMode E U_prev rest[t].verts i j
      else (false, false)
    let B : Fin (4 * n) → Fin n → Fin n → Bool := fun v i j =>
      if hv : v.val < 2 * n then
        let u : Fin n := ⟨v.val / 2, by omega⟩
        if v.val % 2 = 0 then (leafQ u i j).1 else (leafQ u i j).2
      else
        let t := (v.val - 2 * n) / 2
        if (v.val - 2 * n) % 2 = 0 then (combQ t i j).1 else (combQ t i j).2
    refine ⟨4 * n, fun u x => x u, B, C, ?_, ?_, ?_, ?_, ?_⟩
    ·
      have h5n : n + 4 * n = 5 * n := by omega
      rw [h5n]
      exact ⟨fun g hg => (hAO_res g hg).1, hRB_res, fun g hg => (hAO_res g hg).2⟩
    ·
      change res.2.1 < n + 4 * n + res.1.length; omega
    ·
      change ((res.1.flatMap (·.inputs) ++ [res.2.1]).filter (fun w => w < n)).length ≤ n + r
      rw [hData_res, hU_univ, Finset.card_univ, Fintype.card_fin, Nat.add_zero]
      have hdrop_le : (rest.filter (fun it => match it with | .drop _ => true | .tree _ => false)).length ≤ dropItems.length := by
        have h1 : (allItems.filter (fun it => match it with | .drop _ => true | .tree _ => false)).length = dropItems.length := by
          simp only [allItems, List.filter_append, List.length_append]
          have htree0 : (treeItems.filter (fun it => match it with | .drop _ => true | .tree _ => false)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro it hit
            rcases List.mem_map.mp hit with ⟨_, _, rfl⟩
            simp
          have hdrop_all : (dropItems.filter (fun it => match it with | .drop _ => true | .tree _ => false)) = dropItems := by
            apply List.filter_eq_self.mpr
            intro it hit
            rcases List.mem_map.mp hit with ⟨_, _, rfl⟩
            simp
          rw [htree0, hdrop_all]; simp
        rw [← h1, hall_eq, List.filter_cons]
        cases first <;> simp
      omega
    ·
      have h5n : n + 4 * n = 5 * n := by omega
      simp_rw [h5n]
      change (∑ j ∈ Finset.range res.1.length, ((res.1.flatMap (·.inputs) ++ [res.2.1]).count (5 * n + j) - 1)) ≤ f
      rw [hGate_res, Nat.zero_add]
      have htree_le : (rest.filter (fun it => match it with | .tree _ => true | .drop _ => false)).length ≤ f := by
        have h1 : (allItems.filter (fun it => match it with | .tree _ => true | .drop _ => false)).length = treeItems.length := by
          simp only [allItems, List.filter_append, List.length_append]
          have htree_all : (treeItems.filter (fun it => match it with | .tree _ => true | .drop _ => false)) = treeItems := by
            apply List.filter_eq_self.mpr
            intro it hit
            rcases List.mem_map.mp hit with ⟨_, _, rfl⟩
            simp
          have hdrop0 : (dropItems.filter (fun it => match it with | .tree _ => true | .drop _ => false)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro it hit
            rcases List.mem_map.mp hit with ⟨_, _, rfl⟩
            simp
          rw [htree_all, hdrop0]; simp
        cases hti : treeItems with
        | nil =>
          have h0 : (allItems.filter (fun it => match it with | .tree _ => true | .drop _ => false)).length = 0 := by
            rw [h1, hti]; rfl
          rw [hall_eq, List.filter_cons] at h0
          cases first with
          | tree _ => simp at h0
          | drop _ =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h0
            omega
        | cons t0 ts =>
          have hfirst_tree : first = t0 := by
            have : first :: rest = t0 :: (ts ++ dropItems) := by
              rw [← hall_eq]; simp [allItems, hti]
            injection this
          rw [hall_eq, hfirst_tree, List.filter_cons] at h1
          have ht0_mem : t0 ∈ treeItems := by rw [hti]; exact List.mem_cons_self
          rcases List.mem_map.mp ht0_mem with ⟨_, _, rfl⟩
          simp only [↓reduceIte, List.length_cons] at h1
          have := htreeItems_len
          omega
      exact htree_le
    ·
      intro x i j
      set inp := List.ofFn (fun u => x u) ++ List.ofFn (fun v => B v i j)
      have hinp_len : inp.length = 5 * n := by simp [inp]; omega
      have hdata : ∀ u : Fin n, inp.getD u.val false = x u := by
        intro u
        rw [getD_append_left _ _ _ _ (by simp [u.isLt]), getD_ofFn _ _ _ u.isLt]
      have hqLeaf_inp : ∀ it ∈ allItems, ∀ u : Fin n, u ∈ it.verts →
          match it with
          | .tree T => inp.getD (n + 2 * u.val) false = (T.leafQuery i j false u).1 ∧
                       inp.getD (n + 2 * u.val + 1) false = (T.leafQuery i j false u).2
          | .drop _ => True := by
        intro it hit u hu
        have hu_lt := u.isLt
        cases it with
        | drop _ => trivial
        | tree T =>
          have hit_tree : Item.tree T ∈ treeItems := by
            rcases List.mem_append.mp hit with ht | hd
            · exact ht
            · rcases List.mem_map.mp hd with ⟨_, _, h⟩; cases h
          rcases List.mem_map.mp hit_tree with ⟨⟨k, hk⟩, _, hTeq⟩
          injection hTeq with hTeq'
          subst hTeq'
          have hu_cls : u ∈ cls k := by simpa [Item.verts, (htreeOf_spec k _).1] using hu
          have huk : u ∈ keep := (Finset.mem_filter.mp hu_cls).1
          have hcu : c u = k := (Finset.mem_filter.mp hu_cls).2
          have hlt1 : 2 * u.val < 4 * n := by omega
          have hlt2 : 2 * u.val + 1 < 4 * n := by omega
          constructor
          · rw [getD_append_right _ _ _ _ (by simp)]
            simp only [List.length_ofFn, Nat.add_sub_cancel_left]
            rw [getD_ofFn _ _ _ hlt1]
            simp only [B, show 2 * u.val < 2 * n by omega, ↓reduceDIte,
              show (2 * u.val) % 2 = 0 by omega, ↓reduceIte]
            have hu_eq : (⟨2 * u.val / 2, by omega⟩ : Fin n) = u := by
              apply Fin.ext; dsimp; omega
            rw [hu_eq]
            simp only [leafQ, dif_pos huk]
            subst hcu; rfl
          · rw [getD_append_right _ _ _ _ (by simp; omega)]
            simp only [List.length_ofFn, show n + 2 * u.val + 1 - n = 2 * u.val + 1 by omega]
            rw [getD_ofFn _ _ _ hlt2]
            simp only [B, show 2 * u.val + 1 < 2 * n by omega, ↓reduceDIte,
              show (2 * u.val + 1) % 2 ≠ 0 by omega, ↓reduceIte]
            have hu_eq : (⟨(2 * u.val + 1) / 2, by omega⟩ : Fin n) = u := by
              apply Fin.ext; dsimp; omega
            rw [hu_eq]
            simp only [leafQ, dif_pos huk]
            subst hcu; rfl
      have hqComb_inp : ∀ (idx : ℕ) (hidx : idx < rest.length),
          let U_prev := first.verts ∪ (rest.take idx).foldr (fun it acc => it.verts ∪ acc) ∅
          let V_cur := rest[idx].verts
          inp.getD (3 * n + 2 * (0 + idx)) false = (combineQueryMode E U_prev V_cur i j).1 ∧
          inp.getD (3 * n + 2 * (0 + idx) + 1) false = (combineQueryMode E U_prev V_cur i j).2 := by
        intro idx hidx
        have hidx_n : idx < n := by simp at hall_len_le; omega
        have hlt1 : 2 * n + 2 * idx < 4 * n := by omega
        have hlt2 : 2 * n + 2 * idx + 1 < 4 * n := by omega
        constructor
        · rw [getD_append_right _ _ _ _ (by simp; omega)]
          simp only [List.length_ofFn, show 3 * n + 2 * (0 + idx) - n = 2 * n + 2 * idx by omega]
          rw [getD_ofFn _ _ _ hlt1]
          simp only [B, show ¬ (2 * n + 2 * idx < 2 * n) by omega, ↓reduceDIte,
            show (2 * n + 2 * idx - 2 * n) % 2 = 0 by omega, ↓reduceIte,
            show (2 * n + 2 * idx - 2 * n) / 2 = idx by omega, combQ, dif_pos hidx]
        · rw [getD_append_right _ _ _ _ (by simp; omega)]
          simp only [List.length_ofFn, show 3 * n + 2 * (0 + idx) + 1 - n = 2 * n + 2 * idx + 1 by omega]
          rw [getD_ofFn _ _ _ hlt2]
          simp only [B, show ¬ (2 * n + 2 * idx + 1 < 2 * n) by omega, ↓reduceDIte,
            show (2 * n + 2 * idx + 1 - 2 * n) % 2 ≠ 0 by omega, ↓reduceIte,
            show (2 * n + 2 * idx + 1 - 2 * n) / 2 = idx by omega, combQ, dif_pos hidx]
      have hZ0_spec : targetVal E x i j first.verts ((C.wires inp).getD Z0 false) := by
        apply eval_item_at_offset E hE_irref hE_symm first hfirst_val 0 x i j C inp hinp_len hRB_res hdata
          (hqLeaf_inp first (hall_eq ▸ List.mem_cons_self))
        refine ⟨by simpa using hlen0_le, ?_⟩
        intro k hk
        simpa [gateAt, C] using hpref0 k hk
      have hfinal := foldl_combine_eval E hE_irref hE_symm x i j C inp hinp_len hRB_res hdata
        rest gs0 Z0 first.verts 0
        (fun it h => hall_valid it (List.mem_cons_of_mem _ h))
        hpw_cons.1 hpw_cons.2 (by simp at hall_len_le; omega)
        (fun it h => hqLeaf_inp it (hall_eq ▸ List.mem_cons_of_mem _ h))
        hqComb_inp ⟨le_rfl, fun _ _ => rfl⟩ hZ0_spec
      rw [hU_univ] at hfinal
      exact hfinal.1 ⟨Finset.mem_univ i, Finset.mem_univ j⟩

end Backward

end PEqualNP.Outside.L_lib_3125_aux

theorem PEqualNP.Outside.L_lib_3125 : (
  ∀ n : ℕ, 0 < n → ∀ E : Fin n → Fin n → Bool,
    (∀ i, E i i = false) → (∀ i j, E i j = E j i) →
    let can := fun (r f : ℕ) =>
      ∃ h : ℕ, ∃ A : Fin n → (Fin n → Bool) → Bool,
      ∃ B : Fin h → Fin n → Fin n → Bool, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.TopForm.IsAO2 (n+h) C ∧ C.output < n+h+C.size ∧
        let pins := C.gates.flatMap (fun g => g.inputs) ++ [C.output]
        (pins.filter (fun w => w < n)).length ≤ n+r ∧
        (Finset.range C.size).sum (fun j => pins.count (n+h+j) - 1) ≤ f ∧
        ∀ x : Fin n → Bool, ∀ i j : Fin n,
          C.eval (List.ofFn (fun u => A u x) ++ List.ofFn (fun v => B v i j)) =
            (if E i j then (x i && x j) else (x i || x j))
    ∀ r f : ℕ, can r f ↔ ∃ keep : Finset (Fin n), n ≤ keep.card + r ∧
      ∃ c : Fin n → Fin (f+1),
        ¬ ∃ i j u v : Fin n, i ∈ keep ∧ j ∈ keep ∧ u ∈ keep ∧ v ∈ keep ∧
          [i,j,u,v].Nodup ∧ c i = c j ∧ c j = c u ∧ c u = c v ∧
          E i j = true ∧ E j u = true ∧ E u v = true ∧
          E i u = false ∧ E i v = false ∧ E j v = false
  ) := by
  intro n hn E hE_irref hE_symm can r f
  constructor
  · exact PEqualNP.Outside.L_lib_3125_aux.forward_dir n hn E hE_irref hE_symm r f
  · exact PEqualNP.Outside.L_lib_3125_aux.backward_dir n hn E hE_irref hE_symm r f
