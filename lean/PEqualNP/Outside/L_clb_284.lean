import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_284

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma gateOp_eval_mono {op : GateOp} (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    {l1 l2 : List Bool} (hlen : l1.length = l2.length)
    (hle : ∀ i, i < l1.length → l1.getD i false = true → l2.getD i false = true) :
    op.eval l1 = true → op.eval l2 = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, id_eq]
    intro h1 b hb
    rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
    have hi1 : i < l1.length := by omega
    have hb1 : l1.getD i false = true := by
      rw [List.getD_eq_getElem _ _ hi1]
      exact h1 l1[i] (List.getElem_mem hi1)
    have hb2 := hle i hi1 hb1
    rwa [List.getD_eq_getElem _ _ hi] at hb2
  · simp only [GateOp.eval, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    rcases List.mem_iff_getElem.mp hb with ⟨i, hi, hbi⟩
    have hi2 : i < l2.length := by omega
    have hb1 : l1.getD i false = true := by
      rw [List.getD_eq_getElem _ _ hi]; exact hbi
    have hb2 := hle i hi hb1
    rw [List.getD_eq_getElem _ _ hi2] at hb2
    exact ⟨l2[i], List.getElem_mem hi2, hb2⟩

lemma foldl_wires_length (gs : List Gate) (w : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).length =
      w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp only [List.length_append, List.length_singleton]
    omega

lemma foldl_wires_mono (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    {w1 w2 : List Bool} (hlen : w1.length = w2.length)
    (hle : ∀ i, w1.getD i false = true → w2.getD i false = true) :
    ∀ i,
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) w1).getD i false = true →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) w2).getD i false = true := by
  induction gs generalizing w1 w2 with
  | nil => exact hle
  | cons g gs ih =>
    simp only [List.foldl_cons]
    apply ih (fun g' hg' => hmono g' (List.mem_cons_of_mem g hg'))
    · simp only [List.length_append, List.length_singleton, hlen]
    · intro i hi
      by_cases hlt : i < w1.length
      · have hlt2 : i < w2.length := by omega
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt] at hi
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt2]
        have := hle i (by rwa [List.getD_eq_getElem _ _ hlt])
        rwa [List.getD_eq_getElem _ _ hlt2] at this
      · by_cases heq : i = w1.length
        · subst heq
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)] at hi
          simp only [Nat.sub_self, List.getElem_cons_zero] at hi
          rw [List.getD_eq_getElem _ _ (by simp; omega),
              List.getElem_append_right (by omega)]
          simp only [show w1.length - w2.length = 0 by omega, List.getElem_cons_zero]
          refine gateOp_eval_mono (hmono g List.mem_cons_self) ?_ ?_ hi
          · simp
          · intro j hj hgj
            simp only [List.length_map] at hj
            rw [List.getD_eq_getElem _ _ (by simp; exact hj), List.getElem_map] at hgj
            rw [List.getD_eq_getElem _ _ (by simp; exact hj), List.getElem_map]
            exact hle _ hgj
        · exfalso
          have hge : (w1 ++ [g.op.eval (g.inputs.map fun j => w1.getD j false)]).length ≤ i := by
            simp; omega
          rw [List.getD_eq_default _ _ hge] at hi
          cases hi

lemma eval_mono {C : Circuit} (hC : Monotone2 C) {x1 x2 : List Bool}
    (hlen : x1.length = x2.length)
    (hle : ∀ i, x1.getD i false = true → x2.getD i false = true) :
    C.eval x1 = true → C.eval x2 = true := by
  exact foldl_wires_mono C.gates (fun g hg => (hC g hg).1) hlen hle C.output

lemma foldl_wires_prefix (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) w).getD i false =
      w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (w ++ [_]) (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
        List.getD_eq_getElem _ _ hi]

def shiftWire (n S i : ℕ) : ℕ := if i < n then i else i + S

def shiftGate (n S : ℕ) (g : Gate) : Gate :=
  { op := g.op, inputs := g.inputs.map (shiftWire n S) }

lemma foldl_wires_shift (n : ℕ) (gs : List Gate) (x ext : List Bool) (hx : x.length = n)
    (w0 : List Bool) (hw0_len : w0.length = n) (hw0_eq : ∀ i < n, w0.getD i false = x.getD i false) :
    let W1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) w0
    let W2 := (gs.map (shiftGate n ext.length)).foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) (x ++ ext)
    (∀ i < n, W2.getD i false = x.getD i false) ∧
    (∀ j < gs.length, W2.getD (n + ext.length + j) false = W1.getD (n + j) false) := by

  suffices hgen : ∀ (gs : List Gate) (p : List Bool),
      let W1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) (w0 ++ p)
      let W2 := (gs.map (shiftGate n ext.length)).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) (x ++ ext ++ p)
      W1.length = n + p.length + gs.length ∧
      W2.length = n + ext.length + p.length + gs.length ∧
      (∀ i < n, W2.getD i false = W1.getD i false) ∧
      (∀ j < p.length + gs.length, W2.getD (n + ext.length + j) false = W1.getD (n + j) false) by
    have h := hgen gs []
    simp only [List.append_nil, List.length_nil, zero_add] at h
    refine ⟨?_, h.2.2.2⟩
    intro i hi
    rw [h.2.2.1 i hi, foldl_wires_prefix gs w0 i (by omega), hw0_eq i hi]
  intro gs'
  induction gs' with
  | nil =>
    intro p
    simp only [List.map_nil, List.foldl_nil, List.length_append, List.length_nil, add_zero, hx, hw0_len]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · intro i hi
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by omega),
          List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]
      have h1 := hw0_eq i hi
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h1
      exact h1.symm
    · intro j hj
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
      congr 1; simp [hx, hw0_len]
  | cons g gs ih =>
    intro p
    simp only [List.map_cons, List.foldl_cons, List.length_cons]
    have hval :
        (shiftGate n ext.length g).op.eval
          ((shiftGate n ext.length g).inputs.map fun i => (x ++ ext ++ p).getD i false) =
        g.op.eval (g.inputs.map fun i => (w0 ++ p).getD i false) := by
      dsimp only [shiftGate]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp_apply, shiftWire]
      split_ifs with hi
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by omega),
            List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]
        have h1 := hw0_eq i hi
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h1
        exact h1.symm
      · by_cases hlt : i < n + p.length
        · have hidx : i - n < p.length := by omega
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
          congr 1; simp [hx, hw0_len]; omega
        · rw [List.getD_eq_default _ _ (by simp [hx]; omega),
              List.getD_eq_default _ _ (by simp [hw0_len]; omega)]
    rw [hval]
    set v := g.op.eval (g.inputs.map fun i => (w0 ++ p).getD i false)
    have h1 : w0 ++ p ++ [v] = w0 ++ (p ++ [v]) := List.append_assoc _ _ _
    have h2 : x ++ ext ++ p ++ [v] = x ++ ext ++ (p ++ [v]) := List.append_assoc _ _ _
    rw [h1, h2]
    have hres := ih (p ++ [v])
    simp only [List.length_append, List.length_singleton] at hres
    refine ⟨by omega, by omega, hres.2.2.1, ?_⟩
    intro j hj
    exact hres.2.2.2 j (by omega)

def andCirc (n : ℕ) (C D : Circuit) : Circuit :=
  if C.output < n + C.size ∧ D.output < n + D.size then
    { gates := C.gates ++ D.gates.map (shiftGate n C.size) ++
        [{ op := .and, inputs := [C.output, shiftWire n C.size D.output] }],
      output := n + C.size + D.size }
  else
    { gates := [], output := n }

lemma andCirc_mono (n : ℕ) {C D : Circuit} (hC : Monotone2 C) (hD : Monotone2 D) :
    Monotone2 (andCirc n C D) := by
  unfold andCirc
  split_ifs with h
  · intro g hg
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with (hg | ⟨g', hg', rfl⟩) | rfl
    · exact hC g hg
    · exact ⟨(hD g' hg').1, by simpa [shiftGate] using (hD g' hg').2⟩
    · simp
  · intro g hg; simp at hg

lemma andCirc_size (n : ℕ) (C D : Circuit) :
    (andCirc n C D).size ≤ C.size + D.size + 1 := by
  unfold andCirc Circuit.size
  split_ifs
  · simp; omega
  · simp

lemma andCirc_eval (n : ℕ) (C D : Circuit) (x : List Bool) (hx : x.length = n) :
    (andCirc n C D).eval x = (C.eval x && D.eval x) := by
  unfold andCirc
  split_ifs with h
  · rcases h with ⟨hCo, hDo⟩
    conv_lhs => unfold Circuit.eval Circuit.wires; dsimp only
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set WC := C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
    have hWC_len : WC.length = n + C.size := by
      have := foldl_wires_length C.gates x
      simpa [WC, Circuit.size, hx] using this
    have hWC_pref : ∀ i < n, WC.getD i false = x.getD i false := by
      intro i hi
      exact foldl_wires_prefix C.gates x i (by omega)
    have hWC_split : ∃ ext : List Bool, WC = x ++ ext ∧ ext.length = C.size := by
      refine ⟨WC.drop n, ?_, ?_⟩
      · apply List.ext_getElem
        · simp [hx, hWC_len]
        · intro i h1 h2
          by_cases hi : i < n
          · rw [List.getElem_append_left (by omega)]
            have hp := hWC_pref i hi
            rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (by omega)] at hp
          · rw [List.getElem_append_right (by omega), List.getElem_drop]
            congr 1; omega
      · simp [hWC_len]
    rcases hWC_split with ⟨ext, hWC_eq, hext_len⟩
    set WCD := (D.gates.map (shiftGate n C.size)).foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) WC
    have hWCD_len : WCD.length = n + C.size + D.size := by
      have := foldl_wires_length (D.gates.map (shiftGate n C.size)) WC
      simp only [List.length_map] at this
      simpa [WCD, Circuit.size, hWC_len] using this
    rw [List.getD_eq_getElem _ _ (by simp [hWCD_len]),
        List.getElem_append_right (by omega)]
    simp only [hWCD_len, Nat.sub_self, List.getElem_cons_zero, List.map_cons, List.map_nil,
      GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    have hC_out : WCD.getD C.output false = C.eval x := by
      exact foldl_wires_prefix _ WC C.output (by omega)
    have hD_out : WCD.getD (shiftWire n C.size D.output) false = D.eval x := by
      have hsh := foldl_wires_shift n D.gates x ext hx x hx (fun _ _ => rfl)
      have hWCD_eq : WCD = (D.gates.map (shiftGate n ext.length)).foldl
          (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (x ++ ext) := by
        simp only [WCD, hWC_eq, hext_len]
      rw [hWCD_eq]
      dsimp only [shiftWire]
      split_ifs with hlt
      · rw [hsh.1 D.output hlt]
        exact (foldl_wires_prefix D.gates x D.output (by omega)).symm
      · have hj : D.output - n < D.gates.length := by
          simp only [Circuit.size] at hDo; omega
        have hidx : D.output + C.size = n + ext.length + (D.output - n) := by omega
        rw [hidx, hsh.2 (D.output - n) hj]
        congr 1; omega
    rw [hC_out, hD_out]
  · conv_lhs => unfold Circuit.eval Circuit.wires
    simp only [List.foldl_nil]
    rw [List.getD_eq_default _ _ (by omega)]
    have hnot : ¬ C.output < n + C.size ∨ ¬ D.output < n + D.size := not_and_or.mp h
    rcases hnot with hC | hD
    · have hlenC : (C.wires x).length = n + C.size := by
        simpa [Circuit.wires, Circuit.size, hx] using foldl_wires_length C.gates x
      have hCe : C.eval x = false := List.getD_eq_default _ _ (by omega)
      simp [hCe]
    · have hlenD : (D.wires x).length = n + D.size := by
        simpa [Circuit.wires, Circuit.size, hx] using foldl_wires_length D.gates x
      have hDe : D.eval x = false := List.getD_eq_default _ _ (by omega)
      simp [hDe]

def andList (n : ℕ) (h : Circuit) : List Circuit → Circuit
  | [] => h
  | d :: ds => andList n (andCirc n h d) ds

lemma andList_mono (n : ℕ) (h : Circuit) (ds : List Circuit)
    (hh : Monotone2 h) (hds : ∀ d ∈ ds, Monotone2 d) :
    Monotone2 (andList n h ds) := by
  induction ds generalizing h with
  | nil => exact hh
  | cons d ds ih =>
    exact ih (andCirc n h d)
      (andCirc_mono n hh (hds d List.mem_cons_self))
      (fun d' hd' => hds d' (List.mem_cons_of_mem d hd'))

lemma andList_size (n : ℕ) (h : Circuit) (ds : List Circuit) :
    (andList n h ds).size ≤ h.size + (ds.map Circuit.size).sum + ds.length := by
  induction ds generalizing h with
  | nil => simp [andList]
  | cons d ds ih =>
    simp only [andList, List.map_cons, List.sum_cons, List.length_cons]
    have h1 := ih (andCirc n h d)
    have h2 := andCirc_size n h d
    omega

lemma andList_eval (n : ℕ) (h : Circuit) (ds : List Circuit) (x : List Bool) (hx : x.length = n) :
    (andList n h ds).eval x = true ↔ (h.eval x = true ∧ ∀ d ∈ ds, d.eval x = true) := by
  induction ds generalizing h with
  | nil => simp [andList]
  | cons d ds ih =>
    simp only [andList, List.mem_cons, forall_eq_or_imp]
    rw [ih (andCirc n h d), andCirc_eval n h d x hx, Bool.and_eq_true]
    tauto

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
          split_ifs with h0 <;> simp [h0]
        · intro i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
          split_ifs with h0
          · simp [Fin.succ_ne_zero]
          · simp
      rw [hunion, Finset.card_union_of_disjoint]
      · rw [Finset.card_map]; split_ifs <;> simp
      · rw [Finset.disjoint_left]; intro e he1 he2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at he1
        rcases he1 with ⟨i, _, rfl⟩
        split_ifs at he2 with h0
        · simp only [Finset.mem_singleton] at he2; exact Fin.succ_ne_zero i he2
        · simp at he2
    rw [hcard, ih (fun i => x i.succ)]
    cases hx : x 0 <;> simp

lemma two_mul_tri (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  rcases Nat.even_mul_pred_self m with ⟨t, ht⟩; omega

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

lemma pair_edge_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : j1 * (j1 - 1) / 2 + i1 = j2 * (j2 - 1) / 2 + i2) : i1 = i2 ∧ j1 = j2 := by
  have ht1 := two_mul_tri j1
  have ht2 := two_mul_tri j2
  have hstep : ∀ m : ℕ, 1 ≤ m → m * (m - 1) + 2 * m = (m + 1) * m := by
    intro m hm; cases m with | zero => omega | succ n => simp only [Nat.add_sub_cancel]; ring
  have hj : j1 = j2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hprod : (j1 + 1) * j1 ≤ j2 * (j2 - 1) := Nat.mul_le_mul hlt (by omega)
      have hs := hstep j1 (by omega)
      omega
    · have hprod : (j2 + 1) * j2 ≤ j1 * (j1 - 1) := Nat.mul_le_mul hgt (by omega)
      have hs := hstep j2 (by omega)
      omega
  subst hj; exact ⟨by omega, rfl⟩

end PEqualNP.Outside.L_clb_284

theorem PEqualNP.Outside.L_clb_284 :
  ∀ (v k a w : ℕ) (h : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 h → k*(k-1)/2 ≤ a →
    let K := (fun (x : Fin (v * (v - 1) / 2) → Bool) => ∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)
    let wt := fun x : Fin (v * (v - 1) / 2) → Bool => (List.ofFn x).count true
    let bad := fun x : Fin (v * (v - 1) / 2) → Bool => a < wt x ∧ wt x ≤ a+w ∧ ¬ K x ∧ h.eval (List.ofFn x) = true
    (∀ x, wt x = a → (h.eval (List.ofFn x) = true ↔ K x)) →
    ∀ ds : List PEqualNP.CircuitLowerBounds.Circuit, (∀ d ∈ ds, PEqualNP.MetaComplexity.Monotone2 d) →
    (∀ d ∈ ds, ∀ x, a ≤ wt x → wt x ≤ a+w → K x → d.eval (List.ofFn x) = true) →
    (∀ y, bad y → (∀ z, bad z → (∀ e, y e = true → z e = true) → z = y) → ∃ d ∈ ds, d.eval (List.ofFn y) = false) →
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ h.size + (ds.map PEqualNP.CircuitLowerBounds.Circuit.size).sum + ds.length ∧
    ∀ x, a ≤ wt x → wt x ≤ a+w → (C.eval (List.ofFn x) = true ↔ K x) := by
  intro v k a w h hh hka K wt bad hlayer ds hds_mono hds_yes hds_sep
  let N := v * (v - 1) / 2
  refine ⟨PEqualNP.Outside.L_clb_284.andList N h ds,
    PEqualNP.Outside.L_clb_284.andList_mono N h ds hh hds_mono,
    PEqualNP.Outside.L_clb_284.andList_size N h ds, ?_⟩
  intro x hax hxw
  rw [PEqualNP.Outside.L_clb_284.andList_eval N h ds (List.ofFn x) List.length_ofFn]
  have hofFn_mono : ∀ {x1 x2 : Fin N → Bool}, (∀ e, x1 e = true → x2 e = true) →
      ∀ i, (List.ofFn x1).getD i false = true → (List.ofFn x2).getD i false = true := by
    intro x1 x2 hle i hi
    by_cases hlt : i < N
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn] at hi
      rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
      exact hle ⟨i, hlt⟩ hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
      cases hi
  constructor
  · rintro ⟨hhx, hdsx⟩
    by_contra hnoK
    by_cases heqa : wt x = a
    · exact hnoK ((hlayer x heqa).mp hhx)
    · have hbadx : bad x := ⟨by omega, hxw, hnoK, hhx⟩

      classical
      let U : Finset (Fin N → Bool) :=
        Finset.univ.filter (fun z => bad z ∧ ∀ e, x e = true → z e = true)
      have hUne : U.Nonempty := ⟨x, by simp [U, hbadx]⟩
      rcases Finset.exists_max_image U wt hUne with ⟨y, hyU, hyMax⟩
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hyU
      rcases hyU with ⟨hbady, hxy⟩
      have hymax : ∀ z, bad z → (∀ e, y e = true → z e = true) → z = y := by
        intro z hbadz hyz
        have hzU : z ∈ U := by
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hbadz, fun e he => hyz e (hxy e he)⟩
        have hwt_le : wt z ≤ wt y := hyMax z hzU
        let Ay := Finset.univ.filter (fun e : Fin N => y e = true)
        let Az := Finset.univ.filter (fun e : Fin N => z e = true)
        have hsub : Ay ⊆ Az := by
          intro e he
          simp only [Ay, Az, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact hyz e he
        have hcard : Az.card ≤ Ay.card := by
          simpa [wt, Ay, Az, PEqualNP.Outside.L_clb_284.count_ofFn_eq_card_filter] using hwt_le
        have heqA : Ay = Az := Finset.eq_of_subset_of_card_le hsub hcard
        funext e
        have hmem : e ∈ Ay ↔ e ∈ Az := by rw [heqA]
        simp only [Ay, Az, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases hye : y e <;> cases hze : z e <;> simp_all
      rcases hds_sep y hbady hymax with ⟨d, hd_mem, hd_false⟩
      have hd_true : d.eval (List.ofFn x) = true := hdsx d hd_mem
      have hd_y : d.eval (List.ofFn y) = true :=
        PEqualNP.Outside.L_clb_284.eval_mono (hds_mono d hd_mem) (by simp) (hofFn_mono hxy) hd_true
      rw [hd_false] at hd_y
      cases hd_y
  · intro hKx
    refine ⟨?_, fun d hd => hds_yes d hd x hax hxw hKx⟩

    rcases hKx with ⟨S, hScard, hSedge⟩
    let Ex : Finset (Fin N) := Finset.univ.filter (fun e : Fin N => x e = true)
    let Es : Finset (Fin N) :=
      ((S ×ˢ S).filter (fun p => p.1.val < p.2.val)).attach.image
        (fun p => ⟨p.1.2.val * (p.1.2.val - 1) / 2 + p.1.1.val, by
          have hp := p.2
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          exact PEqualNP.Outside.L_clb_284.edge_lt_choose2 hp.2 p.1.2.isLt⟩)
    have hEs_sub : Es ⊆ Ex := by
      intro e he
      simp only [Es, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
      rcases he with ⟨⟨i, j⟩, hp, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      have hget := hSedge i hp.1.1 j hp.1.2 hp.2
      have hltN : j.val * (j.val - 1) / 2 + i.val < N :=
        PEqualNP.Outside.L_clb_284.edge_lt_choose2 hp.2 j.isLt
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hltN), List.getElem_ofFn] at hget
      simp only [Ex, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hget
    have hEs_card : Es.card ≤ k * (k - 1) / 2 := by
      have hpairs_card : ((S ×ˢ S).filter (fun p => p.1.val < p.2.val)).card = k * (k - 1) / 2 := by
        have h2 : 2 * ((S ×ˢ S).filter (fun p => p.1.val < p.2.val)).card = k * (k - 1) := by
          let A := (S ×ˢ S).filter (fun p => p.1.val < p.2.val)
          let B := (S ×ˢ S).filter (fun p => p.2.val < p.1.val)
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]; intro p h1 h2
            simp only [A, B, Finset.mem_filter] at h1 h2; omega
          have hAB : A.card = B.card := by
            refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
            · intro p hp; simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
              exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
            · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
            · intro p hp; simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
              exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
          have hunion : A ∪ B = (S ×ˢ S).filter (fun p => p.1 ≠ p.2) := by
            ext ⟨i, j⟩
            simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
            constructor
            · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩)
              · exact ⟨h, fun heq => by rw [heq] at hlt; omega⟩
              · exact ⟨h, fun heq => by rw [heq] at hgt; omega⟩
            · rintro ⟨h, hne⟩
              rcases lt_or_gt_of_ne (fun hval => hne (Fin.ext hval)) with hlt | hgt
              · exact Or.inl ⟨h, hlt⟩
              · exact Or.inr ⟨h, hgt⟩
          have hdiag : ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card + S.card = (S ×ˢ S).card := by
            have hd : Disjoint ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)) (S.image (fun u => (u, u))) := by
              rw [Finset.disjoint_left]; intro p h1 h2
              simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
              rcases h2 with ⟨u, _, rfl⟩; exact h1.2 rfl
            have hu : (S ×ˢ S).filter (fun p => p.1 ≠ p.2) ∪ S.image (fun u => (u, u)) = S ×ˢ S := by
              ext ⟨i, j⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij, Ne.symm hij]
            have himg : (S.image (fun u => (u, u))).card = S.card :=
              Finset.card_image_of_injective S (fun u1 u2 heq => (Prod.mk.inj heq).1)
            rw [← himg, ← Finset.card_union_of_disjoint hd, hu]
          have hprod : (S ×ˢ S).card = k * k := by rw [Finset.card_product, hScard]
          have hunion_card : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
          rw [hunion] at hunion_card
          have hkk : k * k = k * (k - 1) + k := by
            cases k with | zero => simp | succ n => simp only [Nat.add_sub_cancel]; ring
          dsimp only [A] at hunion_card hAB
          omega
        omega
      calc Es.card ≤ ((S ×ˢ S).filter (fun p => p.1.val < p.2.val)).attach.card := Finset.card_image_le
        _ = ((S ×ˢ S).filter (fun p => p.1.val < p.2.val)).card := Finset.card_attach
        _ = k * (k - 1) / 2 := hpairs_card
    have hEx_card : a ≤ Ex.card := by
      simpa [wt, Ex, PEqualNP.Outside.L_clb_284.count_ofFn_eq_card_filter] using hax
    have hdiff_le : a - Es.card ≤ (Ex \ Es).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEs_sub]; omega
    rcases Finset.exists_subset_card_eq hdiff_le with ⟨R, hRsub, hRcard⟩
    let E0 : Finset (Fin N) := Es ∪ R
    have hdisj_ER : Disjoint Es R :=
      Finset.disjoint_of_subset_right hRsub Finset.disjoint_sdiff
    have hE0_card : E0.card = a := by
      rw [Finset.card_union_of_disjoint hdisj_ER, hRcard]; omega
    have hE0_sub : E0 ⊆ Ex := Finset.union_subset hEs_sub (hRsub.trans Finset.sdiff_subset)
    let x0 : Fin N → Bool := fun e => decide (e ∈ E0)
    have hx0_le : ∀ e, x0 e = true → x e = true := by
      intro e he
      simp only [x0, decide_eq_true_eq] at he
      have := hE0_sub he
      simpa [Ex] using this
    have hx0_wt : wt x0 = a := by
      dsimp only [wt]
      rw [PEqualNP.Outside.L_clb_284.count_ofFn_eq_card_filter]
      have hfilt : Finset.univ.filter (fun e : Fin N => x0 e = true) = E0 := by
        ext e; simp [x0]
      rw [hfilt, hE0_card]
    have hx0_K : K x0 := by
      refine ⟨S, hScard, ?_⟩
      intro i hi j hj hij
      have hltN : j.val * (j.val - 1) / 2 + i.val < N :=
        PEqualNP.Outside.L_clb_284.edge_lt_choose2 hij j.isLt
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hltN), List.getElem_ofFn]
      simp only [x0, decide_eq_true_eq]
      apply Finset.mem_union_left
      simp only [Es, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨(i, j), by simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hi, hj⟩, hij⟩, rfl⟩
    have hhx0 : h.eval (List.ofFn x0) = true := (hlayer x0 hx0_wt).mpr hx0_K
    exact PEqualNP.Outside.L_clb_284.eval_mono hh (by simp [N]) (hofFn_mono hx0_le) hhx0
