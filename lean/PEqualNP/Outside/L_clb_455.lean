import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_455

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def remap (m M : ℕ) (y : Fin M → Bool) (idx : ℕ) : ℕ :=
  if idx < m then idx
  else if h : idx < M then (if y ⟨idx, h⟩ = true then m else m + 1)
  else idx - M + m + 2

private def stepGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma length_foldl_step (gs : List Gate) (w : List Bool) :
    (gs.foldl stepGate w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons, ih, stepGate, List.length_append, List.length_nil]
    omega

private lemma getD_append_lt {α : Type} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getD_eq_getElem _ _ h,
      List.getElem_append_left h]

private lemma getD_append_ge {α : Type} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  by_cases hi : i < l₁.length + l₂.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; exact hi),
        List.getD_eq_getElem _ _ (by omega),
        List.getElem_append_right h]
  · rw [List.getD_eq_default _ _ (by rw [List.length_append]; omega),
        List.getD_eq_default _ _ (by omega)]

private lemma foldl_remap_inv (m M : ℕ) (hmM : m ≤ M) (y : Fin M → Bool)
    (gs : List Gate) (wC wD : List Bool)
    (hlenC : M ≤ wC.length) (hlenD : wD.length = wC.length - M + m + 2)
    (hinv : ∀ idx : ℕ, wD.getD (remap m M y idx) false = wC.getD idx false) :
    ∀ idx : ℕ,
      ((gs.map fun g => ⟨g.op, g.inputs.map (remap m M y)⟩).foldl stepGate wD).getD (remap m M y idx) false =
      (gs.foldl stepGate wC).getD idx false := by
  induction gs generalizing wC wD with
  | nil =>
    intro idx
    exact hinv idx
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih (stepGate wC g) (stepGate wD ⟨g.op, g.inputs.map (remap m M y)⟩)
    · simp only [stepGate, List.length_append, List.length_singleton]; omega
    · simp only [stepGate, List.length_append, List.length_singleton]; omega
    · intro idx
      have hval : (g.inputs.map (remap m M y)).map (fun i => wD.getD i false) =
          g.inputs.map (fun i => wC.getD i false) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro i _
        exact hinv i
      simp only [stepGate, hval]
      set v := g.op.eval (g.inputs.map fun i => wC.getD i false)
      by_cases hlt : idx < wC.length
      · have hrm_lt : remap m M y idx < wD.length := by
          unfold remap
          split_ifs <;> omega
        rw [getD_append_lt _ _ _ _ hrm_lt, getD_append_lt _ _ _ _ hlt]
        exact hinv idx
      · by_cases heq : idx = wC.length
        · subst heq
          have hrm_eq : remap m M y wC.length = wD.length := by
            unfold remap
            have h1 : ¬ wC.length < m := by omega
            have h2 : ¬ wC.length < M := by omega
            simp [h1, h2, hlenD]
          rw [hrm_eq, getD_append_ge _ _ _ _ le_rfl, getD_append_ge _ _ _ _ le_rfl]
          simp
        · have hgt : wC.length < idx := by omega
          have hrm_gt : wD.length < remap m M y idx := by
            unfold remap
            have h1 : ¬ idx < m := by omega
            have h2 : ¬ idx < M := by omega
            simp [h1, h2]; omega
          rw [List.getD_eq_default _ _ (by simp; omega),
              List.getD_eq_default _ _ (by simp; omega)]

private lemma edge_idx_lt_iff (i j w : ℕ) (hij : i < j) :
    j * (j - 1) / 2 + i < w * (w - 1) / 2 ↔ j < w := by
  constructor
  · intro hlt
    by_contra hge
    have hwj : w ≤ j := by omega
    have hmul : w * (w - 1) ≤ j * (j - 1) := Nat.mul_le_mul hwj (by omega)
    have hdiv : w * (w - 1) / 2 ≤ j * (j - 1) / 2 := Nat.div_le_div_right hmul
    omega
  · intro hjw
    have hle : j + 1 ≤ w := by omega
    have hstep : j * (j - 1) / 2 + j = (j + 1) * j / 2 := by
      have h1 : j * (j - 1) + 2 * j = (j + 1) * j := by
        cases j with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; ring
      have h2 : (j * (j - 1) + 2 * j) / 2 = j * (j - 1) / 2 + j := by
        rw [show 2 * j = j * 2 by ring, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      rw [← h2, h1]
    have hmono : (j + 1) * j / 2 ≤ w * (w - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hle (by omega))
    omega

private lemma exists_edge_pair (w b : ℕ) (hb : b < w * (w - 1) / 2) :
    ∃ i j : ℕ, i < j ∧ j < w ∧ j * (j - 1) / 2 + i = b := by
  induction w with
  | zero => simp at hb
  | succ k ih =>
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      have h1 : k * (k - 1) + 2 * k = (k + 1) * k := by
        cases k with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      have h2 : (k * (k - 1) + 2 * k) / 2 = k * (k - 1) / 2 + k := by
        rw [show 2 * k = k * 2 by ring, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      rw [← h2, h1]
    rw [show k + 1 - 1 = k by omega, htri] at hb
    by_cases hbk : b < k * (k - 1) / 2
    · obtain ⟨i, j, hij, hjk, heq⟩ := ih hbk
      exact ⟨i, j, hij, by omega, heq⟩
    · refine ⟨b - k * (k - 1) / 2, k, ?_, by omega, by omega⟩
      omega

end PEqualNP.Outside.L_clb_455

theorem PEqualNP.Outside.L_clb_455 : ∀ (N w k a s T : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (y : Fin (N * (N - 1) / 2) → Bool),
  2 ≤ k → w ≤ N →
  PEqualNP.MetaComplexity.FanInTwo C →
  (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
  C.size ≤ s →
  (∀ i j : ℕ, i < j → j < N → i < w → (List.ofFn y).getD (j * (j - 1) / 2 + i) false = false) →
  (Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) => y b = true)).card = a →
  ¬ (∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
      (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
  (∀ z : Fin (N * (N - 1) / 2) → Bool,
    a ≤ (Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) => z b = true)).card →
    (Finset.univ.filter (fun b : Fin (N * (N - 1) / 2) => z b = true)).card ≤ a + w * (w - 1) / 2 →
    (C.eval (List.ofFn z) = true ↔
      ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn z).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo D ∧
    (D.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T ∧
    D.size ≤ s + 2 ∧
    ∀ x : Fin (w * (w - 1) / 2) → Bool,
      (D.eval (List.ofFn x) = true ↔
        ∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  intro N w k a s T C y hk hwN hC hNot hSize hyZero hyCard hyNoClique hCeval
  let m := w * (w - 1) / 2
  let M := N * (N - 1) / 2
  have hmM : m ≤ M := Nat.div_le_div_right (Nat.mul_le_mul hwN (by omega))
  let cTrue : PEqualNP.CircuitLowerBounds.Gate := ⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩
  let cFalse : PEqualNP.CircuitLowerBounds.Gate := ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩
  let D : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨cTrue :: cFalse :: C.gates.map (fun g => ⟨g.op, g.inputs.map (PEqualNP.Outside.L_clb_455.remap m M y)⟩),
     PEqualNP.Outside.L_clb_455.remap m M y C.output⟩
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · -- FanInTwo D
    intro g hg
    simp only [D, List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | rfl | ⟨g0, hg0, rfl⟩
    · exact ⟨by simp [cTrue], by simp [cTrue]⟩
    · exact ⟨by simp [cFalse], by simp [cFalse]⟩
    · obtain ⟨hop, hlen⟩ := hC g0 hg0
      exact ⟨hop, by simpa using hlen⟩
  · -- NOT gate count
    have hfilt : (D.gates.filter (fun g => g.op.eval [true] = false)).length =
        (C.gates.filter (fun g => g.op.eval [true] = false)).length := by
      have hstep : D.gates.filter (fun g => g.op.eval [true] = false) =
          (C.gates.map (fun g => ⟨g.op, g.inputs.map (PEqualNP.Outside.L_clb_455.remap m M y)⟩)).filter
            (fun g => g.op.eval [true] = false) := by
        simp [D, cTrue, cFalse, PEqualNP.CircuitLowerBounds.GateOp.eval]
      rw [hstep, List.filter_map, List.length_map]
      rfl
    rw [hfilt]
    exact hNot
  · -- D.size <= s + 2
    simp only [PEqualNP.CircuitLowerBounds.Circuit.size, D, List.length_cons, List.length_map] at hSize ⊢
    omega
  · -- Functional equivalence for every x : Fin m -> Bool
    intro x
    let z : Fin M → Bool := fun b => if h : (b : ℕ) < m then x ⟨b.val, h⟩ else y b
    -- Show D.eval (List.ofFn x) = C.eval (List.ofFn z)
    have hDeval : D.eval (List.ofFn x) = C.eval (List.ofFn z) := by
      unfold PEqualNP.CircuitLowerBounds.Circuit.eval PEqualNP.CircuitLowerBounds.Circuit.wires
      dsimp only [D]
      rw [List.foldl_cons, List.foldl_cons]
      have hstart : PEqualNP.Outside.L_clb_455.stepGate
          (PEqualNP.Outside.L_clb_455.stepGate (List.ofFn x) cTrue) cFalse =
          List.ofFn x ++ [true, false] := by
        simp [PEqualNP.Outside.L_clb_455.stepGate, cTrue, cFalse, PEqualNP.CircuitLowerBounds.GateOp.eval]
      change ((C.gates.map fun g => ⟨g.op, g.inputs.map (PEqualNP.Outside.L_clb_455.remap m M y)⟩).foldl
          PEqualNP.Outside.L_clb_455.stepGate
          (PEqualNP.Outside.L_clb_455.stepGate (PEqualNP.Outside.L_clb_455.stepGate (List.ofFn x) cTrue) cFalse)).getD
          (PEqualNP.Outside.L_clb_455.remap m M y C.output) false =
        (C.gates.foldl PEqualNP.Outside.L_clb_455.stepGate (List.ofFn z)).getD C.output false
      rw [hstart]
      apply PEqualNP.Outside.L_clb_455.foldl_remap_inv m M hmM y C.gates (List.ofFn z) (List.ofFn x ++ [true, false])
      · simp [M]
      · simp [m]
      · intro idx
        unfold PEqualNP.Outside.L_clb_455.remap
        by_cases h1 : idx < m
        · simp only [h1, ↓reduceIte]
          rw [PEqualNP.Outside.L_clb_455.getD_append_lt _ _ _ _ (by simp; exact h1)]
          rw [List.getD_eq_getElem _ _ (by simp; exact h1),
              List.getD_eq_getElem _ _ (by simp; omega)]
          simp [z, h1]
        · by_cases h2 : idx < M
          · simp only [h1, h2, ↓reduceIte]
            rw [List.getD_eq_getElem (List.ofFn z) _ (by simp; exact h2)]
            simp only [List.getElem_ofFn, z, h1, ↓reduceDIte]
            cases hy_val : y ⟨idx, h2⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [PEqualNP.Outside.L_clb_455.getD_append_ge _ _ _ _ (by simp [m])]
              simp [m]
            · simp only [↓reduceIte]
              rw [PEqualNP.Outside.L_clb_455.getD_append_ge _ _ _ _ (by simp [m])]
              simp [m]
          · simp only [h1, h2, ↓reduceIte]
            rw [List.getD_eq_default (List.ofFn x ++ [true, false]) _ (by simp [m, M]),
                List.getD_eq_default (List.ofFn z) _ (by simp [M]; omega)]
    -- Show y b = false for all b < m
    have hy_lt_m : ∀ b : Fin M, (b : ℕ) < m → y b = false := by
      intro b hbm
      obtain ⟨i, j, hij, hjw, heq⟩ := PEqualNP.Outside.L_clb_455.exists_edge_pair w b.val hbm
      have h0 := hyZero i j hij (by omega) (by omega)
      rw [heq, List.getD_eq_getElem _ _ (by simp; exact b.isLt)] at h0
      simpa using h0
    -- Compute cardinality of true entries of z
    have hcard_bounds :
        a ≤ (Finset.univ.filter (fun b : Fin M => z b = true)).card ∧
        (Finset.univ.filter (fun b : Fin M => z b = true)).card ≤ a + m := by
      set Sy := Finset.univ.filter (fun b : Fin M => y b = true)
      set Sz := Finset.univ.filter (fun b : Fin M => z b = true)
      set Sx := Finset.univ.filter (fun b : Fin M => (b : ℕ) < m ∧ z b = true)
      have hsub : Sy ⊆ Sz := by
        intro b hb
        simp only [Sy, Sz, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have hge : ¬ (b : ℕ) < m := by
          intro hlt
          have := hy_lt_m b hlt
          rw [this] at hb; exact Bool.false_ne_true hb
        simp [z, hge, hb]
      have hdisj : Disjoint Sy Sx := by
        rw [Finset.disjoint_left]
        intro b hby hbx
        simp only [Sy, Sx, Finset.mem_filter, Finset.mem_univ, true_and] at hby hbx
        have := hy_lt_m b hbx.1
        rw [this] at hby; exact Bool.false_ne_true hby
      have hunion : Sz = Sy ∪ Sx := by
        ext b
        simp only [Sz, Sy, Sx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hbm : (b : ℕ) < m
        · constructor
          · intro hz; exact Or.inr ⟨hbm, hz⟩
          · rintro (hyb | ⟨_, hz⟩)
            · have := hy_lt_m b hbm; rw [this] at hyb; exact absurd hyb Bool.false_ne_true
            · exact hz
        · constructor
          · intro hz; left; simpa [z, hbm] using hz
          · rintro (hyb | ⟨hlt, _⟩)
            · simpa [z, hbm] using hyb
            · exact absurd hlt hbm
      have hSx_le : Sx.card ≤ m := by
        have h1 : Sx ⊆ Finset.univ.filter (fun b : Fin M => (b : ℕ) < m) := by
          intro b hb; simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb.1
        have h2 : (Finset.univ.filter (fun b : Fin M => (b : ℕ) < m)).card ≤ m := by
          calc (Finset.univ.filter (fun b : Fin M => (b : ℕ) < m)).card
              ≤ (Finset.range m).card := by
                apply Finset.card_le_card_of_injOn (fun b : Fin M => (b : ℕ))
                · intro b hb
                  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hb
                  simp only [Finset.coe_range, Set.mem_Iio]
                  exact hb
                · intro b₁ _ b₂ _ heq; exact Fin.ext heq
            _ = m := Finset.card_range m
        exact le_trans (Finset.card_le_card h1) h2
      rw [hunion, Finset.card_union_of_disjoint hdisj, hyCard]
      omega
    rw [hDeval, hCeval z hcard_bounds.1 hcard_bounds.2]
    -- Show clique in z on Fin N <-> clique in x on Fin w
    constructor
    · rintro ⟨K, hKcard, hKedges⟩
      have hall_lt : ∀ u ∈ K, (u : ℕ) < w := by
        by_contra hnot
        push Not at hnot
        obtain ⟨v, hvK, hvw⟩ := hnot
        by_cases hex : ∃ u ∈ K, (u : ℕ) < w
        · obtain ⟨u, huK, huw⟩ := hex
          have huv : (u : ℕ) < (v : ℕ) := by omega
          have hedge := hKedges u huK v hvK huv
          have hidx_lt : (v : ℕ) * ((v : ℕ) - 1) / 2 + (u : ℕ) < M :=
            (PEqualNP.Outside.L_clb_455.edge_idx_lt_iff u.val v.val N huv).2 v.isLt
          have hidx_ge : ¬ (v : ℕ) * ((v : ℕ) - 1) / 2 + (u : ℕ) < m := by
            rw [PEqualNP.Outside.L_clb_455.edge_idx_lt_iff u.val v.val w huv]; omega
          rw [List.getD_eq_getElem _ _ (by simp; exact hidx_lt)] at hedge
          simp only [List.getElem_ofFn, z, hidx_ge, ↓reduceDIte] at hedge
          have h0 := hyZero u.val v.val huv v.isLt huw
          rw [List.getD_eq_getElem _ _ (by simp; exact hidx_lt)] at h0
          simp only [List.getElem_ofFn] at h0
          rw [h0] at hedge
          exact Bool.false_ne_true hedge
        · push Not at hex
          apply hyNoClique
          refine ⟨K, hKcard, ?_⟩
          intro u huK v hvK huv
          have huw := hex u huK
          have hedge := hKedges u huK v hvK huv
          have hidx_lt : (v : ℕ) * ((v : ℕ) - 1) / 2 + (u : ℕ) < M :=
            (PEqualNP.Outside.L_clb_455.edge_idx_lt_iff u.val v.val N huv).2 v.isLt
          have hidx_ge : ¬ (v : ℕ) * ((v : ℕ) - 1) / 2 + (u : ℕ) < m := by
            rw [PEqualNP.Outside.L_clb_455.edge_idx_lt_iff u.val v.val w huv]; omega
          rw [List.getD_eq_getElem _ _ (by simp; exact hidx_lt)] at hedge ⊢
          simpa [z, hidx_ge] using hedge
      let Kw : Finset (Fin w) := K.attach.image (fun u => ⟨u.val.val, hall_lt u.val u.property⟩)
      refine ⟨Kw, ?_, ?_⟩
      · rw [Finset.card_image_of_injective]
        · simp [hKcard]
        · intro a₁ a₂ h
          apply Subtype.ext; apply Fin.ext
          simpa using congrArg Fin.val h
      · intro i hi j hj hij
        simp only [Kw, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hi hj
        obtain ⟨u, huK, rfl⟩ := hi
        obtain ⟨v, hvK, rfl⟩ := hj
        have hedge := hKedges u huK v hvK hij
        have hidx_ltm : (v : ℕ) * ((v : ℕ) - 1) / 2 + (u : ℕ) < m :=
          (PEqualNP.Outside.L_clb_455.edge_idx_lt_iff u.val v.val w hij).2 (hall_lt v hvK)
        have hidx_ltM : (v : ℕ) * ((v : ℕ) - 1) / 2 + (u : ℕ) < M := lt_of_lt_of_le hidx_ltm hmM
        rw [List.getD_eq_getElem _ _ (by simp; exact hidx_ltM)] at hedge
        rw [List.getD_eq_getElem _ _ (by simp; exact hidx_ltm)]
        simpa [z, hidx_ltm] using hedge
    · rintro ⟨Kw, hKcard, hKedges⟩
      let KN : Finset (Fin N) := Kw.image (Fin.castLE hwN)
      refine ⟨KN, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (Fin.castLE_injective hwN), hKcard]
      · intro i hi j hj hij
        simp only [KN, Finset.mem_image] at hi hj
        obtain ⟨u, huK, rfl⟩ := hi
        obtain ⟨v, hvK, rfl⟩ := hj
        have hedge := hKedges u huK v hvK hij
        have hidx_ltm : (v : ℕ) * ((v : ℕ) - 1) / 2 + (u : ℕ) < m :=
          (PEqualNP.Outside.L_clb_455.edge_idx_lt_iff u.val v.val w hij).2 v.isLt
        have hidx_ltM : (v : ℕ) * ((v : ℕ) - 1) / 2 + (u : ℕ) < M := lt_of_lt_of_le hidx_ltm hmM
        rw [List.getD_eq_getElem _ _ (by simp; exact hidx_ltm)] at hedge
        rw [List.getD_eq_getElem _ _ (by simp; exact hidx_ltM)]
        simpa [z, hidx_ltm] using hedge
