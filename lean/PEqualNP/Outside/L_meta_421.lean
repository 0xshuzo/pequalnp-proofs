import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_421_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def vec {n : ℕ} (I : Finset (Fin n)) : List Bool :=
  List.ofFn (fun i : Fin n => decide (i ∈ I))

def stepWires (gs : List Gate) (w0 : List Bool) : List Bool :=
  gs.foldl (fun w gt => w ++ [gt.op.eval (gt.inputs.map fun i => w.getD i false)]) w0

def bareStep {n : ℕ} (bs : List (Finset (Fin n))) (gt : Gate) : List (Finset (Fin n)) :=
  match gt.op with
  | GateOp.or => bs ++ [gt.inputs.foldl (fun acc i => acc ∪ bs.getD i ∅) ∅]
  | _ => bs ++ [∅]

def bareSets (n : ℕ) (gs : List Gate) : List (Finset (Fin n)) :=
  gs.foldl bareStep (List.ofFn (fun i : Fin n => ({i} : Finset (Fin n))))

def orGateStep (n : ℕ) (os : List (Finset ℕ)) (gt : Gate) : List (Finset ℕ) :=
  match gt.op with
  | GateOp.or => os ++ [gt.inputs.foldl (fun acc i => acc ∪ os.getD i ∅) ∅]
  | GateOp.and => os ++ [{os.length - n}]
  | _ => os ++ [∅]

def orGateSets (n : ℕ) (gs : List Gate) : List (Finset ℕ) :=
  gs.foldl (orGateStep n) (List.replicate n ∅)

lemma mem_foldl_union {α : Type*} [DecidableEq α] (l : List ℕ) (f : ℕ → Finset α)
    (init : Finset α) (x : α) :
    x ∈ l.foldl (fun acc i => acc ∪ f i) init ↔ x ∈ init ∨ ∃ i ∈ l, x ∈ f i := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨i, hi, hxi⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, h⟩
      · exact Or.inr ⟨i, Or.inr hi, hxi⟩
    · rintro (h | ⟨i, rfl | hi, hxi⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hxi)
      · exact Or.inr ⟨i, hi, hxi⟩

lemma getD_append_single {α : Type*} (l : List α) (b d : α) (k : ℕ) :
    (l ++ [b]).getD k d = if k < l.length then l.getD k d else if k = l.length then b else d := by
  by_cases h1 : k < l.length
  · simp [h1, List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · by_cases h2 : k = l.length
    · subst h2; simp [List.getD_eq_getElem?_getD]
    · have hlen : (l ++ [b]).length ≤ k := by simp; omega
      simp [h1, h2, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

lemma stepWires_append (gs₁ gs₂ : List Gate) (w0 : List Bool) :
    stepWires (gs₁ ++ gs₂) w0 = stepWires gs₂ (stepWires gs₁ w0) := by
  simp [stepWires, List.foldl_append]

lemma stepWires_singleton (gt : Gate) (w0 : List Bool) :
    stepWires [gt] w0 = w0 ++ [gt.op.eval (gt.inputs.map fun i => w0.getD i false)] := rfl

lemma stepWires_len (gs : List Gate) (w0 : List Bool) :
    (stepWires gs w0).length = w0.length + gs.length := by
  induction gs generalizing w0 with
  | nil => simp [stepWires]
  | cons gt rest ih =>
    simp only [stepWires, List.foldl_cons]
    have h := ih (w0 ++ [gt.op.eval (gt.inputs.map fun i => w0.getD i false)])
    simp only [stepWires, List.length_append, List.length_singleton] at h
    rw [h, List.length_cons]; omega

lemma bareStep_len {n : ℕ} (bs : List (Finset (Fin n))) (gt : Gate) :
    (bareStep bs gt).length = bs.length + 1 := by
  cases hop : gt.op <;> simp [bareStep, hop]

lemma orGateStep_len (n : ℕ) (os : List (Finset ℕ)) (gt : Gate) :
    (orGateStep n os gt).length = os.length + 1 := by
  cases hop : gt.op <;> simp [orGateStep, hop]

lemma getD_bareStep_lt {n : ℕ} (bs : List (Finset (Fin n))) (gt : Gate) (idx : ℕ)
    (hlt : idx < bs.length) :
    (bareStep bs gt).getD idx ∅ = bs.getD idx ∅ := by
  cases hop : gt.op <;> simp only [bareStep, hop, getD_append_single, hlt, ↓reduceIte]

lemma getD_bareStep_gt {n : ℕ} (bs : List (Finset (Fin n))) (gt : Gate) (idx : ℕ)
    (hlt : ¬ idx < bs.length) (hne : idx ≠ bs.length) :
    (bareStep bs gt).getD idx ∅ = ∅ := by
  cases hop : gt.op <;> simp only [bareStep, hop, getD_append_single, hlt, hne, ↓reduceIte]

lemma getD_orGateStep_lt (n : ℕ) (os : List (Finset ℕ)) (gt : Gate) (idx : ℕ)
    (hlt : idx < os.length) :
    (orGateStep n os gt).getD idx ∅ = os.getD idx ∅ := by
  cases hop : gt.op <;> simp only [orGateStep, hop, getD_append_single, hlt, ↓reduceIte]

lemma getD_orGateStep_gt (n : ℕ) (os : List (Finset ℕ)) (gt : Gate) (idx : ℕ)
    (hlt : ¬ idx < os.length) (hne : idx ≠ os.length) :
    (orGateStep n os gt).getD idx ∅ = ∅ := by
  cases hop : gt.op <;> simp only [orGateStep, hop, getD_append_single, hlt, hne, ↓reduceIte]

lemma bareSets_len (n : ℕ) (gs : List Gate) :
    (bareSets n gs).length = n + gs.length := by
  unfold bareSets
  suffices ∀ (init : List (Finset (Fin n))) (l : List Gate),
      (l.foldl bareStep init).length = init.length + l.length by
    simpa using this (List.ofFn fun i : Fin n => ({i} : Finset (Fin n))) gs
  intro init l
  induction l generalizing init with
  | nil => simp
  | cons gt rest ih =>
    simp only [List.foldl_cons, ih, bareStep_len, List.length_cons]; omega

lemma orGateSets_len (n : ℕ) (gs : List Gate) :
    (orGateSets n gs).length = n + gs.length := by
  unfold orGateSets
  suffices ∀ (init : List (Finset ℕ)) (l : List Gate),
      (l.foldl (orGateStep n) init).length = init.length + l.length by
    simpa using this (List.replicate n ∅) gs
  intro init l
  induction l generalizing init with
  | nil => simp
  | cons gt rest ih =>
    simp only [List.foldl_cons, ih, orGateStep_len, List.length_cons]; omega

lemma bareSets_append (n : ℕ) (gs₁ gs₂ : List Gate) :
    bareSets n (gs₁ ++ gs₂) = gs₂.foldl bareStep (bareSets n gs₁) := by
  simp [bareSets, List.foldl_append]

lemma getD_stepWires_prefix (gs₁ gs₂ : List Gate) (w0 : List Bool) (idx : ℕ)
    (hidx : idx < w0.length + gs₁.length) :
    (stepWires (gs₁ ++ gs₂) w0).getD idx false = (stepWires gs₁ w0).getD idx false := by
  rw [stepWires_append]
  have hlen : idx < (stepWires gs₁ w0).length := by rw [stepWires_len]; exact hidx
  generalize stepWires gs₁ w0 = w at hlen ⊢
  induction gs₂ generalizing w with
  | nil => rfl
  | cons gt rest ih =>
    simp only [stepWires, List.foldl_cons]
    let w' := w ++ [gt.op.eval (gt.inputs.map fun i => w.getD i false)]
    have hlen' : idx < w'.length := by simp only [w', List.length_append, List.length_singleton]; omega
    have h1 := ih w' hlen'
    have h2 : w'.getD idx false = w.getD idx false := by
      simp only [w', getD_append_single, hlen, ↓reduceIte]
    exact h1.trans h2

lemma getD_bareSets_prefix (n : ℕ) (gs₁ gs₂ : List Gate) (idx : ℕ)
    (hidx : idx < n + gs₁.length) :
    (bareSets n (gs₁ ++ gs₂)).getD idx ∅ = (bareSets n gs₁).getD idx ∅ := by
  rw [bareSets_append]
  have hlen : idx < (bareSets n gs₁).length := by rw [bareSets_len]; exact hidx
  generalize bareSets n gs₁ = bs at hlen ⊢
  induction gs₂ generalizing bs with
  | nil => rfl
  | cons gt rest ih =>
    simp only [List.foldl_cons]
    have hlen' : idx < (bareStep bs gt).length := by rw [bareStep_len]; omega
    have h1 := ih (bareStep bs gt) hlen'
    have h2 := getD_bareStep_lt bs gt idx hlen
    exact h1.trans h2

lemma bare_disjoint_of_false {n : ℕ} (gs : List Gate) (I : Finset (Fin n)) :
    ∀ idx : ℕ, (stepWires gs (vec I)).getD idx false = false →
      ∀ v ∈ (bareSets n gs).getD idx ∅, v ∉ I := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro idx hidx v hv
    by_cases hk : idx < n
    · have h1 : (bareSets n []).getD idx ∅ = {⟨idx, hk⟩} := by
        simp [bareSets, List.getD_eq_getElem?_getD, hk]
      have h2 : (stepWires [] (vec I)).getD idx false = decide (⟨idx, hk⟩ ∈ I) := by
        simp [stepWires, vec, List.getD_eq_getElem?_getD, hk]
      rw [h1] at hv; rw [h2] at hidx
      rw [Finset.mem_singleton.mp hv]
      exact of_decide_eq_false hidx
    · have h1 : (bareSets n []).getD idx ∅ = ∅ := by
        have hl : (List.ofFn (fun i : Fin n => ({i} : Finset (Fin n)))).length ≤ idx := by simp; omega
        simp [bareSets, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
      rw [h1] at hv; simp at hv
  | append_singleton gs gt ih =>
    intro idx hidx v hv
    have hlenW : (stepWires gs (vec I)).length = n + gs.length := by simp [stepWires_len, vec]
    have hlenB : (bareSets n gs).length = n + gs.length := bareSets_len n gs
    have hW : stepWires (gs ++ [gt]) (vec I) =
        stepWires gs (vec I) ++ [gt.op.eval (gt.inputs.map fun i => (stepWires gs (vec I)).getD i false)] := by
      rw [stepWires_append, stepWires_singleton]
    have hB : bareSets n (gs ++ [gt]) = bareStep (bareSets n gs) gt := by
      simp [bareSets, List.foldl_append]
    rw [hW, getD_append_single, hlenW] at hidx
    by_cases hlt : idx < n + gs.length
    · simp only [hlt, ↓reduceIte] at hidx
      rw [hB, getD_bareStep_lt _ _ _ (by omega)] at hv
      exact ih idx hidx v hv
    · by_cases heq : idx = n + gs.length
      · subst heq
        simp only [lt_irrefl, ↓reduceIte] at hidx
        cases hop : gt.op
        · rw [hB, bareStep, hop, getD_append_single, hlenB] at hv; simp at hv
        · rw [hB, bareStep, hop, getD_append_single, hlenB] at hv
          simp only [lt_irrefl, ↓reduceIte] at hv
          rw [mem_foldl_union] at hv
          rcases hv with h0 | ⟨a, ha, hva⟩
          · simp at h0
          · simp only [hop, GateOp.eval, List.any_eq_false, List.mem_map, id_eq] at hidx
            have ha_f : (stepWires gs (vec I)).getD a false = false := by
              exact Bool.eq_false_iff.mpr (hidx ((stepWires gs (vec I)).getD a false) ⟨a, ha, rfl⟩)
            exact ih a ha_f v hva
        · rw [hB, bareStep, hop, getD_append_single, hlenB] at hv; simp at hv
        · rw [hB, bareStep, hop, getD_append_single, hlenB] at hv; simp at hv
        · rw [hB, bareStep, hop, getD_append_single, hlenB] at hv; simp at hv
      · rw [hB, getD_bareStep_gt _ _ _ (by omega) (by omega)] at hv; simp at hv

lemma orGates_false_of_false {n : ℕ} (gs : List Gate) (I : Finset (Fin n)) :
    ∀ idx : ℕ, (stepWires gs (vec I)).getD idx false = false →
      ∀ j ∈ (orGateSets n gs).getD idx ∅,
        j < gs.length ∧ (gs[j]?).map Gate.op = some GateOp.and ∧
        (stepWires gs (vec I)).getD (n + j) false = false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro idx _ j hj
    have : (orGateSets n []).getD idx ∅ = ∅ := by
      by_cases hk : idx < n
      · simp [orGateSets, List.getD_eq_getElem?_getD, hk]
      · have hl : (List.replicate n (∅ : Finset ℕ)).length ≤ idx := by simp; omega
        simp [orGateSets, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
    rw [this] at hj; simp at hj
  | append_singleton gs gt ih =>
    intro idx hidx j hj
    have hlenW : (stepWires gs (vec I)).length = n + gs.length := by simp [stepWires_len, vec]
    have hlenO : (orGateSets n gs).length = n + gs.length := orGateSets_len n gs
    have hW : stepWires (gs ++ [gt]) (vec I) =
        stepWires gs (vec I) ++ [gt.op.eval (gt.inputs.map fun i => (stepWires gs (vec I)).getD i false)] := by
      rw [stepWires_append, stepWires_singleton]
    have hO : orGateSets n (gs ++ [gt]) = orGateStep n (orGateSets n gs) gt := by
      simp [orGateSets, List.foldl_append]
    have lift : ∀ j' < gs.length, (gs[j']?).map Gate.op = some GateOp.and →
        (stepWires gs (vec I)).getD (n + j') false = false →
        j' < (gs ++ [gt]).length ∧ ((gs ++ [gt])[j']?).map Gate.op = some GateOp.and ∧
        (stepWires (gs ++ [gt]) (vec I)).getD (n + j') false = false := by
      intro j' hj' hop' hf'
      refine ⟨by simp; omega, ?_, ?_⟩
      · rwa [List.getElem?_append_left hj']
      · rw [getD_stepWires_prefix gs [gt] (vec I) (n + j') (by simp [vec]; omega)]
        exact hf'
    rw [hW, getD_append_single, hlenW] at hidx
    by_cases hlt : idx < n + gs.length
    · simp only [hlt, ↓reduceIte] at hidx
      rw [hO, getD_orGateStep_lt n _ _ _ (by omega)] at hj
      rcases ih idx hidx j hj with ⟨h1, h2, h3⟩
      exact lift j h1 h2 h3
    · by_cases heq : idx = n + gs.length
      · subst heq
        simp only [lt_irrefl, ↓reduceIte] at hidx
        cases hop : gt.op
        · rw [hO, orGateStep, hop, getD_append_single, hlenO] at hj
          simp only [lt_irrefl, ↓reduceIte, Nat.add_sub_cancel_left, Finset.mem_singleton] at hj
          subst hj
          refine ⟨by simp, by simp [hop], ?_⟩
          rw [hW, getD_append_single, hlenW]
          simp only [lt_irrefl, ↓reduceIte]
          exact hidx
        · rw [hO, orGateStep, hop, getD_append_single, hlenO] at hj
          simp only [lt_irrefl, ↓reduceIte] at hj
          rw [mem_foldl_union] at hj
          rcases hj with h0 | ⟨a, ha, hja⟩
          · simp at h0
          · simp only [hop, GateOp.eval, List.any_eq_false, List.mem_map, id_eq] at hidx
            have ha_f : (stepWires gs (vec I)).getD a false = false := by
              exact Bool.eq_false_iff.mpr (hidx ((stepWires gs (vec I)).getD a false) ⟨a, ha, rfl⟩)
            rcases ih a ha_f j hja with ⟨h1, h2, h3⟩
            exact lift j h1 h2 h3
        · rw [hO, orGateStep, hop, getD_append_single, hlenO] at hj; simp at hj
        · rw [hO, orGateStep, hop, getD_append_single, hlenO] at hj; simp at hj
        · rw [hO, orGateStep, hop, getD_append_single, hlenO] at hj; simp at hj
      · rw [hO, getD_orGateStep_gt n _ _ _ (by omega) (by omega)] at hj; simp at hj

lemma switch_witness {n : ℕ} (gs : List Gate)
    (hmon : ∀ gt ∈ gs, gt.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (I : Finset (Fin n)) (u : Fin n) :
    ∀ idx : ℕ, (stepWires gs (vec I)).getD idx false = false →
      (stepWires gs (vec (insert u I))).getD idx false = true →
      u ∈ (bareSets n gs).getD idx ∅ ∨
      ∃ j < gs.length, (gs[j]?).map Gate.op = some GateOp.and ∧
        (stepWires gs (vec I)).getD (n + j) false = false ∧
        (stepWires gs (vec (insert u I))).getD (n + j) false = true := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro idx hf ht
    by_cases hk : idx < n
    · left
      have h1 : (bareSets n []).getD idx ∅ = {⟨idx, hk⟩} := by
        simp [bareSets, List.getD_eq_getElem?_getD, hk]
      have h2 : (stepWires [] (vec I)).getD idx false = decide (⟨idx, hk⟩ ∈ I) := by
        simp [stepWires, vec, List.getD_eq_getElem?_getD, hk]
      have h3 : (stepWires [] (vec (insert u I))).getD idx false = decide (⟨idx, hk⟩ ∈ insert u I) := by
        simp [stepWires, vec, List.getD_eq_getElem?_getD, hk]
      rw [h1]; rw [h2] at hf; rw [h3] at ht
      have hnot : (⟨idx, hk⟩ : Fin n) ∉ I := of_decide_eq_false hf
      have hin : (⟨idx, hk⟩ : Fin n) ∈ insert u I := of_decide_eq_true ht
      rcases Finset.mem_insert.mp hin with heq | hmem
      · simp [heq]
      · exact absurd hmem hnot
    · have hl : (vec (insert u I)).length ≤ idx := by simp [vec]; omega
      simp [stepWires, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl] at ht
  | append_singleton gs gt ih =>
    intro idx hf ht
    have hmon_gs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
      fun g hg => hmon g (by simp [hg])
    have hmon_gt : gt.op = GateOp.and ∨ gt.op = GateOp.or := by
      simpa using hmon gt (by simp)
    have hlenF : (stepWires gs (vec I)).length = n + gs.length := by simp [stepWires_len, vec]
    have hlenT : (stepWires gs (vec (insert u I))).length = n + gs.length := by simp [stepWires_len, vec]
    have hlenB : (bareSets n gs).length = n + gs.length := bareSets_len n gs
    have hWF : stepWires (gs ++ [gt]) (vec I) =
        stepWires gs (vec I) ++ [gt.op.eval (gt.inputs.map fun i => (stepWires gs (vec I)).getD i false)] := by
      rw [stepWires_append, stepWires_singleton]
    have hWT : stepWires (gs ++ [gt]) (vec (insert u I)) =
        stepWires gs (vec (insert u I)) ++ [gt.op.eval (gt.inputs.map fun i => (stepWires gs (vec (insert u I))).getD i false)] := by
      rw [stepWires_append, stepWires_singleton]
    have hB : bareSets n (gs ++ [gt]) = bareStep (bareSets n gs) gt := by
      simp [bareSets, List.foldl_append]
    have liftJ : ∀ j < gs.length, (gs[j]?).map Gate.op = some GateOp.and →
        (stepWires gs (vec I)).getD (n + j) false = false →
        (stepWires gs (vec (insert u I))).getD (n + j) false = true →
        ∃ j' < (gs ++ [gt]).length, ((gs ++ [gt])[j']?).map Gate.op = some GateOp.and ∧
          (stepWires (gs ++ [gt]) (vec I)).getD (n + j') false = false ∧
          (stepWires (gs ++ [gt]) (vec (insert u I))).getD (n + j') false = true := by
      intro j hj hop h1 h2
      refine ⟨j, by simp; omega, ?_, ?_, ?_⟩
      · rwa [List.getElem?_append_left hj]
      · rw [getD_stepWires_prefix gs [gt] (vec I) (n + j) (by simp [vec]; omega)]; exact h1
      · rw [getD_stepWires_prefix gs [gt] (vec (insert u I)) (n + j) (by simp [vec]; omega)]; exact h2
    rw [hWF, getD_append_single, hlenF] at hf
    rw [hWT, getD_append_single, hlenT] at ht
    by_cases hlt : idx < n + gs.length
    · simp only [hlt, ↓reduceIte] at hf ht
      rcases ih hmon_gs idx hf ht with hu | ⟨j, hj, hop, h1, h2⟩
      · left
        rw [hB, getD_bareStep_lt _ _ _ (by omega)]
        exact hu
      · right; exact liftJ j hj hop h1 h2
    · by_cases heq : idx = n + gs.length
      · subst heq
        simp only [lt_irrefl, ↓reduceIte] at hf ht
        rcases hmon_gt with hand | hor
        · right
          refine ⟨gs.length, by simp, by simp [hand], ?_, ?_⟩
          · rw [hWF, getD_append_single, hlenF]; simp only [lt_irrefl, ↓reduceIte]; exact hf
          · rw [hWT, getD_append_single, hlenT]; simp only [lt_irrefl, ↓reduceIte]; exact ht
        · simp only [hor, GateOp.eval, List.any_eq_true, List.any_eq_false, List.mem_map, id_eq] at hf ht
          rcases ht with ⟨_, ⟨a, ha, rfl⟩, ha_t⟩
          have ha_f : (stepWires gs (vec I)).getD a false = false := by
            exact Bool.eq_false_iff.mpr (hf ((stepWires gs (vec I)).getD a false) ⟨a, ha, rfl⟩)
          rcases ih hmon_gs a ha_f ha_t with hu | ⟨j, hj, hop, h1, h2⟩
          · left
            rw [hB, bareStep, hor, getD_append_single, hlenB]
            simp only [lt_irrefl, ↓reduceIte]
            rw [mem_foldl_union]
            exact Or.inr ⟨a, ha, hu⟩
          · right; exact liftJ j hj hop h1 h2
      · simp only [hlt, heq, ↓reduceIte] at ht; cases ht

lemma true_witness {n : ℕ} (gs : List Gate)
    (hmon : ∀ gt ∈ gs, gt.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (X : Finset (Fin n)) :
    ∀ idx : ℕ, (stepWires gs (vec (∅ : Finset (Fin n)))).getD idx false = false →
      (stepWires gs (vec X)).getD idx false = true →
      (∃ v ∈ (bareSets n gs).getD idx ∅, v ∈ X) ∨
      ∃ j ∈ (orGateSets n gs).getD idx ∅, j < gs.length ∧ (gs[j]?).map Gate.op = some GateOp.and := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro idx _ ht
    by_cases hk : idx < n
    · left
      have h1 : (bareSets n []).getD idx ∅ = {⟨idx, hk⟩} := by
        simp [bareSets, List.getD_eq_getElem?_getD, hk]
      have h2 : (stepWires [] (vec X)).getD idx false = decide (⟨idx, hk⟩ ∈ X) := by
        simp [stepWires, vec, List.getD_eq_getElem?_getD, hk]
      rw [h1]; rw [h2] at ht
      exact ⟨⟨idx, hk⟩, Finset.mem_singleton_self _, of_decide_eq_true ht⟩
    · have hl : (vec X).length ≤ idx := by simp [vec]; omega
      simp [stepWires, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl] at ht
  | append_singleton gs gt ih =>
    intro idx hf ht
    have hmon_gs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
      fun g hg => hmon g (by simp [hg])
    have hmon_gt : gt.op = GateOp.and ∨ gt.op = GateOp.or := by
      simpa using hmon gt (by simp)
    have hlenF : (stepWires gs (vec (∅ : Finset (Fin n)))).length = n + gs.length := by simp [stepWires_len, vec]
    have hlenT : (stepWires gs (vec X)).length = n + gs.length := by simp [stepWires_len, vec]
    have hlenB : (bareSets n gs).length = n + gs.length := bareSets_len n gs
    have hlenO : (orGateSets n gs).length = n + gs.length := orGateSets_len n gs
    have hWF : stepWires (gs ++ [gt]) (vec (∅ : Finset (Fin n))) =
        stepWires gs (vec (∅ : Finset (Fin n))) ++ [gt.op.eval (gt.inputs.map fun i => (stepWires gs (vec (∅ : Finset (Fin n)))).getD i false)] := by
      rw [stepWires_append, stepWires_singleton]
    have hWT : stepWires (gs ++ [gt]) (vec X) =
        stepWires gs (vec X) ++ [gt.op.eval (gt.inputs.map fun i => (stepWires gs (vec X)).getD i false)] := by
      rw [stepWires_append, stepWires_singleton]
    have hB : bareSets n (gs ++ [gt]) = bareStep (bareSets n gs) gt := by
      simp [bareSets, List.foldl_append]
    have hO : orGateSets n (gs ++ [gt]) = orGateStep n (orGateSets n gs) gt := by
      simp [orGateSets, List.foldl_append]
    rw [hWF, getD_append_single, hlenF] at hf
    rw [hWT, getD_append_single, hlenT] at ht
    by_cases hlt : idx < n + gs.length
    · simp only [hlt, ↓reduceIte] at hf ht
      rcases ih hmon_gs idx hf ht with ⟨v, hv, hvX⟩ | ⟨j, hj, hjl, hop⟩
      · left
        rw [hB, getD_bareStep_lt _ _ _ (by omega)]
        exact ⟨v, hv, hvX⟩
      · right
        rw [hO, getD_orGateStep_lt n _ _ _ (by omega)]
        refine ⟨j, hj, by simp; omega, ?_⟩
        rwa [List.getElem?_append_left hjl]
    · by_cases heq : idx = n + gs.length
      · subst heq
        simp only [lt_irrefl, ↓reduceIte] at hf ht
        rcases hmon_gt with hand | hor
        · right
          rw [hO, orGateStep, hand, getD_append_single, hlenO]
          simp only [lt_irrefl, ↓reduceIte, Nat.add_sub_cancel_left]
          exact ⟨gs.length, Finset.mem_singleton_self _, by simp, by simp [hand]⟩
        · simp only [hor, GateOp.eval, List.any_eq_true, List.any_eq_false, List.mem_map, id_eq] at hf ht
          rcases ht with ⟨_, ⟨a, ha, rfl⟩, ha_t⟩
          have ha_f : (stepWires gs (vec (∅ : Finset (Fin n)))).getD a false = false := by
            exact Bool.eq_false_iff.mpr (hf ((stepWires gs (vec (∅ : Finset (Fin n)))).getD a false) ⟨a, ha, rfl⟩)
          rcases ih hmon_gs a ha_f ha_t with ⟨v, hv, hvX⟩ | ⟨j, hj, hjl, hop⟩
          · left
            rw [hB, bareStep, hor, getD_append_single, hlenB]
            simp only [lt_irrefl, ↓reduceIte]
            exact ⟨v, (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨a, ha, hv⟩), hvX⟩
          · right
            rw [hO, orGateStep, hor, getD_append_single, hlenO]
            simp only [lt_irrefl, ↓reduceIte]
            refine ⟨j, (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨a, ha, hj⟩), by simp; omega, ?_⟩
            rwa [List.getElem?_append_left hjl]
      · simp only [hlt, heq, ↓reduceIte] at ht; cases ht

def genSet (n : ℕ) (C : Circuit) (j : ℕ) (side : Bool) : Finset (Fin n) :=
  match C.gates[j]? with
  | none => ∅
  | some gt =>
    let a := if side then gt.inputs.getD 1 (n + C.gates.length) else gt.inputs.getD 0 (n + C.gates.length)
    if a < n + j then (bareSets n C.gates).getD a ∅ else ∅

lemma circuit_and_cover {n : ℕ} (C : Circuit) (hm : Monotone2 C)
    (A : Finset ℕ)
    (hA : ∀ (j : ℕ) (g : Gate), C.gates[j]? = some g → g.op = GateOp.and → j ∈ A)
    (hsing : ∀ v : Fin n, C.eval (vec {v}) = false)
    (I : Finset (Fin n)) (u : Fin n)
    (hI : C.eval (vec I) = false) (hIu : C.eval (vec (insert u I)) = true) :
    ∃ j ∈ A, ∃ side : Bool, u ∈ genSet n C j side ∧ ∀ w ∈ I, w ∉ genSet n C j side := by
  have hmon : ∀ gt ∈ C.gates, gt.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
    fun gt hgt => (hm gt hgt).1
  have hu_not_out : u ∉ (bareSets n C.gates).getD C.output ∅ := by
    have hdisj := bare_disjoint_of_false C.gates {u} C.output (by simpa [Circuit.eval, Circuit.wires, stepWires] using hsing u)
    intro hu
    exact hdisj u hu (Finset.mem_singleton_self u)
  have hsw := switch_witness C.gates hmon I u C.output
    (by simpa [Circuit.eval, Circuit.wires, stepWires] using hI)
    (by simpa [Circuit.eval, Circuit.wires, stepWires] using hIu)
  have hex : ∃ j : ℕ, j < C.gates.length ∧ (C.gates[j]?).map Gate.op = some GateOp.and ∧
      (stepWires C.gates (vec I)).getD (n + j) false = false ∧
      (stepWires C.gates (vec (insert u I))).getD (n + j) false = true := by
    rcases hsw with hu | h
    · exact absurd hu hu_not_out
    · exact h
  classical
  let jstar := Nat.find hex
  have hjstar := Nat.find_spec hex
  have hmin : ∀ j' < jstar, ¬ (j' < C.gates.length ∧ (C.gates[j']?).map Gate.op = some GateOp.and ∧
      (stepWires C.gates (vec I)).getD (n + j') false = false ∧
      (stepWires C.gates (vec (insert u I))).getD (n + j') false = true) :=
    fun j' hj' => Nat.find_min hex hj'
  rcases hjstar with ⟨hjlt, hjop, hjf, hjt⟩
  let gt := C.gates[jstar]
  have hget : C.gates[jstar]? = some gt := List.getElem?_eq_getElem hjlt
  have hgtop : gt.op = GateOp.and := by rw [hget] at hjop; exact Option.some.inj hjop
  have hjA : jstar ∈ A := hA jstar gt hget hgtop
  have hsplit : C.gates = C.gates.take jstar ++ [gt] ++ C.gates.drop (jstar + 1) := by
    have h1 : C.gates = C.gates.take jstar ++ C.gates.drop jstar := (List.take_append_drop jstar C.gates).symm
    have h2 : C.gates.drop jstar = gt :: C.gates.drop (jstar + 1) := List.drop_eq_getElem_cons hjlt
    conv_lhs => rw [h1, h2]
    simp
  have htake_len : (C.gates.take jstar).length = jstar := List.length_take_of_le (by omega)
  have hW_at : ∀ X : Finset (Fin n),
      (stepWires C.gates (vec X)).getD (n + jstar) false =
      gt.op.eval (gt.inputs.map fun i => (stepWires (C.gates.take jstar) (vec X)).getD i false) := by
    intro X
    have hpref := getD_stepWires_prefix (C.gates.take jstar ++ [gt]) (C.gates.drop (jstar + 1)) (vec X) (n + jstar)
      (by simp [vec, htake_len])
    rw [← hsplit] at hpref
    rw [hpref, stepWires_append, stepWires_singleton, getD_append_single, stepWires_len]
    simp only [vec, List.length_ofFn, htake_len, lt_irrefl, ↓reduceIte]
  rw [hW_at I, hgtop, GateOp.eval] at hjf
  rw [hW_at (insert u I), hgtop, GateOp.eval] at hjt
  simp only [List.all_eq_false, List.mem_map, id_eq] at hjf
  simp only [List.all_eq_true, List.mem_map, id_eq] at hjt
  rcases hjf with ⟨_, ⟨a, ha, rfl⟩, ha_f⟩
  have ha_f' : (stepWires (C.gates.take jstar) (vec I)).getD a false = false := by
    exact Bool.eq_false_iff.mpr ha_f
  have ha_t : (stepWires (C.gates.take jstar) (vec (insert u I))).getD a false = true :=
    hjt _ ⟨a, ha, rfl⟩
  have ha_lt : a < n + jstar := by
    by_contra hge
    have hlen : (stepWires (C.gates.take jstar) (vec (insert u I))).length ≤ a := by
      rw [stepWires_len]; simp [vec, htake_len]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen] at ha_t
  have hmon_pre : ∀ g ∈ C.gates.take jstar, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
    fun g hg => hmon g (List.mem_of_mem_take hg)
  have hsw_a := switch_witness (C.gates.take jstar) hmon_pre I u a ha_f' ha_t
  have hu_in_pre : u ∈ (bareSets n (C.gates.take jstar)).getD a ∅ := by
    rcases hsw_a with hu | ⟨j', hj'lt, hj'op, hj'f, hj't⟩
    · exact hu
    · exfalso
      have hj'lt' : j' < jstar := by omega
      have hj'c : j' < C.gates.length := by omega
      have htake_get : (C.gates.take jstar)[j']? = C.gates[j']? := List.getElem?_take_of_lt hj'lt'
      rw [htake_get] at hj'op
      have h1 : (stepWires C.gates (vec I)).getD (n + j') false = false := by
        have hp := getD_stepWires_prefix (C.gates.take jstar) (C.gates.drop jstar) (vec I) (n + j')
          (by simp [vec, htake_len]; omega)
        rw [List.take_append_drop] at hp
        rw [hp]; exact hj'f
      have h2 : (stepWires C.gates (vec (insert u I))).getD (n + j') false = true := by
        have hp := getD_stepWires_prefix (C.gates.take jstar) (C.gates.drop jstar) (vec (insert u I)) (n + j')
          (by simp [vec, htake_len]; omega)
        rw [List.take_append_drop] at hp
        rw [hp]; exact hj't
      exact hmin j' hj'lt' ⟨hj'c, hj'op, h1, h2⟩
  have hdisj_pre : ∀ w ∈ I, w ∉ (bareSets n (C.gates.take jstar)).getD a ∅ :=
    fun w hw hmem => bare_disjoint_of_false (C.gates.take jstar) I a ha_f' w hmem hw
  have hbare_eq : (bareSets n C.gates).getD a ∅ = (bareSets n (C.gates.take jstar)).getD a ∅ := by
    have hp := getD_bareSets_prefix n (C.gates.take jstar) (C.gates.drop jstar) a (by omega)
    rwa [List.take_append_drop] at hp
  have hin_len : gt.inputs.length ≤ 2 := (hm gt (List.getElem_mem hjlt)).2
  rcases hlist : gt.inputs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, rest⟩⟩⟩
  · simp [hlist] at ha
  · simp [hlist] at ha; subst ha
    refine ⟨jstar, hjA, false, ?_, ?_⟩
    · simp only [genSet, hget, Bool.false_eq_true, ↓reduceIte, hlist, List.getD_cons_zero, ha_lt, hbare_eq]
      exact hu_in_pre
    · intro w hw
      simp only [genSet, hget, Bool.false_eq_true, ↓reduceIte, hlist, List.getD_cons_zero, ha_lt, hbare_eq]
      exact hdisj_pre w hw
  · simp [hlist] at ha
    rcases ha with rfl | rfl
    · refine ⟨jstar, hjA, false, ?_, ?_⟩
      · simp only [genSet, hget, Bool.false_eq_true, ↓reduceIte, hlist, List.getD_cons_zero, ha_lt, hbare_eq]
        exact hu_in_pre
      · intro w hw
        simp only [genSet, hget, Bool.false_eq_true, ↓reduceIte, hlist, List.getD_cons_zero, ha_lt, hbare_eq]
        exact hdisj_pre w hw
    · refine ⟨jstar, hjA, true, ?_, ?_⟩
      · simp only [genSet, hget, ↓reduceIte, hlist, List.getD_cons_succ, List.getD_cons_zero, ha_lt, hbare_eq]
        exact hu_in_pre
      · intro w hw
        simp only [genSet, hget, ↓reduceIte, hlist, List.getD_cons_succ, List.getD_cons_zero, ha_lt, hbare_eq]
        exact hdisj_pre w hw
  · simp [hlist] at hin_len

lemma circuit_output_gate {n : ℕ} (C : Circuit) (hm : Monotone2 C)
    (A : Finset ℕ)
    (hA : ∀ (j : ℕ) (g : Gate), C.gates[j]? = some g → g.op = GateOp.and → j ∈ A)
    (hempty : C.eval (vec (∅ : Finset (Fin n))) = false)
    (hsing : ∀ v : Fin n, C.eval (vec {v}) = false)
    (X : Finset (Fin n)) (hX : C.eval (vec X) = true) :
    ∃ j0 ∈ A, ∀ I : Finset (Fin n), C.eval (vec I) = false →
      (∀ w ∈ I, w ∉ genSet n C j0 false) ∨ (∀ w ∈ I, w ∉ genSet n C j0 true) := by
  have hmon : ∀ gt ∈ C.gates, gt.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
    fun gt hgt => (hm gt hgt).1
  have htw := true_witness C.gates hmon X C.output
    (by simpa [Circuit.eval, Circuit.wires, stepWires] using hempty)
    (by simpa [Circuit.eval, Circuit.wires, stepWires] using hX)
  have hex : ∃ j0 ∈ (orGateSets n C.gates).getD C.output ∅,
      j0 < C.gates.length ∧ (C.gates[j0]?).map Gate.op = some GateOp.and := by
    rcases htw with ⟨v, hv, _⟩ | h
    · exfalso
      exact bare_disjoint_of_false C.gates {v} C.output
        (by simpa [Circuit.eval, Circuit.wires, stepWires] using hsing v) v hv (Finset.mem_singleton_self v)
    · exact h
  rcases hex with ⟨j0, hj0O, hj0lt, hj0op⟩
  let gt := C.gates[j0]
  have hget : C.gates[j0]? = some gt := List.getElem?_eq_getElem hj0lt
  have hgtop : gt.op = GateOp.and := by rw [hget] at hj0op; exact Option.some.inj hj0op
  have hj0A : j0 ∈ A := hA j0 gt hget hgtop
  refine ⟨j0, hj0A, ?_⟩
  intro I hI
  have hf_j0 : (stepWires C.gates (vec I)).getD (n + j0) false = false :=
    (orGates_false_of_false C.gates I C.output
      (by simpa [Circuit.eval, Circuit.wires, stepWires] using hI) j0 hj0O).2.2
  have hsplit : C.gates = C.gates.take j0 ++ [gt] ++ C.gates.drop (j0 + 1) := by
    have h1 : C.gates = C.gates.take j0 ++ C.gates.drop j0 := (List.take_append_drop j0 C.gates).symm
    have h2 : C.gates.drop j0 = gt :: C.gates.drop (j0 + 1) := List.drop_eq_getElem_cons hj0lt
    conv_lhs => rw [h1, h2]
    simp
  have htake_len : (C.gates.take j0).length = j0 := List.length_take_of_le (by omega)
  have hW_at : (stepWires C.gates (vec I)).getD (n + j0) false =
      gt.op.eval (gt.inputs.map fun i => (stepWires (C.gates.take j0) (vec I)).getD i false) := by
    have hpref := getD_stepWires_prefix (C.gates.take j0 ++ [gt]) (C.gates.drop (j0 + 1)) (vec I) (n + j0)
      (by simp [vec, htake_len])
    rw [← hsplit] at hpref
    rw [hpref, stepWires_append, stepWires_singleton, getD_append_single, stepWires_len]
    simp only [vec, List.length_ofFn, htake_len, lt_irrefl, ↓reduceIte]
  rw [hW_at, hgtop, GateOp.eval] at hf_j0
  simp only [List.all_eq_false, List.mem_map, id_eq] at hf_j0
  rcases hf_j0 with ⟨_, ⟨a, ha, rfl⟩, ha_f⟩
  have ha_f' : (stepWires (C.gates.take j0) (vec I)).getD a false = false := by
    exact Bool.eq_false_iff.mpr ha_f
  have hdisj_a : ∀ w ∈ I, w ∉ (if a < n + j0 then (bareSets n C.gates).getD a ∅ else ∅) := by
    intro w hw
    by_cases hlt : a < n + j0
    · simp only [hlt, ↓reduceIte]
      have hp := getD_bareSets_prefix n (C.gates.take j0) (C.gates.drop j0) a (by omega)
      rw [List.take_append_drop] at hp
      rw [hp]
      intro hm; exact bare_disjoint_of_false (C.gates.take j0) I a ha_f' w hm hw
    · simp only [hlt, ↓reduceIte]; simp
  have hin_len : gt.inputs.length ≤ 2 := (hm gt (List.getElem_mem hj0lt)).2
  rcases hlist : gt.inputs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, rest⟩⟩⟩
  · simp [hlist] at ha
  · simp [hlist] at ha; subst ha
    left; intro w hw
    simp only [genSet, hget, Bool.false_eq_true, ↓reduceIte, hlist, List.getD_cons_zero]
    exact hdisj_a w hw
  · simp [hlist] at ha
    rcases ha with rfl | rfl
    · left; intro w hw
      simp only [genSet, hget, Bool.false_eq_true, ↓reduceIte, hlist, List.getD_cons_zero]
      exact hdisj_a w hw
    · right; intro w hw
      simp only [genSet, hget, ↓reduceIte, hlist, List.getD_cons_succ, List.getD_cons_zero]
      exact hdisj_a w hw
  · simp [hlist] at hin_len

end PEqualNP.Outside.L_meta_421_aux

theorem PEqualNP.Outside.L_meta_421 : ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ (∃ A : Finset ℕ, A.card ≤ 2 ∧ ∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g → g.op = PEqualNP.CircuitLowerBounds.GateOp.and → j ∈ A) ∧ ∀ x : Fin 6 → Bool, (C.eval (List.ofFn x) = true ↔ ∃ u v : Fin 6, (u.val, v.val) ∈ ([(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)] : List (ℕ × ℕ)) ∧ x u = true ∧ x v = true) := by
  rintro ⟨C, hm, ⟨A, hAcard, hA⟩, heval⟩
  have hev : ∀ I : Finset (Fin 6), C.eval (PEqualNP.Outside.L_meta_421_aux.vec I) = true ↔
      ∃ u v : Fin 6, (u.val, v.val) ∈ ([(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)] : List (ℕ × ℕ)) ∧ u ∈ I ∧ v ∈ I := by
    intro I
    have h := heval (fun i => decide (i ∈ I))
    simpa [PEqualNP.Outside.L_meta_421_aux.vec] using h
  have hfalse : ∀ I : Finset (Fin 6),
      (∀ u ∈ I, ∀ v ∈ I, (u.val, v.val) ∉ ([(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)] : List (ℕ × ℕ))) →
      C.eval (PEqualNP.Outside.L_meta_421_aux.vec I) = false := by
    intro I hno
    cases hc : C.eval (PEqualNP.Outside.L_meta_421_aux.vec I)
    · rfl
    · exfalso
      rcases (hev I).mp hc with ⟨u, v, huv, hu, hv⟩
      exact hno u hu v hv huv
  have hsing : ∀ v : Fin 6, C.eval (PEqualNP.Outside.L_meta_421_aux.vec {v}) = false := by
    intro v; apply hfalse
    intro a ha b hb hab
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hab; omega
  have hempty : C.eval (PEqualNP.Outside.L_meta_421_aux.vec (∅ : Finset (Fin 6))) = false := hfalse ∅ (by simp)
  have h01 : C.eval (PEqualNP.Outside.L_meta_421_aux.vec {0, 1}) = true :=
    (hev _).mpr ⟨0, 1, by simp, by simp, by simp⟩
  rcases PEqualNP.Outside.L_meta_421_aux.circuit_output_gate C hm A hA hempty hsing {0, 1} h01 with ⟨j0, hj0A, hout⟩
  have hex_j1 : ∃ j1 : ℕ, ∀ j ∈ A, j = j0 ∨ j = j1 := by
    by_cases hsub : (A.erase j0).Nonempty
    · rcases hsub with ⟨j1, hj1⟩
      refine ⟨j1, fun j hj => ?_⟩
      by_cases hjj0 : j = j0
      · exact Or.inl hjj0
      · right
        have h1 : j ∈ A.erase j0 := Finset.mem_erase.mpr ⟨hjj0, hj⟩
        have hcard : (A.erase j0).card ≤ 1 := by
          have := Finset.card_erase_of_mem hj0A; omega
        exact Finset.card_le_one.mp hcard j h1 j1 hj1
    · refine ⟨j0, fun j hj => Or.inl ?_⟩
      by_contra hne
      exact hsub ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩⟩
  rcases hex_j1 with ⟨j1, hA2⟩
  let T : Fin 4 → Finset (Fin 6) := fun t =>
    match t.val with
    | 0 => PEqualNP.Outside.L_meta_421_aux.genSet 6 C j0 false
    | 1 => PEqualNP.Outside.L_meta_421_aux.genSet 6 C j0 true
    | 2 => PEqualNP.Outside.L_meta_421_aux.genSet 6 C j1 false
    | _ => PEqualNP.Outside.L_meta_421_aux.genSet 6 C j1 true
  have hcov : ∀ (I : Finset (Fin 6)) (u : Fin 6),
      C.eval (PEqualNP.Outside.L_meta_421_aux.vec I) = false → C.eval (PEqualNP.Outside.L_meta_421_aux.vec (insert u I)) = true →
      ∃ t : Fin 4, u ∈ T t ∧ ∀ w ∈ I, w ∉ T t := by
    intro I u hI hIu
    rcases PEqualNP.Outside.L_meta_421_aux.circuit_and_cover C hm A hA hsing I u hI hIu with ⟨j, hjA, side, hu, hdisj⟩
    rcases hA2 j hjA with rfl | rfl
    · cases side
      · exact ⟨0, hu, hdisj⟩
      · exact ⟨1, hu, hdisj⟩
    · cases side
      · exact ⟨2, hu, hdisj⟩
      · exact ⟨3, hu, hdisj⟩
  let I0 : Finset (Fin 6) := {2, 3, 4}
  let I1 : Finset (Fin 6) := {1, 3, 5}
  let I2 : Finset (Fin 6) := {0, 4, 5}
  let I3 : Finset (Fin 6) := {3, 4, 5}
  have hI0 : C.eval (PEqualNP.Outside.L_meta_421_aux.vec I0) = false := hfalse I0 (by decide)
  have hI1 : C.eval (PEqualNP.Outside.L_meta_421_aux.vec I1) = false := hfalse I1 (by decide)
  have hI2 : C.eval (PEqualNP.Outside.L_meta_421_aux.vec I2) = false := hfalse I2 (by decide)
  have hI3 : C.eval (PEqualNP.Outside.L_meta_421_aux.vec I3) = false := hfalse I3 (by decide)
  rcases hcov I0 5 hI0 ((hev _).mpr ⟨2, 5, by simp, by simp [I0], by simp [I0]⟩) with ⟨t5, h5in, h5d⟩
  rcases hcov I1 4 hI1 ((hev _).mpr ⟨1, 4, by simp, by simp [I1], by simp [I1]⟩) with ⟨t4, h4in, h4d⟩
  rcases hcov I2 3 hI2 ((hev _).mpr ⟨0, 3, by simp, by simp [I2], by simp [I2]⟩) with ⟨t3, h3in, h3d⟩
  rcases hcov I3 0 hI3 ((hev _).mpr ⟨0, 3, by simp, by simp [I3], by simp [I3]⟩) with ⟨t0, h0in, h0d⟩
  rcases hcov I3 1 hI3 ((hev _).mpr ⟨1, 4, by simp, by simp [I3], by simp [I3]⟩) with ⟨t1, h1in, h1d⟩
  rcases hcov I3 2 hI3 ((hev _).mpr ⟨2, 5, by simp, by simp [I3], by simp [I3]⟩) with ⟨t2, h2in, h2d⟩
  have h54 : t5 ≠ t4 := fun h => h4d 5 (by simp [I1]) (h ▸ h5in)
  have h53 : t5 ≠ t3 := fun h => h3d 5 (by simp [I2]) (h ▸ h5in)
  have h43 : t4 ≠ t3 := fun h => h3d 4 (by simp [I2]) (h ▸ h4in)
  have hneI3 : ∀ t : Fin 4, (∀ w ∈ I3, w ∉ T t) → t ≠ t5 ∧ t ≠ t4 ∧ t ≠ t3 := by
    intro t hd
    exact ⟨fun h => hd 5 (by simp [I3]) (h ▸ h5in),
           fun h => hd 4 (by simp [I3]) (h ▸ h4in),
           fun h => hd 3 (by simp [I3]) (h ▸ h3in)⟩
  have ht0 := hneI3 t0 h0d
  have ht1 := hneI3 t1 h1d
  have ht2 := hneI3 t2 h2d
  have fin4_eq : ∀ a b c d e : Fin 4, a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c → e ≠ a → e ≠ b → e ≠ c → d = e := by decide
  have fin4_cov : ∀ a b c d x : Fin 4, a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c → x = a ∨ x = b ∨ x = c ∨ x = d := by decide
  have h01eq : t0 = t1 := fin4_eq t5 t4 t3 t0 t1 h54 h53 h43 ht0.1 ht0.2.1 ht0.2.2 ht1.1 ht1.2.1 ht1.2.2
  have h02eq : t0 = t2 := fin4_eq t5 t4 t3 t0 t2 h54 h53 h43 ht0.1 ht0.2.1 ht0.2.2 ht2.1 ht2.2.1 ht2.2.2
  have h0in' : (0 : Fin 6) ∈ T t0 := h0in
  have h1in' : (1 : Fin 6) ∈ T t0 := h01eq ▸ h1in
  have h2in' : (2 : Fin 6) ∈ T t0 := h02eq ▸ h2in
  have hall_bad : ∀ t : Fin 4,
      ((∀ w ∈ I0, w ∉ T t) → ¬ (∀ w ∈ I1, w ∉ T t) ∧ ¬ (∀ w ∈ I2, w ∉ T t) ∧ ¬ (∀ w ∈ I3, w ∉ T t)) ∧
      ((∀ w ∈ I1, w ∉ T t) → ¬ (∀ w ∈ I2, w ∉ T t) ∧ ¬ (∀ w ∈ I3, w ∉ T t)) ∧
      ((∀ w ∈ I2, w ∉ T t) → ¬ (∀ w ∈ I3, w ∉ T t)) := by
    intro t
    have hcase : t = t5 ∨ t = t4 ∨ t = t3 ∨ t = t0 := fin4_cov t5 t4 t3 t0 t h54 h53 h43 ht0.1 ht0.2.1 ht0.2.2
    rcases hcase with rfl | rfl | rfl | rfl
    · refine ⟨fun _ => ⟨fun h => h 5 (by simp [I1]) h5in, fun h => h 5 (by simp [I2]) h5in, fun h => h 5 (by simp [I3]) h5in⟩,
              fun h => absurd h5in (h 5 (by simp [I1])),
              fun h => absurd h5in (h 5 (by simp [I2]))⟩
    · refine ⟨fun h => absurd h4in (h 4 (by simp [I0])),
              fun _ => ⟨fun h => h 4 (by simp [I2]) h4in, fun h => h 4 (by simp [I3]) h4in⟩,
              fun h => absurd h4in (h 4 (by simp [I2]))⟩
    · refine ⟨fun h => absurd h3in (h 3 (by simp [I0])),
              fun h => absurd h3in (h 3 (by simp [I1])),
              fun _ => fun h => h 3 (by simp [I3]) h3in⟩
    · refine ⟨fun h => absurd h2in' (h 2 (by simp [I0])),
              fun h => absurd h1in' (h 1 (by simp [I1])),
              fun h => absurd h0in' (h 0 (by simp [I2]))⟩
  have ho0 : (∀ w ∈ I0, w ∉ T 0) ∨ (∀ w ∈ I0, w ∉ T 1) := hout I0 hI0
  have ho1 : (∀ w ∈ I1, w ∉ T 0) ∨ (∀ w ∈ I1, w ∉ T 1) := hout I1 hI1
  have ho2 : (∀ w ∈ I2, w ∉ T 0) ∨ (∀ w ∈ I2, w ∉ T 1) := hout I2 hI2
  have ho3 : (∀ w ∈ I3, w ∉ T 0) ∨ (∀ w ∈ I3, w ∉ T 1) := hout I3 hI3
  have hb0 := hall_bad 0
  have hb1 := hall_bad 1
  rcases ho0 with h0 | h0 <;> rcases ho1 with h1 | h1 <;> rcases ho2 with h2 | h2 <;> rcases ho3 with h3 | h3
  · exact (hb0.1 h0).1 h1
  · exact (hb0.1 h0).1 h1
  · exact (hb0.1 h0).1 h1
  · exact (hb0.1 h0).1 h1
  · exact (hb0.1 h0).2.1 h2
  · exact (hb0.1 h0).2.1 h2
  · exact (hb0.1 h0).2.2 h3
  · exact (hb1.2.1 h1).1 h2
  · exact (hb0.2.1 h1).1 h2
  · exact (hb0.2.1 h1).1 h2
  · exact (hb0.2.1 h1).2 h3
  · exact (hb1.1 h0).2.1 h2
  · exact (hb1.1 h0).1 h1
  · exact (hb1.1 h0).1 h1
  · exact (hb1.1 h0).1 h1
  · exact (hb1.1 h0).1 h1

