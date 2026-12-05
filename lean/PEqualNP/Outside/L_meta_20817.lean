import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_20817

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def evalG (gs : List Gate) (w0 : List Bool) : List Bool :=
  gs.foldl (fun w gt => w ++ [gt.op.eval (gt.inputs.map fun i => w.getD i false)]) w0

lemma evalG_cons (gt : Gate) (gs : List Gate) (w0 : List Bool) :
    evalG (gt :: gs) w0 =
      evalG gs (w0 ++ [gt.op.eval (gt.inputs.map fun i => w0.getD i false)]) := rfl

lemma evalG_prefix (gs : List Gate) (w0 : List Bool) (k : ℕ) (hk : k < w0.length) :
    (evalG gs w0).getD k false = w0.getD k false := by
  induction gs generalizing w0 with
  | nil => rfl
  | cons gt rest ih =>
    rw [evalG_cons, ih _ (by simp; omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]

lemma evalG_agree_outside (gs : List Gate) (w1 w2 : List Bool) (S : Finset ℕ)
    (hlen : w1.length = w2.length)
    (hS : ∀ k, k ∉ S → w1.getD k false = w2.getD k false)
    (hno : ∀ g ∈ gs, ∀ i ∈ g.inputs, i ∉ S) :
    (evalG gs w1).length = (evalG gs w2).length ∧
    ∀ k, k ∉ S → (evalG gs w1).getD k false = (evalG gs w2).getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact ⟨hlen, hS⟩
  | cons gt rest ih =>
    rw [evalG_cons, evalG_cons]
    have hgt : ∀ i ∈ gt.inputs, i ∉ S := hno gt (by simp)
    have hmap : gt.inputs.map (fun i => w1.getD i false) = gt.inputs.map (fun i => w2.getD i false) :=
      List.map_congr_left (fun i hi => hS i (hgt i hi))
    set b := gt.op.eval (gt.inputs.map fun i => w1.getD i false)
    have hb2 : gt.op.eval (gt.inputs.map fun i => w2.getD i false) = b := by rw [← hmap]
    rw [hb2]
    apply ih (w1 ++ [b]) (w2 ++ [b]) (by simp [hlen])
    · intro k hk
      by_cases hlt : k < w1.length
      · have hlt2 : k < w2.length := by omega
        have h1 : (w1 ++ [b]).getD k false = w1.getD k false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
        have h2 : (w2 ++ [b]).getD k false = w2.getD k false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt2, ← List.getD_eq_getElem?_getD]
        rw [h1, h2]; exact hS k hk
      · by_cases heq : k = w1.length
        · have heq2 : k = w2.length := by omega
          have h1 : (w1 ++ [b]).getD k false = b := by
            rw [heq, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]; simp
          have h2 : (w2 ++ [b]).getD k false = b := by
            rw [heq2, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]; simp
          rw [h1, h2]
        · have hl1 : (w1 ++ [b]).length ≤ k := by simp; omega
          have hl2 : (w2 ++ [b]).length ≤ k := by simp; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl1,
              List.getD_eq_getElem?_getD, List.getElem?_eq_none hl2]
    · exact fun g hg => hno g (by simp [hg])

lemma readsIn_zero_mem (C : Circuit) (w : ℕ)
    (h : readsIn C (Finset.range C.size) w = 0) :
    ∀ g ∈ C.gates, w ∉ g.inputs := by
  unfold readsIn at h
  rw [Finset.sum_eq_zero_iff] at h
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  have h0 := h j (Finset.mem_range.mpr hj)
  have hgat : gateAt C j = C.gates[j] := by
    unfold gateAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  rw [hgat] at h0
  exact List.count_eq_zero.mp h0

lemma getD_oneEach_l {n : ℕ} (u v : Fin n) (k : ℕ) (hk : k < n) :
    (oneEach u v).getD k false = decide (k = u.val) := by
  unfold oneEach
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hk])]
  simp [hk, Fin.ext_iff]

lemma getD_oneEach_r {n : ℕ} (u v : Fin n) (k : ℕ) (hk : k < n) :
    (oneEach u v).getD (n + k) false = decide (k = v.val) := by
  unfold oneEach
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp [hk, Fin.ext_iff]

lemma oneEach_agree_row {n : ℕ} (u1 u2 v : Fin n) (k : ℕ)
    (hk1 : k ≠ u1.val) (hk2 : k ≠ u2.val) :
    (oneEach u1 v).getD k false = (oneEach u2 v).getD k false := by
  by_cases h1 : k < n
  · rw [getD_oneEach_l u1 v k h1, getD_oneEach_l u2 v k h1]
    simp [hk1, hk2]
  · by_cases h2 : k < n + n
    · have hk : k = n + (k - n) := by omega
      rw [hk, getD_oneEach_r u1 v (k - n) (by omega), getD_oneEach_r u2 v (k - n) (by omega)]
    · have hl1 : (oneEach u1 v).length ≤ k := by simp [oneEach]; omega
      have hl2 : (oneEach u2 v).length ≤ k := by simp [oneEach]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl1,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none hl2]

lemma oneEach_agree_col {n : ℕ} (u v1 v2 : Fin n) (k : ℕ)
    (hk1 : k ≠ n + v1.val) (hk2 : k ≠ n + v2.val) :
    (oneEach u v1).getD k false = (oneEach u v2).getD k false := by
  by_cases h1 : k < n
  · rw [getD_oneEach_l u v1 k h1, getD_oneEach_l u v2 k h1]
  · by_cases h2 : k < n + n
    · have hk : k = n + (k - n) := by omega
      rw [hk, getD_oneEach_r u v1 (k - n) (by omega), getD_oneEach_r u v2 (k - n) (by omega)]
      have hne1 : k - n ≠ v1.val := by omega
      have hne2 : k - n ≠ v2.val := by omega
      simp [hne1, hne2]
    · have hl1 : (oneEach u v1).length ≤ k := by simp [oneEach]; omega
      have hl2 : (oneEach u v2).length ≤ k := by simp [oneEach]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl1,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none hl2]

theorem L_meta_20817_body :
    ∀ (n : ℕ), 3 ≤ n → ∀ (C : PEqualNP.CircuitLowerBounds.Circuit),
      PEqualNP.Represents.Represents (fun u v : Fin n => decide (v.val ≠ u.val ∧ v.val ≠ (u.val + 1) % n)) C →
      (∀ u1 u2 : Fin n,
        PEqualNP.MetaComplexity.NestedCover.readsIn C (Finset.range C.size) u1.val = 0 →
        PEqualNP.MetaComplexity.NestedCover.readsIn C (Finset.range C.size) u2.val = 0 → u1 = u2) ∧
      (∀ v1 v2 : Fin n,
        PEqualNP.MetaComplexity.NestedCover.readsIn C (Finset.range C.size) (n + v1.val) = 0 →
        PEqualNP.MetaComplexity.NestedCover.readsIn C (Finset.range C.size) (n + v2.val) = 0 → v1 = v2) ∧
      n + n ≤ (@Finset.filter ℕ
          (fun w => 1 ≤ PEqualNP.MetaComplexity.NestedCover.readsIn C (Finset.range C.size) w)
          (fun d1 => Classical.propDecidable _) (Finset.range (n + n))).card + 2 := by
  intro n hn C hrep
  have hout_not_row : ∀ u : Fin n, C.output ≠ u.val := by
    intro u heq
    have h1 := hrep u u
    unfold Circuit.eval Circuit.wires at h1
    change (evalG C.gates (oneEach u u)).getD C.output false = _ at h1
    rw [heq, evalG_prefix C.gates (oneEach u u) u.val (by simp [oneEach]; omega),
        getD_oneEach_l u u u.val u.isLt] at h1
    simp at h1
  have hout_not_col : ∀ v : Fin n, C.output ≠ n + v.val := by
    intro v heq
    have h1 := hrep v v
    unfold Circuit.eval Circuit.wires at h1
    change (evalG C.gates (oneEach v v)).getD C.output false = _ at h1
    rw [heq, evalG_prefix C.gates (oneEach v v) (n + v.val) (by simp [oneEach]),
        getD_oneEach_r v v v.val v.isLt] at h1
    simp at h1
  have hrow : ∀ u1 u2 : Fin n,
      readsIn C (Finset.range C.size) u1.val = 0 →
      readsIn C (Finset.range C.size) u2.val = 0 → u1 = u2 := by
    intro u1 u2 h1 h2
    have hno1 := readsIn_zero_mem C u1.val h1
    have hno2 := readsIn_zero_mem C u2.val h2
    have hsame : ∀ v : Fin n,
        decide (v.val ≠ u1.val ∧ v.val ≠ (u1.val + 1) % n) =
        decide (v.val ≠ u2.val ∧ v.val ≠ (u2.val + 1) % n) := by
      intro v
      have hr1 : C.eval (oneEach u1 v) = decide (v.val ≠ u1.val ∧ v.val ≠ (u1.val + 1) % n) := hrep u1 v
      have hr2 : C.eval (oneEach u2 v) = decide (v.val ≠ u2.val ∧ v.val ≠ (u2.val + 1) % n) := hrep u2 v
      rw [← hr1, ← hr2]
      unfold Circuit.eval Circuit.wires
      have hag := (evalG_agree_outside C.gates (oneEach u1 v) (oneEach u2 v) {u1.val, u2.val}
        (by simp [oneEach])
        (fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact oneEach_agree_row u1 u2 v k hk.1 hk.2)
        (fun g hg i hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hno1 g hg (h ▸ hi), fun h => hno2 g hg (h ▸ hi)⟩)).2
      exact hag C.output (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hout_not_row u1, hout_not_row u2⟩)
    have ha := hsame u1
    simp only [ne_eq, not_true_eq_false, false_and, decide_false] at ha
    have ha' : u1.val = u2.val ∨ u1.val = (u2.val + 1) % n := by
      by_contra hne
      push Not at hne
      rw [decide_eq_true hne] at ha
      cases ha
    let v1 : Fin n := ⟨(u1.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hb := hsame v1
    have hbf : decide (v1.val ≠ u1.val ∧ v1.val ≠ (u1.val + 1) % n) = false := by
      simp [v1]
    rw [hbf] at hb
    have hb' : (u1.val + 1) % n = u2.val ∨ (u1.val + 1) % n = (u2.val + 1) % n := by
      by_contra hne
      push Not at hne
      rw [decide_eq_true (by simpa [v1] using hne)] at hb
      cases hb
    ext
    rcases ha' with h | h
    · exact h
    · rcases hb' with h' | h'
      · exfalso
        have hstep : ((u2.val + 1) % n + 1) % n = u2.val := by rw [← h]; exact h'
        rw [Nat.mod_add_mod] at hstep
        have hmod : (u2.val + 2) % n = u2.val := by simpa [Nat.add_assoc] using hstep
        have hu2 := u2.isLt
        by_cases hc : u2.val + 2 < n
        · rw [Nat.mod_eq_of_lt hc] at hmod; omega
        · have : (u2.val + 2) % n = u2.val + 2 - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      · exfalso
        have hu1 := u1.isLt; have hu2 := u2.isLt
        have heq1 : u1.val = (u2.val + 1) % n := h
        have hstep : (u1.val + 1) % n = (u2.val + 1) % n := h'
        by_cases c1 : u1.val + 1 < n <;> by_cases c2 : u2.val + 1 < n
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hstep; rw [Nat.mod_eq_of_lt c2] at heq1; omega
        · rw [Nat.mod_eq_of_lt c1] at hstep
          have : (u2.val + 1) % n = 0 := by
            have : u2.val + 1 = n := by omega
            rw [this, Nat.mod_self]
          rw [this] at hstep heq1; omega
        · rw [Nat.mod_eq_of_lt c2] at hstep heq1
          have : (u1.val + 1) % n = 0 := by
            have : u1.val + 1 = n := by omega
            rw [this, Nat.mod_self]
          rw [this] at hstep; omega
        · have h1n : u1.val + 1 = n := by omega
          have h2n : u2.val + 1 = n := by omega
          rw [h2n, Nat.mod_self] at heq1; omega
  have hcol : ∀ v1 v2 : Fin n,
      readsIn C (Finset.range C.size) (n + v1.val) = 0 →
      readsIn C (Finset.range C.size) (n + v2.val) = 0 → v1 = v2 := by
    intro v1 v2 h1 h2
    have hno1 := readsIn_zero_mem C (n + v1.val) h1
    have hno2 := readsIn_zero_mem C (n + v2.val) h2
    have hsame : ∀ u : Fin n,
        decide (v1.val ≠ u.val ∧ v1.val ≠ (u.val + 1) % n) =
        decide (v2.val ≠ u.val ∧ v2.val ≠ (u.val + 1) % n) := by
      intro u
      have hr1 : C.eval (oneEach u v1) = decide (v1.val ≠ u.val ∧ v1.val ≠ (u.val + 1) % n) := hrep u v1
      have hr2 : C.eval (oneEach u v2) = decide (v2.val ≠ u.val ∧ v2.val ≠ (u.val + 1) % n) := hrep u v2
      rw [← hr1, ← hr2]
      unfold Circuit.eval Circuit.wires
      have hag := (evalG_agree_outside C.gates (oneEach u v1) (oneEach u v2) {n + v1.val, n + v2.val}
        (by simp [oneEach])
        (fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact oneEach_agree_col u v1 v2 k hk.1 hk.2)
        (fun g hg i hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hno1 g hg (h ▸ hi), fun h => hno2 g hg (h ▸ hi)⟩)).2
      exact hag C.output (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hout_not_col v1, hout_not_col v2⟩)
    have ha := hsame v1
    simp only [ne_eq, not_true_eq_false, false_and, decide_false] at ha
    have ha' : v2.val = v1.val ∨ v2.val = (v1.val + 1) % n := by
      by_contra hne
      push Not at hne
      rw [decide_eq_true hne] at ha
      cases ha
    let u1 : Fin n := ⟨(v1.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    have hu1_succ : (u1.val + 1) % n = v1.val := by
      have hv1 := v1.isLt
      by_cases h0 : v1.val = 0
      · have : u1.val = n - 1 := by simp [u1, h0, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
        rw [this, show n - 1 + 1 = n by omega, Nat.mod_self, h0]
      · have : u1.val = v1.val - 1 := by
          simp only [u1]
          have : v1.val + n - 1 = (v1.val - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, show v1.val - 1 + 1 = v1.val by omega, Nat.mod_eq_of_lt hv1]
    have hb := hsame u1
    have hbf : decide (v1.val ≠ u1.val ∧ v1.val ≠ (u1.val + 1) % n) = false := by
      simp [hu1_succ]
    rw [hbf] at hb
    have hb' : v2.val = u1.val ∨ v2.val = v1.val := by
      by_contra hne
      push Not at hne
      rw [decide_eq_true (by rw [hu1_succ]; exact hne)] at hb
      cases hb
    ext
    rcases hb' with h | h
    · rcases ha' with h' | h'
      · exact h'.symm
      · exfalso
        have hv1 := v1.isLt
        have heq2 : (v2.val + 1) % n = v1.val := by rw [h]; exact hu1_succ
        have hstep : ((v1.val + 1) % n + 1) % n = v1.val := by rw [← h']; exact heq2
        rw [Nat.mod_add_mod] at hstep
        have hmod : (v1.val + 2) % n = v1.val := by simpa [Nat.add_assoc] using hstep
        by_cases hc : v1.val + 2 < n
        · rw [Nat.mod_eq_of_lt hc] at hmod; omega
        · have : (v1.val + 2) % n = v1.val + 2 - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
    · exact h.symm
  refine ⟨hrow, hcol, ?_⟩
  classical
  let P : ℕ → Prop := fun w => 1 ≤ readsIn C (Finset.range C.size) w
  let S := Finset.range (n + n)
  let A := @Finset.filter ℕ P (fun _ => Classical.propDecidable _) S
  let B := @Finset.filter ℕ (fun w => ¬ P w) (fun _ => Classical.propDecidable _) S
  have hsum : A.card + B.card = S.card := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_filter] at hxA hxB
      exact hxB.2 hxA.2
    have hunion : A ∪ B = S := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hScard : S.card = n + n := Finset.card_range (n + n)
  let B1 := B.filter (fun w => w < n)
  let B2 := B.filter (fun w => ¬ w < n)
  have hB1 : B1.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [B1, B, S, P, Finset.mem_filter, Finset.mem_range, not_le, Nat.lt_one_iff] at hx hy
    have := hrow ⟨x, hx.2⟩ ⟨y, hy.2⟩ hx.1.2 hy.1.2
    exact congrArg Fin.val this
  have hB2 : B2.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [B2, B, S, P, Finset.mem_filter, Finset.mem_range, not_le, Nat.lt_one_iff] at hx hy
    have hxn : n + (x - n) = x := by omega
    have hyn : n + (y - n) = y := by omega
    have hx0 : readsIn C (Finset.range C.size) (n + (x - n)) = 0 := by rw [hxn]; exact hx.1.2
    have hy0 : readsIn C (Finset.range C.size) (n + (y - n)) = 0 := by rw [hyn]; exact hy.1.2
    have := hcol ⟨x - n, by omega⟩ ⟨y - n, by omega⟩ hx0 hy0
    have := congrArg Fin.val this
    dsimp at this; omega
  have hBcard : B.card ≤ 2 := by
    have hdisjB : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [B1, B2, Finset.mem_filter] at hx1 hx2
      exact hx2.2 hx1.2
    have hunionB : B1 ∪ B2 = B := by
      ext x
      simp only [B1, B2, Finset.mem_union, Finset.mem_filter]
      tauto
    have hsplit : B1.card + B2.card = B.card := by
      rw [← Finset.card_union_of_disjoint hdisjB, hunionB]
    omega
  have hAeq : A = @Finset.filter ℕ (fun w => 1 ≤ readsIn C (Finset.range C.size) w)
      (fun d1 => Classical.propDecidable _) (Finset.range (n + n)) := rfl
  rw [← hAeq]
  omega

end PEqualNP.Outside.L_meta_20817

theorem PEqualNP.Outside.L_meta_20817 :
    ∀ (n : ℕ), 3 ≤ n → ∀ (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.Represents.Represents (fun u v : Fin n => decide (v.val ≠ u.val ∧ v.val ≠ (u.val + 1) % n)) C →
  (∀ u1 u2 : Fin n,
    PEqualNP.MetaComplexity.NestedCover.readsIn C (Finset.range C.size) u1.val = 0 →
    PEqualNP.MetaComplexity.NestedCover.readsIn C (Finset.range C.size) u2.val = 0 → u1 = u2) ∧
  (∀ v1 v2 : Fin n,
    PEqualNP.MetaComplexity.NestedCover.readsIn C (Finset.range C.size) (n + v1.val) = 0 →
    PEqualNP.MetaComplexity.NestedCover.readsIn C (Finset.range C.size) (n + v2.val) = 0 → v1 = v2) ∧
  n + n ≤ (@Finset.filter ℕ
      (fun w => 1 ≤ PEqualNP.MetaComplexity.NestedCover.readsIn C (Finset.range C.size) w)
      (fun d1 => Classical.propDecidable _) (Finset.range (n + n))).card + 2 :=
  PEqualNP.Outside.L_meta_20817.L_meta_20817_body