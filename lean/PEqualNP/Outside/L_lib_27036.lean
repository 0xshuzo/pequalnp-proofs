import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27036

def adj : List (List ℕ) :=
  [[1, 2, 3], [0, 2, 5], [0, 1, 7], [1, 4], [1, 2], [2, 6], [0, 2], [0, 8], [0, 1]]

def hasOut (mask : ℕ) (v : ℕ) : Bool :=
  (adj.getD v []).any (fun w => mask.testBit w)

def peelStep (mask : ℕ) : ℕ :=
  (List.range 9).foldl (fun acc v => if mask.testBit v && hasOut mask v then acc ||| (1 <<< v) else acc) 0

def peelN : ℕ → ℕ → ℕ
  | 0, mask => mask
  | k + 1, mask => peelN k (peelStep mask)

lemma all_adj_lt : ∀ v < 9, ∀ w ∈ adj.getD v [], w < 9 := by decide

lemma peel01 : peelN 9 (511 ^^^ 1 ^^^ 2) = 0 := by decide
lemma peel02 : peelN 9 (511 ^^^ 1 ^^^ 4) = 0 := by decide
lemma peel12 : peelN 9 (511 ^^^ 2 ^^^ 4) = 0 := by decide

lemma testBit_peelStep (mask v : ℕ) (hv : v < 9) (hm : mask.testBit v = true)
    (ho : hasOut mask v = true) : (peelStep mask).testBit v = true := by
  have haux : ∀ (l : List ℕ) (acc : ℕ),
      (acc.testBit v = true ∨ (v ∈ l ∧ mask.testBit v = true ∧ hasOut mask v = true)) →
      (l.foldl (fun acc u => if mask.testBit u && hasOut mask u then acc ||| (1 <<< u) else acc) acc).testBit v = true := by
    intro l
    induction l with
    | nil =>
      intro acc h
      rcases h with h | ⟨h, _, _⟩
      · exact h
      · cases h
    | cons u rest ih =>
      intro acc h
      apply ih
      rcases h with h | ⟨hmem, hm', ho'⟩
      · left
        by_cases hcond : (mask.testBit u && hasOut mask u) = true
        · simp [hcond, Nat.testBit_or, h]
        · simp [hcond, h]
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hrest
        · left
          simp [hm', ho', Nat.testBit_or, Nat.testBit_shiftLeft]
        · right
          exact ⟨hrest, hm', ho'⟩
  exact haux (List.range 9) 0 (Or.inr ⟨List.mem_range.mpr hv, hm, ho⟩)

lemma mem_peelN (B : ℕ → Prop) (hB_lt : ∀ v, B v → v < 9)
    (hB_out : ∀ v, B v → ∃ w, B w ∧ w ∈ adj.getD v []) :
    ∀ k mask, (∀ v, B v → mask.testBit v = true) →
      ∀ v, B v → (peelN k mask).testBit v = true := by
  intro k
  induction k with
  | zero => intro mask h v hv; exact h v hv
  | succ k ih =>
    intro mask h
    apply ih
    intro v hv
    apply testBit_peelStep mask v (hB_lt v hv) (h v hv)
    rcases hB_out v hv with ⟨w, hwB, hwadj⟩
    unfold hasOut
    exact List.any_eq_true.mpr ⟨w, hwadj, h w hwB⟩

lemma walk_lt (r : ℕ → ℕ) (hr0 : r 0 < 9) (hstep : ∀ i, r (i + 1) ∈ adj.getD (r i) []) :
    ∀ i, r i < 9 := by
  intro i
  induction i with
  | zero => exact hr0
  | succ i ih => exact all_adj_lt (r i) ih (r (i + 1)) (hstep i)

lemma walk_hits_pair (r : ℕ → ℕ) (hr0 : r 0 < 9) (hstep : ∀ i, r (i + 1) ∈ adj.getD (r i) [])
    (u v mask : ℕ) (hpeel : peelN 9 mask = 0)
    (hmask : ∀ w < 9, w ≠ u → w ≠ v → mask.testBit w = true)
    (hu : ¬ ∃ i, r i = u) (hv : ¬ ∃ i, r i = v) : False := by
  have hlt := walk_lt r hr0 hstep
  have h0 : (peelN 9 mask).testBit (r 0) = true := by
    apply mem_peelN (fun w => ∃ i, r i = w)
    · rintro w ⟨i, rfl⟩; exact hlt i
    · rintro w ⟨i, rfl⟩; exact ⟨r (i + 1), ⟨i + 1, rfl⟩, hstep i⟩
    · rintro w ⟨i, rfl⟩
      exact hmask (r i) (hlt i) (fun h => hu ⟨i, h⟩) (fun h => hv ⟨i, h⟩)
    · exact ⟨0, rfl⟩
  rw [hpeel] at h0
  simp at h0

lemma mask01_ok : ∀ w < 9, w ≠ 0 → w ≠ 1 → (511 ^^^ 1 ^^^ 2 : ℕ).testBit w = true := by decide
lemma mask02_ok : ∀ w < 9, w ≠ 0 → w ≠ 2 → (511 ^^^ 1 ^^^ 4 : ℕ).testBit w = true := by decide
lemma mask12_ok : ∀ w < 9, w ≠ 1 → w ≠ 2 → (511 ^^^ 2 ^^^ 4 : ℕ).testBit w = true := by decide

end PEqualNP.Outside.L_lib_27036

theorem PEqualNP.Outside.L_lib_27036 : (let N : List (List ℕ) := [[1, 2, 3], [0, 2, 5], [0, 1, 7], [1, 4], [1, 2], [2, 6], [0, 2], [0, 8], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hp_step : ∀ i, p (i + 1) ∈ PEqualNP.Outside.L_lib_27036.adj.getD (p i) [] := fun i => (hstep i).1
  have hq_step : ∀ i, q (i + 1) ∈ PEqualNP.Outside.L_lib_27036.adj.getD (q i) [] := fun i => (hstep i).2
  by_cases hp0' : ∃ i, p i = 0
  · rcases hp0' with ⟨ip, hip⟩
    have hq0' : ¬ ∃ j, q j = 0 := by rintro ⟨jq, hjq⟩; exact hdisj ip jq (by omega)
    by_cases hp1' : ∃ i, p i = 1
    · rcases hp1' with ⟨ip1, hip1⟩
      have hq1' : ¬ ∃ j, q j = 1 := by rintro ⟨jq, hjq⟩; exact hdisj ip1 jq (by omega)
      exact PEqualNP.Outside.L_lib_27036.walk_hits_pair q (by omega) hq_step 0 1 (511 ^^^ 1 ^^^ 2)
        PEqualNP.Outside.L_lib_27036.peel01 PEqualNP.Outside.L_lib_27036.mask01_ok hq0' hq1'
    · by_cases hp2' : ∃ i, p i = 2
      · rcases hp2' with ⟨ip2, hip2⟩
        have hq2' : ¬ ∃ j, q j = 2 := by rintro ⟨jq, hjq⟩; exact hdisj ip2 jq (by omega)
        exact PEqualNP.Outside.L_lib_27036.walk_hits_pair q (by omega) hq_step 0 2 (511 ^^^ 1 ^^^ 4)
          PEqualNP.Outside.L_lib_27036.peel02 PEqualNP.Outside.L_lib_27036.mask02_ok hq0' hq2'
      · exact PEqualNP.Outside.L_lib_27036.walk_hits_pair p (by omega) hp_step 1 2 (511 ^^^ 2 ^^^ 4)
          PEqualNP.Outside.L_lib_27036.peel12 PEqualNP.Outside.L_lib_27036.mask12_ok hp1' hp2'
  · by_cases hp1' : ∃ i, p i = 1
    · by_cases hp2' : ∃ i, p i = 2
      · rcases hp1' with ⟨ip1, hip1⟩
        rcases hp2' with ⟨ip2, hip2⟩
        have hq1' : ¬ ∃ j, q j = 1 := by rintro ⟨jq, hjq⟩; exact hdisj ip1 jq (by omega)
        have hq2' : ¬ ∃ j, q j = 2 := by rintro ⟨jq, hjq⟩; exact hdisj ip2 jq (by omega)
        exact PEqualNP.Outside.L_lib_27036.walk_hits_pair q (by omega) hq_step 1 2 (511 ^^^ 2 ^^^ 4)
          PEqualNP.Outside.L_lib_27036.peel12 PEqualNP.Outside.L_lib_27036.mask12_ok hq1' hq2'
      · exact PEqualNP.Outside.L_lib_27036.walk_hits_pair p (by omega) hp_step 0 2 (511 ^^^ 1 ^^^ 4)
          PEqualNP.Outside.L_lib_27036.peel02 PEqualNP.Outside.L_lib_27036.mask02_ok hp0' hp2'
    · exact PEqualNP.Outside.L_lib_27036.walk_hits_pair p (by omega) hp_step 0 1 (511 ^^^ 1 ^^^ 2)
        PEqualNP.Outside.L_lib_27036.peel01 PEqualNP.Outside.L_lib_27036.mask01_ok hp0' hp1'
