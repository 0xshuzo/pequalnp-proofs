import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18808.Protocol

open PEqualNP.MetaComplexity

private def leafLabel {n : ℕ} : (F : DMFormula n) → Fin F.leaves → Fin n
  | .lit i _, _ => i
  | .and a b, x => Fin.addCases (leafLabel a) (leafLabel b) x
  | .or a b, x => Fin.addCases (leafLabel a) (leafLabel b) x

-- Construct the canonical rectangles as in L-meta-531, with their literal labels preserved.
private theorem partition_splitUnique {m n : ℕ} {P : Fin (m + n) → Prop}
    (h : ((∃! i : Fin m, P (Fin.castAdd n i)) ∧ (∀ j : Fin n, ¬ P (Fin.natAdd m j))) ∨
      ((∀ i : Fin m, ¬ P (Fin.castAdd n i)) ∧ (∃! j : Fin n, P (Fin.natAdd m j)))) :
    ∃! i, P i := by
  rcases h with ⟨⟨i, hi, hunique⟩, hnone⟩ | ⟨hnone, ⟨j, hj, hunique⟩⟩
  · refine ⟨Fin.castAdd n i, hi, ?_⟩
    intro k
    refine Fin.addCases (motive := fun k => P k → k = Fin.castAdd n i) ?_ ?_ k
    · intro k hk
      exact congrArg (Fin.castAdd n) (hunique k hk)
    · intro k hk
      exact (hnone k hk).elim
  · refine ⟨Fin.natAdd m j, hj, ?_⟩
    intro k
    refine Fin.addCases (motive := fun k => P k → k = Fin.natAdd m j) ?_ ?_ k
    · intro k hk
      exact (hnone k hk).elim
    · intro k hk
      exact congrArg (Fin.natAdd m) (hunique k hk)

private theorem partition_formulaRectanglesStrong {n : ℕ}
    (φ : PEqualNP.MetaComplexity.DMFormula n)
    (mono : PEqualNP.MetaComplexity.DMFormula.rec
      (motive := fun _ : PEqualNP.MetaComplexity.DMFormula n => Prop)
      (fun (_ : Fin n) (c : Bool) => c = true) (fun _ _ p q => p ∧ q) (fun _ _ p q => p ∧ q) φ) :
    ∃ (X Y : Fin φ.leaves → (Fin n → Bool) → Prop) (label : Fin φ.leaves → Fin n),
      (∀ x y, φ.eval x = true → φ.eval y = false → ∃! i, X i x ∧ Y i y) ∧
        (∀ i x, X i x → φ.eval x = true ∧ x (label i) = true) ∧
        (∀ i y, Y i y → φ.eval y = false ∧ y (label i) = false) ∧
        label = leafLabel φ := by
  induction φ with
  | lit v c =>
      change c = true at mono
      subst c
      refine ⟨fun _ x => x v = true, fun _ y => y v = false, fun _ => v, ?_, ?_, ?_, rfl⟩
      · intro x y hx hy
        change ∃! _i : Fin 1, x v = true ∧ y v = false
        exact ⟨0, ⟨by simpa [PEqualNP.MetaComplexity.DMFormula.eval] using hx,
          by simpa [PEqualNP.MetaComplexity.DMFormula.eval] using hy⟩,
          fun i _ => Subsingleton.elim i 0⟩
      · intro i x hx
        exact ⟨by simpa [PEqualNP.MetaComplexity.DMFormula.eval] using hx, hx⟩
      · intro i y hy
        exact ⟨by simpa [PEqualNP.MetaComplexity.DMFormula.eval] using hy, hy⟩
  | and a b ihA ihB =>
      obtain ⟨XA, YA, LA, totalA, xA, yA, eqA⟩ := ihA mono.1
      obtain ⟨XB, YB, LB, totalB, xB, yB, eqB⟩ := ihB mono.2
      let X : Fin (a.leaves + b.leaves) → (Fin n → Bool) → Prop :=
        Fin.addCases (fun i x => XA i x ∧ b.eval x = true) (fun i x => XB i x ∧ a.eval x = true)
      let Y : Fin (a.leaves + b.leaves) → (Fin n → Bool) → Prop :=
        Fin.addCases YA (fun i y => YB i y ∧ a.eval y = true)
      let label : Fin (a.leaves + b.leaves) → Fin n := Fin.addCases LA LB
      refine ⟨X, Y, label, ?_, ?_, ?_, ?_⟩
      · intro x y hx hy
        have hx' : a.eval x = true ∧ b.eval x = true := by
          simpa only [PEqualNP.MetaComplexity.DMFormula.eval, Bool.and_eq_true_iff] using hx
        apply partition_splitUnique
        cases ha : a.eval y with
        | false =>
            left
            constructor
            · simpa [X, Y, hx'.2] using totalA x y hx'.1 ha
            · intro i
              simp [X, Y, ha, Fin.addCases_right]
        | true =>
            right
            have hb : b.eval y = false := by
              simpa [PEqualNP.MetaComplexity.DMFormula.eval, ha] using hy
            constructor
            · intro i hi
              have hLeft : YA i y := by simpa [Y] using hi.2
              have hFalse := (yA i y hLeft).1
              simp [ha] at hFalse
            · simpa [X, Y, hx'.1, ha, Fin.addCases_right] using totalB x y hx'.2 hb
      · intro i
        induction i using Fin.addCases with
        | left i =>
            intro x hx
            have h : XA i x ∧ b.eval x = true := by simpa [X] using hx
            obtain ⟨ha, hv⟩ := xA i x h.1
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, ha, h.2],
              by simpa [label] using hv⟩
        | right i =>
            intro x hx
            have h : XB i x ∧ a.eval x = true := by simpa [X, Fin.addCases_right] using hx
            obtain ⟨hb, hv⟩ := xB i x h.1
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, hb, h.2],
              by simpa [label, Fin.addCases_right] using hv⟩
      · intro i
        induction i using Fin.addCases with
        | left i =>
            intro y hy
            have h : YA i y := by simpa [Y] using hy
            obtain ⟨ha, hv⟩ := yA i y h
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, ha],
              by simpa [label] using hv⟩
        | right i =>
            intro y hy
            have h : YB i y ∧ a.eval y = true := by simpa [Y, Fin.addCases_right] using hy
            obtain ⟨hb, hv⟩ := yB i y h.1
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, hb],
              by simpa [label, Fin.addCases_right] using hv⟩
      · simp only [label, leafLabel, eqA, eqB]; rfl
  | or a b ihA ihB =>
      obtain ⟨XA, YA, LA, totalA, xA, yA, eqA⟩ := ihA mono.1
      obtain ⟨XB, YB, LB, totalB, xB, yB, eqB⟩ := ihB mono.2
      let X : Fin (a.leaves + b.leaves) → (Fin n → Bool) → Prop :=
        Fin.addCases XA (fun i x => XB i x ∧ a.eval x = false)
      let Y : Fin (a.leaves + b.leaves) → (Fin n → Bool) → Prop :=
        Fin.addCases (fun i y => YA i y ∧ b.eval y = false) (fun i y => YB i y ∧ a.eval y = false)
      let label : Fin (a.leaves + b.leaves) → Fin n := Fin.addCases LA LB
      refine ⟨X, Y, label, ?_, ?_, ?_, ?_⟩
      · intro x y hx hy
        have hy' : a.eval y = false ∧ b.eval y = false := by
          simpa only [PEqualNP.MetaComplexity.DMFormula.eval, Bool.or_eq_false_iff] using hy
        apply partition_splitUnique
        cases ha : a.eval x with
        | false =>
            right
            have hb : b.eval x = true := by
              simpa [PEqualNP.MetaComplexity.DMFormula.eval, ha] using hx
            constructor
            · intro i hi
              have hLeft : XA i x := by simpa [X] using hi.1
              have hTrue := (xA i x hLeft).1
              simp [ha] at hTrue
            · simpa [X, Y, hy'.1, ha, Fin.addCases_right] using totalB x y hb hy'.2
        | true =>
            left
            constructor
            · simpa [X, Y, hy'.2] using totalA x y ha hy'.1
            · intro i
              simp [X, Y, ha, Fin.addCases_right]
      · intro i
        induction i using Fin.addCases with
        | left i =>
            intro x hx
            have h : XA i x := by simpa [X] using hx
            obtain ⟨ha, hv⟩ := xA i x h
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, ha],
              by simpa [label] using hv⟩
        | right i =>
            intro x hx
            have h : XB i x ∧ a.eval x = false := by simpa [X, Fin.addCases_right] using hx
            obtain ⟨hb, hv⟩ := xB i x h.1
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, hb],
              by simpa [label, Fin.addCases_right] using hv⟩
      · intro i
        induction i using Fin.addCases with
        | left i =>
            intro y hy
            have h : YA i y ∧ b.eval y = false := by simpa [Y] using hy
            obtain ⟨ha, hv⟩ := yA i y h.1
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, ha, h.2],
              by simpa [label] using hv⟩
        | right i =>
            intro y hy
            have h : YB i y ∧ a.eval y = false := by simpa [Y, Fin.addCases_right] using hy
            obtain ⟨hb, hv⟩ := yB i y h.1
            exact ⟨by simp [PEqualNP.MetaComplexity.DMFormula.eval, hb, h.2],
              by simpa [label, Fin.addCases_right] using hv⟩
      · simp only [label, leafLabel, eqA, eqB]; rfl

noncomputable def degree {n : ℕ} (i : Fin n) (F : DMFormula n) : ℕ :=
  DMFormula.rec (motive := fun _ => ℕ) (fun j _ => if j = i then 1 else 0)
    (fun _ _ a b => a + b) (fun _ _ a b => max a b) F

noncomputable def positive {n : ℕ} (F : DMFormula n) : Bool :=
  DMFormula.rec (motive := fun _ => Bool) (fun _ b => b)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b) F

private theorem mono_of_positive {n : ℕ} (F : DMFormula n) (hp : positive F = true) :
    DMFormula.rec (motive := fun _ : DMFormula n => Prop)
      (fun (_ : Fin n) (c : Bool) => c = true) (fun _ _ p q => p ∧ q) (fun _ _ p q => p ∧ q) F := by
  induction F with
  | lit _ _ => exact hp
  | and _ _ ihA ihB =>
    exact ⟨ihA (Bool.and_eq_true_iff.mp hp).1, ihB (Bool.and_eq_true_iff.mp hp).2⟩
  | or _ _ ihA ihB =>
    exact ⟨ihA (Bool.and_eq_true_iff.mp hp).1, ihB (Bool.and_eq_true_iff.mp hp).2⟩

private theorem degree_le_labels {n : ℕ} (F : DMFormula n) (i : Fin n) :
    degree i F ≤ Fintype.card {j : Fin F.leaves // leafLabel F j = i} := by
  have count (m : ℕ) (f : Fin m → Fin n) :
      Fintype.card {j : Fin m // f j = i} = ∑ j : Fin m, if f j = i then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter]
  simp only [count]
  induction F with
  | lit j b =>
    change (if j = i then 1 else 0) ≤ ∑ _ : Fin 1, if j = i then 1 else 0
    simp
  | and a b ihA ihB =>
    change degree i a + degree i b ≤ ∑ j : Fin (a.leaves + b.leaves),
      if Fin.addCases (leafLabel a) (leafLabel b) j = i then 1 else 0
    rw [Fin.sum_univ_add]
    simpa only [Fin.addCases_left, Fin.addCases_right] using Nat.add_le_add ihA ihB
  | or a b ihA ihB =>
    change max (degree i a) (degree i b) ≤ ∑ j : Fin (a.leaves + b.leaves),
      if Fin.addCases (leafLabel a) (leafLabel b) j = i then 1 else 0
    rw [Fin.sum_univ_add]
    have sumBound := Nat.add_le_add ihA ihB
    exact (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans
      (by simpa only [Fin.addCases_left, Fin.addCases_right] using sumBound)

theorem partitionFormula (n : ℕ) (F : DMFormula n) (hp : positive F = true) :
    ∃ (A B : Fin F.leaves → (Fin n → Bool) → Prop) (tag : Fin F.leaves → Fin n),
      (∀ i x, A i x → x (tag i) = true) ∧
      (∀ i y, B i y → y (tag i) = false) ∧
      (∀ x y, F.eval x = true → F.eval y = false → ∃! i, A i x ∧ B i y) ∧
      (∀ v, degree v F ≤ Fintype.card {i : Fin F.leaves // tag i = v}) := by
  obtain ⟨A, B, label, partition, hA, hB, eq⟩ :=
    partition_formulaRectanglesStrong F (mono_of_positive F hp)
  exact ⟨A, B, label, (fun i x hx => (hA i x hx).2), (fun i y hy => (hB i y hy).2),
    partition, (fun v => by rw [eq]; exact degree_le_labels F v)⟩

end PEqualNP.Outside.L_meta_18808.Protocol

namespace PEqualNP.Outside.L_meta_18808.Table

open PEqualNP.GenericRejection

def inc (p l : Fin 7) : Prop := p = l ∨ p = l + 1 ∨ p = l + 3
private def lines (l : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter (fun p => p = l ∨ p = l + 1 ∨ p = l + 3)

private def pointData : ℕ := 0x6435360d1d6a22c8
private def lineData : ℕ := 0x6dadb246da489200
private def starData : ℕ := (((0x29394 * 0x10000000000000000 + 0x60f7358b52507314) * 0x10000000000000000 + 0x83104148ae0e4354) * 0x10000000000000000 + 0x549c53311e30c980)
private def masksData : ℕ := (((0x2081840a409112 * 0x10000000000000000 + 0x818bc08308409902) * 0x10000000000000000 + 0xa5a0c086224cac28) * 0x10000000000000000 + 0x22e461439197177f)
private def weightData : ℕ := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x145965965965a7 * 0x10000000000000000 + 0x5a769a5964539d35) * 0x10000000000000000 + 0x919d359359359359) * 0x10000000000000000 + 0x30114d6454516453) * 0x10000000000000000 + 0x4535939d30116969) * 0x10000000000000000 + 0xd65964d65965a74d) * 0x10000000000000000 + 0x65964d65a7693591) * 0x10000000000000000 + 0x5144564d64d14c04) * 0x10000000000000000 + 0xe745a9d659359659) * 0x10000000000000000 + 0x65935965939d6593) * 0x10000000000000000 + 0x9d15966945165a75) * 0x10000000000000000 + 0x965965a759a4534d) * 0x10000000000000000 + 0x14c04d16a7593596) * 0x10000000000000000 + 0x5935964e75934565) * 0x10000000000000000 + 0x145969d14d14d301) * 0x10000000000000000 + 0x34565965969d669a) * 0x10000000000000000 + 0x5964e75a74d65935) * 0x10000000000000000 + 0x964d159451144059) * 0x10000000000000000 + 0x35934e74d15934d6) * 0x10000000000000000 + 0x4e74d16969d65965) * 0x10000000000000000 + 0x969d659659669651) * 0x10000000000000000 + 0x45965914da5969d3) * 0x10000000000000000 + 0x5969d65965a76914) * 0x10000000000000000 + 0xd34c04675935964d) * 0x10000000000000000 + 0x64d6454516453596) * 0x10000000000000000 + 0x6a75964d65a74d14) * 0x10000000000000000 + 0xd30115965969da59) * 0x10000000000000000 + 0x64d69d3593591514) * 0x10000000000000000 + 0x4564d64da5a75965) * 0x10000000000000000 + 0x910135934e74564d) * 0x10000000000000000 + 0x34e74569d6596596) * 0x10000000000000000 + 0x5966945165965a75) * 0x10000000000000000 + 0xa759659a4534da5a) * 0x10000000000000000 + 0x75964404d34d14d3) * 0x10000000000000000 + 0x4d15a75965965145) * 0x10000000000000000 + 0x914d69d10134d345) * 0x10000000000000000 + 0x65936965a75969d6) * 0x10000000000000000 + 0x5966934d34675965) * 0x10000000000000000 + 0x965945115934405a) * 0x10000000000000000 + 0x74d34d159359a9d6) * 0x10000000000000000 + 0x5965a74d34d15965) * 0x10000000000000000 + 0x9a5965a759651459) * 0x10000000000000000 + 0x659a5914d39d6596) * 0x10000000000000000 + 0x5a75a75966914d35) * 0x10000000000000000 + 0xa75804d34534d159) * 0x10000000000000000 + 0x65945115936a7596) * 0x10000000000000000 + 0x4d65965939d10134) * 0x10000000000000000 + 0xd15964d65969d659) * 0x10000000000000000 + 0xa4d3467596514591) * 0x10000000000000000 + 0x4da5964d65a75914) * 0x10000000000000000 + 0xc05a74d34564d69d) * 0x10000000000000000 + 0x65a74d345659a596) * 0x10000000000000000 + 0x5945166965964674) * 0x10000000000000000 + 0xd35965965914d39d) * 0x10000000000000000 + 0x65969e759a4d3596) * 0x10000000000000000 + 0x01345345651459a5) * 0x10000000000000000 + 0x914d65964e75914e) * 0x10000000000000000 + 0x75964d65964e7013) * 0x10000000000000000 + 0x4564d65a759a4d15) * 0x10000000000000000 + 0x945116a75935964d) * 0x10000000000000000 + 0x65965935964d6596) * 0x10000000000000000 + 0x4530274d14d69d69) * 0x10000000000000000 + 0xd345669651469659) * 0x10000000000000000 + 0x19d65964d3596596) * 0x10000000000000000 + 0x4674d35965964d35) * 0x10000000000000000 + 0x969e76934d601145) * 0x10000000000000000 + 0x451a467596593596) * 0x10000000000000000 + 0x4d65964d65964d64) * 0x10000000000000000 + 0x539d64d64e701159) * 0x10000000000000000 + 0x35a7691514696596) * 0x10000000000000000 + 0x5914e74d65919d35) * 0x10000000000000000 + 0x964d65964d64d659) * 0x10000000000000000 + 0x30274535969d1694)
private def criticalData : ℕ := (0x569c4db84c4973d * 0x10000000000000000 + 0xd7ca51618d383209)

private def pointAt (r : Fin 21) : Fin 7 := ⟨((pointData >>> (3 * r.val)) % 8) % 7, Nat.mod_lt _ (by decide)⟩
private def lineAt (r : Fin 21) : Fin 7 := ⟨((lineData >>> (3 * r.val)) % 8) % 7, Nat.mod_lt _ (by decide)⟩
private def rowAt (v : Fin 14) (i : Fin 3) : Fin 21 :=
  ⟨((starData >>> (5 * (3 * v.val + i.val))) % 32) % 21, Nat.mod_lt _ (by decide)⟩
private def columnAt (c : Fin 37) : Finset (Fin 7) :=
  Finset.univ.filter fun l => (masksData >>> (7 * c.val)).testBit l.val
private def criticalAt (r : Fin 21) : Fin 37 :=
  ⟨((criticalData >>> (6 * r.val)) % 64) % 37, Nat.mod_lt _ (by decide)⟩
private def positive (r : Fin 21) (i : Fin 14) : Bool :=
  decide (i = Fin.castAdd 7 (pointAt r) ∨ i = Fin.natAdd 7 (lineAt r))
private def negative (c : Fin 37) : Fin 14 → Bool :=
  Fin.append (fun p => decide (p ∈ zeroSet lines (columnAt c))) (fun l => decide (l ∈ columnAt c))
private def weight (r : Fin 21) (c : Fin 37) : ℤ :=
  Int.ofNat ((weightData >>> (6 * (37 * r.val + c.val))) % 64) - 20
private def maskRows (v : Fin 14) (M : Finset (Fin 3)) : Finset (Fin 21) :=
  M.image (rowAt v)
private def mass (v : Fin 14) (M : Finset (Fin 3)) (c : Fin 37) : ℤ :=
  ∑ r ∈ maskRows v M, weight r c

set_option maxHeartbeats 0 in
private theorem edges_exact :
    (∀ r, inc (pointAt r) (lineAt r)) ∧
    ∀ p l, p = l ∨ p = l + 1 ∨ p = l + 3 →
      ∃ r, pointAt r = p ∧ lineAt r = l := by
  unfold inc
  decide +kernel

set_option maxHeartbeats 0 in
private theorem stars_exact :
    ∀ v r, positive r v = true ↔ ∃ a : Fin 3, rowAt v a = r := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem columns_maximal : ∀ c, ∀ l ∉ columnAt c,
    ∃ p ∈ zeroSet lines (columnAt c), p = l ∨ p = l + 1 ∨ p = l + 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem total_weight : (∑ r : Fin 21, ∑ c : Fin 37, weight r c) = 1680 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem pattern_bound : ∀ (v : Fin 14) (M : Finset (Fin 3)),
    (∑ c : Fin 37, if negative c v = false then max 0 (mass v M c) else 0) ≤ 60 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem critical_pattern : ∀ (r : Fin 21) (v : Fin 14) (M : Finset (Fin 3)),
    r ∈ maskRows v M → negative (criticalAt r) v = false →
      0 ≤ mass v M (criticalAt r) → M = Finset.univ := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem overlap : ∀ (v : Fin 14) (M : Finset (Fin 3)), M.Nonempty →
    ∃ (a : Fin 3) (c : Fin 37), a ∈ M ∧ negative c v = false ∧
      0 < mass v M c ∧ 0 < mass v Finset.univ c := by
  decide +kernel

theorem verifyPartition (k : ℕ) (A B : Fin k → (Fin 14 → Bool) → Prop)
    (tag : Fin k → Fin 14) (limit : k ≤ 28)
    (supportsA : ∀ i x, A i x → x (tag i) = true)
    (supportsB : ∀ i y, B i y → y (tag i) = false)
    (covers : ∀ r c, ∃! i, A i (positive r) ∧ B i (negative c)) :
    ∀ p l, inc p l →
      Fintype.card {i : Fin k // tag i = Fin.castAdd 7 p} ≤ 1 ∨
      Fintype.card {i : Fin k // tag i = Fin.natAdd 7 l} ≤ 1 := by
  classical
  let M (i : Fin k) : Finset (Fin 3) := Finset.univ.filter (fun a => A i (positive (rowAt (tag i) a)))
  let rows (i : Fin k) : Finset (Fin 21) := Finset.univ.filter (fun r => A i (positive r))
  have rows_eq (i : Fin k) : rows i = maskRows (tag i) (M i) := by
    ext r
    simp only [rows, M, maskRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hr
      obtain ⟨a, ha⟩ := (stars_exact (tag i) r).mp (supportsA i (positive r) hr)
      exact ⟨a, ha.symm ▸ hr, ha⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha
  let actual (i : Fin k) (c : Fin 37) : ℤ :=
    if B i (negative c) then mass (tag i) (M i) c else 0
  let allowance (i : Fin k) (c : Fin 37) : ℤ :=
    if negative c (tag i) = false then max 0 (mass (tag i) (M i) c) else 0
  let total (i : Fin k) : ℤ := ∑ c : Fin 37, actual i c
  have pointwise (i : Fin k) (c : Fin 37) : actual i c ≤ allowance i c := by
    by_cases hb : B i (negative c)
    · simp only [actual, allowance, hb, supportsB i _ hb, ite_true]
      exact le_max_right _ _
    · unfold actual allowance
      rw [ite_eq_right hb]
      split <;> simp
  have each (i : Fin k) : total i ≤ 60 :=
    (Finset.sum_le_sum fun c _ => pointwise i c).trans (pattern_bound (tag i) (M i))
  have expand (i : Fin k) (c : Fin 37) :
      actual i c = ∑ r : Fin 21, if A i (positive r) ∧ B i (negative c) then weight r c else 0 := by
    by_cases hb : B i (negative c)
    · simp only [actual, hb, ite_true, and_true]
      change (∑ r ∈ maskRows (tag i) (M i), weight r c) = _
      rw [← rows_eq]
      change (∑ r ∈ Finset.univ.filter (fun r => A i (positive r)), weight r c) = _
      rw [Finset.sum_filter]
    · simp [actual, hb]
  have one (r : Fin 21) (c : Fin 37) :
      (∑ i : Fin k, if A i (positive r) ∧ B i (negative c) then weight r c else 0) = weight r c := by
    obtain ⟨i, hi, unique⟩ := covers r c
    rw [Finset.sum_eq_single i]
    · exact ite_eq_left hi
    · intro j _ neq
      exact ite_eq_right (fun hj => neq (unique j hj))
    · simp
  have total_eq : (∑ i : Fin k, total i) = 1680 := by
    calc
      (∑ i : Fin k, total i) =
          ∑ i : Fin k, ∑ c : Fin 37, ∑ r : Fin 21,
            if A i (positive r) ∧ B i (negative c) then weight r c else 0 := by
        simp only [total, expand]
      _ = ∑ c : Fin 37, ∑ r : Fin 21, ∑ i : Fin k,
            if A i (positive r) ∧ B i (negative c) then weight r c else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_comm]
      _ = 1680 := by
        simp only [one]
        rw [Finset.sum_comm]
        exact total_weight
  have totals_tight (i : Fin k) : total i = 60 := by
    have k' : (k : ℤ) ≤ 28 := by exact_mod_cast limit
    have noSlack : (∑ j : Fin k, ((60 : ℤ) - total j)) ≤ 0 := by
      rw [Finset.sum_sub_distrib, total_eq]
      simp
      omega
    have localSlack : 60 - total i ≤ ∑ j : Fin k, (60 - total j) :=
      Finset.single_le_sum (fun j _ => sub_nonneg.mpr (each j)) (Finset.mem_univ i)
    have bound := each i
    omega
  have tight (i : Fin k) (c : Fin 37) : actual i c = allowance i c := by
    have noSlack : (∑ j : Fin 37, (allowance i j - actual i j)) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      change (∑ j : Fin 37, allowance i j) - total i ≤ 0
      have upper := pattern_bound (tag i) (M i)
      change (∑ j : Fin 37, allowance i j) ≤ 60 at upper
      rw [totals_tight]
      omega
    have localSlack : allowance i c - actual i c ≤
        ∑ j : Fin 37, (allowance i j - actual i j) :=
      Finset.single_le_sum (fun j _ => sub_nonneg.mpr (pointwise i j)) (Finset.mem_univ c)
    have bound := pointwise i c
    omega
  have must (i : Fin k) (c : Fin 37) (legal : negative c (tag i) = false)
      (pos : 0 < mass (tag i) (M i) c) : B i (negative c) := by
    by_contra no
    have equal := tight i c
    simp only [actual, allowance, no, legal, ite_true, ite_false, max_eq_right pos.le] at equal
    omega
  have nonempty (i : Fin k) : (M i).Nonempty := by
    by_contra no
    have hempty : M i = ∅ := Finset.not_nonempty_iff_eq_empty.mp no
    have t := totals_tight i
    simp [total, actual, mass, maskRows, hempty] at t
  have singleton (i : Fin k) (full : M i = Finset.univ) :
      Fintype.card {j : Fin k // tag j = tag i} ≤ 1 := by
    rw [Fintype.card_subtype, Finset.card_le_one]
    have only (j : Fin k) (hj : tag j = tag i) : j = i := by
      obtain ⟨a, c, ha, legal, posJ, posI⟩ := overlap (tag j) (M j) (nonempty j)
      have hbJ := must j c legal posJ
      have hbI : B i (negative c) := must i c (by simpa only [hj] using legal)
        (by simpa only [hj, full] using posI)
      let r := rowAt (tag j) a
      have hAj : A j (positive r) := (Finset.mem_filter.mp ha).2
      have hAi : A i (positive r) := by
        have hr : r ∈ maskRows (tag i) (M i) := by
          rw [full]
          exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simp [r, hj]⟩
        rw [← rows_eq] at hr
        exact (Finset.mem_filter.mp hr).2
      obtain ⟨s, _, choose⟩ := covers r c
      exact (choose j ⟨hAj, hbJ⟩).trans (choose i ⟨hAi, hbI⟩).symm
    intro j hj j' hj'
    exact (only j (Finset.mem_filter.mp hj).2).trans (only j' (Finset.mem_filter.mp hj').2).symm
  intro p l flag
  obtain ⟨r, hp, hl⟩ := edges_exact.2 p l flag
  let c := criticalAt r
  obtain ⟨i, ⟨ha, hb⟩, _⟩ := covers r c
  have legal := supportsB i (negative c) hb
  have hr : r ∈ maskRows (tag i) (M i) := by
    rw [← rows_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  have value := tight i c
  simp only [actual, allowance, hb, legal, ite_true] at value
  have nonnegative : (0 : ℤ) ≤ mass (tag i) (M i) c :=
    (le_max_left _ _).trans_eq value.symm
  have full : M i = Finset.univ := critical_pattern r (tag i) (M i) hr legal nonnegative
  have lim := singleton i full
  have sees := supportsA i (positive r) ha
  simp only [positive, hp, hl, decide_eq_true_eq] at sees
  rcases sees with hit | hit
  · exact Or.inl (by simpa only [hit] using lim)
  · exact Or.inr (by simpa only [hit] using lim)

theorem rectangleRigidity (k : ℕ) (A B : Fin k → (Fin 14 → Bool) → Prop)
    (tag : Fin k → Fin 14) (limit : k ≤ 28)
    (supportsA : ∀ i x, A i x → x (tag i) = true)
    (supportsB : ∀ i y, B i y → y (tag i) = false)
    (covers : ∀ a b : Fin 7, inc a b → ∀ Y : Finset (Fin 7),
      let X := zeroSet lines Y
      (∀ v ∉ Y, ∃ u ∈ X, inc u v) →
      ∃! i, A i (fun j => decide (j = Fin.castAdd 7 a ∨ j = Fin.natAdd 7 b)) ∧
        B i (Fin.append (fun u => decide (u ∈ X)) (fun v => decide (v ∈ Y)))) :
    ∀ p l : Fin 7, inc p l →
      Fintype.card {i : Fin k // tag i = Fin.castAdd 7 p} ≤ 1 ∨
      Fintype.card {i : Fin k // tag i = Fin.natAdd 7 l} ≤ 1 := by
  apply verifyPartition k A B tag limit supportsA supportsB
  intro r c
  exact covers (pointAt r) (lineAt r) (edges_exact.1 r) (columnAt c) (columns_maximal c)

end PEqualNP.Outside.L_meta_18808.Table


namespace PEqualNP.Outside.L_meta_18808
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
def validStep (f1 f2 : DMFormula 14) (p1 p2 : Prop) : Prop :=
  p1 ∧ p2 ∧ ¬∃ i : Fin 14, f1 = DMFormula.lit i true ∧ f2 = DMFormula.lit i true

def valid (f : DMFormula 14) : Prop :=
  DMFormula.rec (fun _ b => b = true) validStep validStep f

def fDeg (k : ℕ) : DMFormula 14 → ℕ
  | DMFormula.lit i _ => if (i : ℕ) = k then 1 else 0
  | DMFormula.and f1 f2 => fDeg k f1 + fDeg k f2
  | DMFormula.or f1 f2 => max (fDeg k f1) (fDeg k f2)

lemma fDeg_eq_rec (k : ℕ) (f : DMFormula 14) :
    fDeg k f = DMFormula.rec (fun (i : Fin 14) (_ : Bool) => if (i : ℕ) = k then 1 else 0)
      (fun _ _ a b => a + b) (fun _ _ a b => max a b) f := by
  induction f with
  | lit i b => rfl
  | and f1 f2 ih1 ih2 => simp only [fDeg, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp only [fDeg, ih1, ih2]


def agrees (C : Circuit) := ∀ x : Fin 14 → Bool, C.eval (List.ofFn x) = true ↔
  ∃ p l : Fin 7, p ∈ fanoLines l ∧ x (Fin.castAdd 7 p) = true ∧ x (Fin.natAdd 7 l) = true

theorem sanePositive (F : DMFormula 14) (h : valid F) : Protocol.positive F = true := by
  induction F with
  | lit i b => exact h
  | and A B ia ib =>
    change valid A ∧ valid B ∧ _ at h
    exact Bool.and_eq_true_iff.mpr ⟨ia h.1, ib h.2.1⟩
  | or A B ia ib =>
    change valid A ∧ valid B ∧ _ at h
    exact Bool.and_eq_true_iff.mpr ⟨ia h.1, ib h.2.1⟩

theorem degMatches (F : DMFormula 14) (i : Fin 14) : fDeg i.val F = Protocol.degree i F := by
  induction F with
  | lit j b => simp [fDeg,Protocol.degree,Fin.ext_iff]
  | and A B ia ib => exact congrArg₂ Nat.add ia ib
  | or A B ia ib => exact congrArg₂ Nat.max ia ib

theorem edgeGeometry : ∀ p l : Fin 7, p ∈ fanoLines l ↔ Table.inc p l := by
  unfold Table.inc
  decide +kernel

theorem fixedFormula (C : Circuit) (hc : agrees C) (F : DMFormula 14) (good : valid F)
    (leaves : F.leaves ≤ 28) (agreesF : ∀ x, F.eval x = C.eval (List.ofFn x)) :
    fDeg 0 F ≤ 1 ∨ fDeg 7 F ≤ 1 := by
  have correct (x : Fin 14 → Bool) : C.eval (List.ofFn x) = true ↔
      ∃ a b : Fin 7, Table.inc a b ∧ x (Fin.castAdd 7 a) = true ∧ x (Fin.natAdd 7 b) = true := by
    simpa only [← edgeGeometry] using hc x
  obtain ⟨A,B,tag,supportsA,supportsB,partition,counts⟩ := Protocol.partitionFormula 14 F (sanePositive F good)
  have table := Table.rectangleRigidity F.leaves A B tag (by omega) supportsA supportsB
    (by
      intro a b hab Y X _
      apply partition
      · rw [agreesF]
        exact (correct _).mpr ⟨a,b,hab,by simp,by simp⟩
      · rw [agreesF]
        cases h : C.eval (List.ofFn (Fin.append
          (fun u => decide (u ∈ X)) (fun v => decide (v ∈ Y)))) with
        | false => rfl
        | true =>
          obtain ⟨u,v,huv,hu,hv⟩ := (correct _).mp h
          have hu' : u ∈ X := by simpa only [Fin.append_left, decide_eq_true_eq] using hu
          have hv' : v ∈ Y := by simpa only [Fin.append_right, decide_eq_true_eq] using hv
          change u ∈ Finset.univ.filter (fun p : Fin 7 => ∀ t ∈ Y,
            p ∉ Finset.univ.filter (fun r : Fin 7 => r = t ∨ r = t + 1 ∨ r = t + 3)) at hu'
          exact ((Finset.mem_filter.mp hu').2 v hv'
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)).elim) 0 0 (Or.inl rfl)
  rcases table with h | h
  · left
    exact (degMatches F (Fin.castAdd 7 (0 : Fin 7))).le.trans ((counts _).trans h)
  · right
    exact (degMatches F (Fin.natAdd 7 (0 : Fin 7))).le.trans ((counts _).trans h)

def NoMarked := ∀ C : Circuit, C.size ≤ 27 → IsAO2 14 C → (∀ g ∈ C.gates, g.inputs.Nodup) →
    agrees C → 2 ≤ C.lineDeg 14 {0} → 2 ≤ C.lineDeg 14 {7} → False
theorem fixedEquivalence : (have x1 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ) → PEqualNP.MetaComplexity.DMFormula (14 : ℕ) → Prop → Prop → Prop := fun (x1 x2 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) (x3 x4 : Prop) => x3 ∧ x4 ∧ ¬∃ (x5 : Fin (14 : ℕ)), x1 = PEqualNP.MetaComplexity.DMFormula.lit x5 Bool.true ∧ x2 = PEqualNP.MetaComplexity.DMFormula.lit x5 Bool.true; have x2 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ) → Prop := fun (x2 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) => PEqualNP.MetaComplexity.DMFormula.rec (fun (x3 : Fin (14 : ℕ)) (x4 : Bool) => x4 = Bool.true) x1 x1 x2; have x3 : ℕ → PEqualNP.MetaComplexity.DMFormula (14 : ℕ) → ℕ := fun (x3 : ℕ) (x4 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) => PEqualNP.MetaComplexity.DMFormula.rec (fun (x5 : Fin (14 : ℕ)) (x6 : Bool) => if ↑x5 = x3 then (1 : ℕ) else (0 : ℕ)) (fun (x5 x6 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) (x7 x8 : ℕ) => x7 + x8) (fun (x5 x6 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)) (x7 x8 : ℕ) => Max.max x7 x8) x4; ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit), x4.size ≤ (27 : ℕ) → PEqualNP.TopForm.IsAO2 (14 : ℕ) x4 → (∀ x7 ∈ x4.gates, x7.inputs.Nodup) → (∀ (x8 : Fin (14 : ℕ) → Bool), x4.eval (List.ofFn x8) = Bool.true ↔ ∃ (x9 : Fin (7 : ℕ)) (x10 : Fin (7 : ℕ)), x9 ∈ PEqualNP.CircuitLowerBounds.fanoLines x10 ∧ x8 (Fin.castAdd (7 : ℕ) x9) = Bool.true ∧ x8 (Fin.natAdd (7 : ℕ) x10) = Bool.true) → (2 : ℕ) ≤ x4.lineDeg (14 : ℕ) {(0 : ℕ)} → (2 : ℕ) ≤ x4.lineDeg (14 : ℕ) {(7 : ℕ)} → ∃ (x11 : PEqualNP.MetaComplexity.DMFormula (14 : ℕ)), x2 x11 ∧ x11.leaves ≤ (28 : ℕ) ∧ (∀ (x12 : Fin (14 : ℕ) → Bool), x11.eval x12 = x4.eval (List.ofFn x12)) ∧ (2 : ℕ) ≤ x3 (0 : ℕ) x11 ∧ (2 : ℕ) ≤ x3 (7 : ℕ) x11) ↔ NoMarked := by
  constructor
  · intro statement C hs ao nd hc h0 h7
    obtain ⟨F,hf,n,ev,d0,d7⟩ := statement C hs ao nd hc h0 h7
    have mark0 : 2 ≤ fDeg 0 F := by rw [fDeg_eq_rec]; exact d0
    have mark7 : 2 ≤ fDeg 7 F := by rw [fDeg_eq_rec]; exact d7
    rcases fixedFormula C hc F hf n ev with h | h <;> omega
  · intro no vStep vForm vDegree C hs ao nd hc h0 h7
    exact (no C hs ao nd hc h0 h7).elim

end PEqualNP.Outside.L_meta_18808
