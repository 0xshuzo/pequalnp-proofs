import PEqualNP.Defs

namespace Fano18127.RawOr

open PEqualNP.MetaComplexity

def leafLabel {n : ℕ} : (F : DMFormula n) → Fin F.leaves → Fin n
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

private noncomputable def degree {n : ℕ} (i : Fin n) (F : DMFormula n) : ℕ :=
  DMFormula.rec (motive := fun _ => ℕ) (fun j _ => if j = i then 1 else 0)
    (fun _ _ a b => a + b) (fun _ _ a b => max a b) F

noncomputable def posFormula {n : ℕ} (F : DMFormula n) : Bool :=
  DMFormula.rec (motive := fun _ => Bool) (fun _ b => b)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b) F

private theorem mono_of_positive {n : ℕ} (F : DMFormula n) (hp : posFormula F = true) :
    DMFormula.rec (motive := fun _ : DMFormula n => Prop)
      (fun (_ : Fin n) (c : Bool) => c = true) (fun _ _ p q => p ∧ q) (fun _ _ p q => p ∧ q) F := by
  induction F with
  | lit _ _ => exact hp
  | and _ _ ihA ihB =>
    exact ⟨ihA (Bool.and_eq_true_iff.mp hp).1, ihB (Bool.and_eq_true_iff.mp hp).2⟩
  | or _ _ ihA ihB =>
    exact ⟨ihA (Bool.and_eq_true_iff.mp hp).1, ihB (Bool.and_eq_true_iff.mp hp).2⟩


def flagMask : Array Nat := #[129,2049,8193,130,258,4098,260,516,8196,136,520,1032,272,1040,2064,544,2080,4128,1088,4160,8256]
def indepMask : Array Nat := #[127,244,361,480,595,720,833,1063,1188,1313,1539,2126,2244,2376,2626,3008,3078,4125,4244,4361,4625,5125,5889,6156,7300,8250,8368,8488,8722,9250,9632,10250,11778,12312,12944,14600,16256]
def other : Array Nat := #[1,7,8]
def positions : Array Nat := #[0,1,2,0,1,2,3,4,5,3,4,5,6,7,8,6,7,8,9,10,11,9,10,11,12,13,14,12,13,14,15,16,17,15,16,17,18,19,20,18,19,20,0,3,9,0,3,9,4,6,12,4,6,12,7,10,15,7,10,15,11,13,18,11,13,18,1,14,16,1,14,16,5,17,19,5,17,19,2,8,20,2,8,20,0,1,2,3,4,5,0,1,2,0,1,2,3,4,5,3,4,5,6,7,8,6,7,8,9,10,11,9,10,11,12,13,14,12,13,14,15,16,17,15,16,17,18,19,20,18,19,20,0,3,9,0,3,9,4,6,12,4,6,12,7,10,15,7,10,15,11,13,18,11,13,18,1,14,16,1,14,16,5,17,19,5,17,19,2,8,20,2,8,20,0,1,2,3,9,0,0,1,2,0,1,2,3,4,5,3,4,5,6,7,8,6,7,8,9,10,11,9,10,11,12,13,14,12,13,14,15,16,17,15,16,17,18,19,20,18,19,20,0,3,9,0,3,9,4,6,12,4,6,12,7,10,15,7,10,15,11,13,18,11,13,18,1,14,16,1,14,16,5,17,19,5,17,19,2,8,20,2,8,20,0,1,2,4,6,12]
def coeffs : Array Int := #[0,0,0,0,0,0,0,0,0,0,10,-6,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,3,0,4,0,2,0,0,2,0,0,0,12,0,0,0,0,6,1,0,3,0,0,3,0,0,-6,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,6,-6,0,0,0,0,-6,0,0,0,0,6,0,0,0,6,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,2,0,4,-8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,4,0,6,0,0,5,0,14,0,0,0,0,0,0,0,-7,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,7,0,-3,0,0,0,0,-4,0,2,0,0,0,0,-6,0,0,0,0,6,-4,0,15,0,0,0,1,2,0,0,6,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,-6,0,6,5,0,0,0,0,0,6,0,0,0,7,0,0,0,1,0,0,5,0,0,0,0,0,2,0,-4,0,-2,4,0,0,0,0,0,6,0,6,2,6,0,0,0,6,0,0,0,0,4,0,0,0,0,0,0,0,-6,0,0,0,0,-2,0,4,0,2,-4,0,0,0,0,0,0,0,-6,0,0,0,0,6,0,-6,0,0,6,0,0,0,0,6,0,0,0,6,0,0,0,0,2,0,4,0,2,4,0,0,2,0,0,0,3,0,0,8,0,-10,6,0,0,0,4,-4,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,2,1,2,0,0,0,0,0,0,3,0,-2,-8,0,8,0,0,0,0,4,0,4,0,0,0,0,0,0,0,6,0,0,0,0,0,0,2,0,1,8,0,0,-2,1,0,0,-3,0,2,8,0,2,3,0,0,0,-4,4,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,-1,5,0,0,0,5,0,6,0,0,-5,0,0,0,0,0,0,0,2,0,7,0,0,0,0,3,0,-5,0,0,0,0,0,3,0,-3,0,5,5,0,0,2,-1,0,0,3,0,7,0,0,0,-3,0,0,0,-2,0,6,0,0,0,0,3,0,2,0,0,0,0,0,3,0,3,0,7,-5,0,0,0,-4,0,2,0,0,-2,0,0,0,3,0,0,0,2,0,1,0,0,0,0,-3,0,5,6,3,0,0,0,-3,0,3,0,6,5,0,0,0,0,0,4,0,0,2,8,0,0,0,-6,0,6,2,0,-4,0,0,0,0,0,0,0,6,0,0,0,0,2,0,0,0,6,-4,0,-3,0,4,0,-2,0,0,2,0,0,0,0,6,0,6,2,0,-1,0,-3,0,0,0,0,0,6,3,0,0,0,3,0,0,0,-6,4,0,0,0,4,0,-2,0,0,0,0,6,0,0,0,0,-6,-2,0,5,0,3,0,0,0,0,0,6,0,0,0,0,2,0,0,0,6,4,0,0,2,1,0,0,3,0,0,0,0,6,3,3,0,0,6,0,-6,0,0,0,6,0,0,0,0,0,0,0,0,2,0,4,0,-6,0,0,0,0,4,0,2,0,0,0,0,0,0,0,0,0,6,6,0,6,0,0,0,6,0,0,0,-6,0,0,0,0,-2,0,-4,0,6,0,0,0,0,0,0,0,0,6,0,0,0,-6,6,0,6,0,0,0,0,0,0,0,-6,0,0,0,6,0,0,0,0,2,0,4,0,6,0,0,-24,0,0,12,0,2,0,16,0,0,8,0,6,0,0,6,0,8,0,8,8,0,0,0,0,0,18,0,0,0,4,0,0,0,0,0,-24,0,0,9,0,13,-2,0,5,0,8,0,0,0,0,0,6,0,0,0,0,0,0,13,0,18,0,-24,0,0,0,-4,0,0,0,0,0,24,0,0,0,-12,2,0,20,8,0,0,0,0,-6,0,0,-6,0,0,0,0,2,16,0,0,-18,0,24,0,0,0,0,0,0,0,0,0,24,24,2,0,12,0,0,0,16,6,0,8,0,0,0,0,6,0,-8,18,-24,-8,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,18,0,0,0,0,0,0,0,7,0,0,0,6,8,-2,-18,24,0,0,0,0,-4,0,0,0,11,11,0,0,11,0,0,0,0,0,0,0,-18,0,0,0,8,-6,0,0,6,0,0,12,-6,0,10,18,8,8,0,0,0,4,4,0,0,12,0,0,0,6,0,0,0,0,0,2,11,0,0,0,22,0,0,0,0,7,0,0,0,0,8,2,18,0,0,0,0,0,11,0,0,0,-11,0,15,0,-11,-15,0,0,0,0,14,-11,0,2,0,22,0,2,0,0,1,0,0,0,0,0,0,0,0,2,0,0,16,15,-4,0,0,11,0,-15,0,11,-3,0,0,0,0,0,0,0,-2,0,-22,8,0,0,0,0,6,0,0,0,0,0,0,0,-2,12,0,0,22,4,0,0,0,0,15,0,11,18,0,0,0,24,14,0,2,0,4,0,-16,2,0,-16,0,0,0,0,12,0,8,0,16,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,-14,11,-2,12,4,0,0,-2,0,16,1,0,0,0,12,0,0,0,0,4,0,0,16,-14,4,0,0,0,0,0,0,0,3,0,13,0,0,0,6,0,-12,-4,0,16,2,0,16,10,0,0,0,-12,0,0,0,0,-4,0,0,0,14,4,0,0,0,0,0,0,0,16,0,12,0,0,2,15,0,0,0,0,0,0,8,0,-7,0,0,0,4,-8,2,18,0,0,0,0,0,-7,0,0,0,11,-11,9,0,0,15,0,12,0,0,0,-6,0,12,4,0,5,0,8,0,-10,0,0,0,-4,8,0,12,0,4,0,0,0,7,0,0,0,0,11,9,0,0,16,0,-12,0,0,0,-9,0,13,6,0,-5,0,-8,0,17,0,0,0,4,8,5,0,0,0,0,0,0,7,0,24,0,0,0,-9,0,0,0,0,12,0,0,14,11,2,13,4,0,0,2,0,0,-1,0,0,12,0,0,0,0,0,0,0,13,-16,-1,4,0,0,0,0,15,0,6,0,0,-13,0,0,0,9,0,-13,-4,0,0,0,8,0,7,0,6,12,0,0,-5,0,0,0,0,-13,16,1,0,18,0,0,0,13,0,6,0,0,0,0,0,0,0,18,0,0,0,8,6,0,0,-6,0,-6,-12,0,0,5,0,0,0,0,13,16,1,4,0,0,0,0,12,0,-6,0,0,13,0,0,0,6,0,12,4,0,16,0,0,0,10,0,0,0,16,0,0,-12,0,0,16,0,0,4,-4,0,0,0,0,12,0,0,-16,0,0,0,0,0,0,18,0,0,0,-8,0,0,0,6,0,6,12,6,0,0,12,0,0,16,0,0,4,-4,0,0,-12,0,-12,0,0,16,0,0,0,0,0,0,12,2,0,22,-8,0,0,0,0,6,0,0,6,0,0,0,0,0,-16,0,0,-4,8,0,0,12,0,12,0,0,16,0,0,0,0,0,2,2,0,0,0,0,0,0,5,0,1,0,0,4,-1,0,0,3,0,0,2,0,0,0,1,-2,0,0,4,0,-1,0,0,-4,0,0,-1,2,-2,0,0,0,0,0,3,0,0,0,2,0,4,0,0,0,0,5,0,2,0,1,0,-2,0,0,0,-4,0,0,0,0,4,0,0,-1,2,0,0,0,3,0,0,0,0,0,-1,-2,0,-4,-1,0,0,0,0,5,2,0,-1,0,1,2,0,0,4,0,1,0,0,4,0,1,3,-2,5,0,0,0,0,0,0,5,0,0,0,0,0,1,0,0,-3,0,0,-2,0,1,0,1,0,0,0,0,0,2,0,0,0,1,0,-2,2,5,4,0,0,4,0,0,2,0,0,0,0,0,1,-4,0,3,0,-2,2,0,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,-5,0,0,0,3,0,0,0,3,0,0,3,0,0,4,0,3,0,2,2,0,1,0,0,0,0,0,0,0,3,0,0,0,0,0,1,2,0,-4,0,3,4,0,0,0,0,0,0,0,0,1,4,0,0,-2,2,2,0,0,-1,-1,5,-1,0,0,0,0,0,0,0,0,0,0,0,0,4,0,3,3,0,0,0,3,0,0,0,0,0,0,0,0,2,3,2,0,3,-1,0,-5,1,0,0,0,0,0,0,0,0,1,1,-2,0,0,0,-3,0,0,0,0,0,1,0,0,0,1,0,0,0,0,5,-2,0,2,2,1,5,1,0,0,0,0,0,0,0,1,0,3,2,0,0,0,0,0,3,0,-5,0,0,0,0,3,0,0,0,3,0,0,0,0,3,0,0,2,0,0,0,0,-1,0,0,4,0,0,0,0,0,0,0,0,-3,-3,0,5,3,0,0,0,3,0,0,0,0,3,0,0,0,-3,1,0,5,0,0,0,0,1,0,0,3,0,0,-3,0,0,0,0,0,3,0,0,5,1,0,5,0,-3,0,0,0,0,-3,0,0,0,3,0,0,0,0,0,0,0,1,3,0,3,0,0,1,2,0,4,0,0,-4,0,3,-2,0,-1,5,0,0,-2,4,0,0,2,0,2,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,3,0,0,0,0,0,4,0,3,2,-1,0,-5,0,0,0,0,0,0,3,0,2,0,0,0,0,0,0,0,0,0,1,6,0,0,0,1,1,-2,0,0,0,0,0,0,-3,0,1,1,5,0,0,2,0,0,0,5,0,-2,0,0,0,2,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,0,3,3,3,0,0,-3,0,0,3,0,0,0,0,0,5,-3,0,0,0,1,0,5,0,0,0,0,0,0,1,-3,0,0,0,2,2,0,0,0,0,0,3,0,6,0,0,3,0,0,0,0,0,-5,0,0,0,0,0,0,0,0,0,4,0,0,0,-1,3,0,0,1,0,5,0,0,-3,3,0,0,0,-3,0,0,-3,0,0,0,0,0,5,3,0,0,0,0,0,3,0,0,0,0,0,0,1,3,0,0,3,0,0,0,0,0,3,0,0,0,1,0,5,0,3,0,0,0,0,0,5,0,0,1,0,0,0,0,0,0,0,3,-6,0,-3,0,0,1,0,5,0,0,3,-3,0,0,0,3,0,0,0,0,0,0,0,0,0,5,0,0,1,0,0,-3,0,0,0,0,-3,3,0,3,0,0,1,2,0,0,0,3,0,0,0,0,0,0,2,0,4,0,0,0,0,0,-5,0,0,-1,0,0,3,0,0,0,0,3,3,0,3,0]
def caps : Array Int := #[18,48,12]
def bonuses : Array Int := #[18,47,9]
def totals : Array Int := #[468,1320,322]
def floors : Array Nat := #[28,30,29]

def positiveRow (t : Fin 3) (x : Nat) (j : Fin 15) : Bool :=
  if j.val=14 then x.testBit 0 || x.testBit (other[t.val]?.getD 0) else x.testBit j.val
def positive (t : Fin 3) (r : Fin 21) := positiveRow t (flagMask[r.val]?.getD 0)
def negative (t : Fin 3) (c : Fin 37) := positiveRow t (indepMask[c.val]?.getD 0)
def rowAt (t : Fin 3) (v : Fin 15) (i : Fin 6) : Fin 21 :=
  Fin.ofNat 21 (positions[(t.val*15+v.val)*6+i.val]?.getD 0)
def weight (t : Fin 3) (r : Fin 21) (c : Fin 37) : Int :=
  coeffs[(t.val*21+r.val)*37+c.val]?.getD 0
def cap (t : Fin 3) := caps[t.val]?.getD 0
def bonus (t : Fin 3) := bonuses[t.val]?.getD 0
def sumW (t : Fin 3) := totals[t.val]?.getD 0
def floorN (t : Fin 3) := floors[t.val]?.getD 0
def maskRows (t : Fin 3) (v : Fin 15) (M : Finset (Fin 6)) := M.image (rowAt t v)
def mass (t : Fin 3) (v : Fin 15) (M : Finset (Fin 6)) (c : Fin 37) : Int :=
  ∑ r ∈ maskRows t v M, weight t r c
def Bound (t : Fin 3) (v : Fin 15) (M : Finset (Fin 6)) : Prop :=
  (∑ c : Fin 37, if negative t c v = false then max 0 (mass t v M c) else 0) ≤
     cap t - (if v=14 then bonus t else 0)
instance (t v M) : Decidable (Bound t v M) := by unfold Bound; infer_instance
theorem stars_exact (t : Fin 3) : ∀ v r, positive t r v = true ↔ ∃ a : Fin 6, rowAt t v a = r := by
  fin_cases t <;> decide +kernel
theorem total_weight (t : Fin 3) : (∑ r : Fin 21, ∑ c : Fin 37, weight t r c) = sumW t := by
  fin_cases t <;> decide +kernel
theorem slackData (t : Fin 3) : 0 ≤ cap t ∧ 0 ≤ bonus t ∧
    ((floorN t : Int) - 1)*cap t < sumW t + 2*bonus t := by
  fin_cases t <;> decide +kernel

theorem weighted (t : Fin 3) (H : ∀ v M, Bound t v M) (k : ℕ)
    (A B : Fin k → (Fin 15 → Bool) → Prop) (tag : Fin k → Fin 15)
    (supportA : ∀ i x, A i x → x (tag i) = true)
    (supportB : ∀ i y, B i y → y (tag i) = false)
    (covers : ∀ r c, ∃! i, A i (positive t r) ∧ B i (negative t c))
    (a b : Fin k) (ab : a ≠ b) (aa : tag a=14) (bb : tag b=14) : floorN t ≤ k := by
  classical
  let M (i : Fin k) : Finset (Fin 6) := Finset.univ.filter (fun a => A i (positive t (rowAt t (tag i) a)))
  let rows (i : Fin k) : Finset (Fin 21) := Finset.univ.filter (fun r => A i (positive t r))
  have rows_eq (i : Fin k) : rows i = maskRows t (tag i) (M i) := by
    ext r
    simp only [rows, M, maskRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hr
      obtain ⟨a, ha⟩ := (stars_exact t (tag i) r).mp (supportA i (positive t r) hr)
      exact ⟨a, ha.symm ▸ hr, ha⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha
  let actual (i : Fin k) (c : Fin 67) : ℤ :=
    if B i (negative t c) then mass t (tag i) (M i) c else 0
  let allowance (i : Fin k) (c : Fin 67) : ℤ :=
    if negative t c (tag i) = false then max 0 (mass t (tag i) (M i) c) else 0
  let total (i : Fin k) : ℤ := ∑ c : Fin 67, actual i c
  have pointwise (i : Fin k) (c : Fin 67) : actual i c ≤ allowance i c := by
    by_cases hb : B i (negative t c)
    · simp only [actual, allowance, hb, supportB i _ hb, ite_true]
      exact le_max_right _ _
    · unfold actual allowance
      rw [ite_eq_right hb]
      split <;> simp
  have each (i : Fin k) : total i ≤ cap t - (if tag i=14 then bonus t else 0) :=
    (Finset.sum_le_sum fun c _ => pointwise i c).trans (H (tag i) (M i))
  have expand (i : Fin k) (c : Fin 67) :
      actual i c = ∑ r : Fin 21, if A i (positive t r) ∧ B i (negative t c) then weight t r c else 0 := by
    by_cases hb : B i (negative t c)
    · simp only [actual, hb, ite_true, and_true]
      change (∑ r ∈ maskRows t (tag i) (M i), weight t r c) = _
      rw [← rows_eq]
      change (∑ r ∈ Finset.univ.filter (fun r => A i (positive t r)), weight t r c) = _
      rw [Finset.sum_filter]
    · simp [actual, hb]
  have one (r : Fin 21) (c : Fin 67) :
      (∑ i : Fin k, if A i (positive t r) ∧ B i (negative t c) then weight t r c else 0) = weight t r c := by
    obtain ⟨i, hi, unique⟩ := covers r c
    rw [Finset.sum_eq_single i]
    · exact ite_eq_left hi
    · intro j _ neq
      exact ite_eq_right (fun hj => neq (unique j hj))
    · simp
  have total_eq : (∑ i : Fin k, total i) = sumW t := by
    calc
      (∑ i : Fin k, total i) =
          ∑ i : Fin k, ∑ c : Fin 67, ∑ r : Fin 21,
            if A i (positive t r) ∧ B i (negative t c) then weight t r c else 0 := by
        simp only [total, expand]
      _ = ∑ c : Fin 67, ∑ r : Fin 21, ∑ i : Fin k,
            if A i (positive t r) ∧ B i (negative t c) then weight t r c else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_comm]
      _ = sumW t := by
        simp only [one]
        rw [Finset.sum_comm]
        exact total_weight t
  let debt (i : Fin k) := cap t - total i
  have debt_nonneg (i : Fin k) : 0 ≤ debt i := by
    have e:=each i
    have := (slackData t).2.1
    by_cases hi : tag i=14 <;> simp [hi] at e <;> dsimp [debt] <;> omega
  have da : bonus t ≤ debt a := by
    have e:=each a
    simp only [aa,if_true] at e
    dsimp [debt]; omega
  have db : bonus t ≤ debt b := by
    have e:=each b
    simp only [bb,if_true] at e
    dsimp [debt]; omega
  have pair := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({a,b} : Finset (Fin k)) ⊆ Finset.univ from Finset.subset_univ _)
    (fun i _ _ => debt_nonneg i)
  simp [ab] at pair
  have eq : (∑ i : Fin k, debt i) = (k:Int)*cap t-sumW t := by
    simp [debt,Finset.sum_sub_distrib,total_eq]
  rw [eq] at pair
  by_contra! h
  have klt : (k:Int) ≤ (floorN t : Int)-1 := by omega
  have mul := mul_le_mul_of_nonneg_right klt (slackData t).1
  have := (slackData t).2.2
  omega

theorem formula_bound (t : Fin 3) (H : ∀ v M, Bound t v M)
    (F : DMFormula 15) (pos : posFormula F=true)
    (on : ∀ r, F.eval (positive t r)=true)
    (off : ∀ c, F.eval (negative t c)=false)
    (a b : Fin F.leaves) (ab : a ≠ b) (aa : leafLabel F a=14) (bb : leafLabel F b=14) :
    floorN t ≤ F.leaves := by
  obtain ⟨A,B,tag,partition,sA,sB,rfl⟩ := partition_formulaRectanglesStrong F (mono_of_positive F pos)
  exact weighted t H _ A B _ (fun i x hx => (sA i x hx).2) (fun i y hy => (sB i y hy).2)
    (fun r c => partition _ _ (on r) (off c)) a b ab aa bb

end Fano18127.RawOr
