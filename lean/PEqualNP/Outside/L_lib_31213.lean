import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31213

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 11], [0, 18], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [0, 2], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 1]]

def dom0 : List Nat := [536870900, 536868857, 536608762, 536870885, 536870859, 536870813, 536870715, 536870525, 536870139, 536869373, 536869881, 536864763, 536858622, 536846331, 536821758, 536772603, 536674302, 536739834, 536084478, 535298045, 533725182, 530579453, 524287998, 511705085, 486539262, 436207613, 335544318, 134217725, 268435452]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 29, ∃ w < 29, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 29) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 29).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 6 && b.testBit 10 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 29, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 29) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 29 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 29 ∧ s.testBit y = true}
  have step (y : V) : ∃ w : V, w.val ∈ m y.val := by
    have h := List.all_eq_true.mp hc y.val (List.mem_range.mpr y.property.1)
    simp only [y.property.2, Bool.not_true, Bool.false_or, gok, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨w, hw, hb, ht⟩ | hdom
    · exact ⟨⟨w, hb, ht⟩, sub _ y.property.1 _ hw⟩
    · obtain ⟨w, hb, hdw, hwm⟩ := hI y.val y.property.1
      have hbit : ((d.getD y.val 0) &&& s).testBit w = true := by rw [hdom]; exact hdw
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      exact ⟨⟨w, hb, hbit.2⟩, hwm⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ y => (step y).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

private theorem goodD_sound {m : Graph} {d : List Nat} {a b : Nat}
    (sub : ∀ x < 29, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 6 < 29) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 10 < 29) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 93, 536870818, 0, 0), (0, 260322, 536610589, 0, 0), (0, 93, 536739746, 0, 0), (0, 129250, 536741661, 0, 0), (0, 93, 536674210, 0, 0), (0, 63714, 536807197, 0, 0), (0, 93, 536641442, 0, 0), (0, 30946, 536839965, 0, 0), (0, 93, 536625058, 0, 0), (0, 14562, 536856349, 0, 0), (0, 93, 536616866, 0, 0), (0, 6370, 536864541, 0, 0), (0, 93, 536612770, 0, 0), (0, 2274, 536868637, 0, 0), (0, 93, 536610722, 0, 0), (0, 226, 536870685, 0, 0), (0, 536608836, 262075, 0, 0), (0, 536608852, 262059, 0, 0), (0, 536608884, 262027, 0, 0), (0, 536609092, 261819, 0, 0), (0, 536610884, 260027, 0, 0), (0, 536617028, 253883, 0, 0), (0, 536641604, 229307, 0, 0), (0, 536739908, 131003, 0, 0), (0, 536608860, 262051, 0, 0), (0, 536609220, 261691, 0, 0), (0, 536666180, 204731, 0, 0), (0, 536707164, 163747, 0, 0), (0, 6339, 536864540, 0, 0), (0, 536621124, 249787, 0, 0), (0, 536621124, 247739, 0, 0), (0, 536858716, 12195, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 536612932, 257979, 0, 0), (0, 536612948, 257963, 0, 0), (0, 536645700, 225211, 0, 0), (0, 536744004, 126907, 0, 0), (0, 536612956, 257955, 0, 0), (0, 536711260, 159651, 0, 0), (0, 536662084, 208827, 0, 0), (0, 536825948, 44963, 0, 0), (0, 536629316, 241595, 0, 0), (0, 536629332, 241579, 0, 0), (0, 536760388, 110523, 0, 0), (0, 536629340, 241571, 0, 0), (0, 536694876, 176035, 0, 0), (0, 536825924, 44987, 0, 0), (2, 15, 176035, 44, 45), (2, 14, 536629340, 43, 46), (2, 14, 536760388, 42, 47), (2, 14, 536629332, 41, 48), (2, 14, 536629316, 40, 49), (2, 15, 44963, 39, 50), (2, 13, 208827, 38, 51), (2, 12, 536711260, 37, 52), (2, 12, 536612956, 36, 53), (2, 12, 536744004, 35, 54), (2, 12, 536645700, 34, 55), (2, 12, 536612948, 33, 56), (2, 12, 536612932, 32, 57), (2, 13, 12195, 31, 58), (2, 1, 247739, 30, 59), (2, 11, 249787, 29, 60), (2, 28, 536864540, 28, 61), (2, 28, 536707164, 27, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 28, 536666180, 26, 63), (2, 28, 536609220, 25, 64), (2, 28, 536608860, 24, 65), (2, 28, 536739908, 23, 66), (2, 28, 536641604, 22, 67), (2, 28, 536617028, 21, 68), (2, 28, 536610884, 20, 69), (2, 28, 536609092, 19, 70), (2, 28, 536608884, 18, 71), (2, 28, 536608852, 17, 72), (2, 28, 536608836, 16, 73), (2, 1, 226, 15, 74), (2, 1, 536610722, 14, 75), (2, 11, 2274, 13, 76), (2, 11, 536612770, 12, 77), (2, 12, 6370, 11, 78), (2, 12, 536616866, 10, 79), (2, 13, 14562, 9, 80), (2, 13, 536625058, 8, 81), (2, 14, 30946, 7, 82), (2, 14, 536641442, 6, 83), (2, 15, 63714, 5, 84), (2, 15, 536674210, 4, 85), (2, 16, 129250, 3, 86), (2, 16, 536739746, 2, 87), (2, 17, 260322, 1, 88), (2, 17, 536870818, 0, 89)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 29) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 29) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 29
  · obtain ⟨w, hwn, hdw, hwm⟩ := hI x hx
    by_cases hmw : mask.testBit w = true
    · left
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
    · right
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_xor, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
  · left
    intro y hy
    have hyx : y ≠ x := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
    exact hI y hy

private theorem soundD {m : Graph}
    (sub : ∀ x < 29, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 29) (hI : Inv m d)
    (hc : checkD f idx d = true) : Apart m := by
  induction f generalizing idx d with
  | zero => contradiction
  | succ f ih =>
    unfold checkD at hc
    generalize (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0) = entry at hc
    obtain ⟨tag, a, b, c, e⟩ := entry
    by_cases h0 : (tag == 0) = true
    · simp only [h0, ↓reduceIte] at hc
      exact goodD_sound sub hI hc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases h1 : (tag == 1) = true
      · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨w, _, hdw, _⟩ := hI a hc.1
        rw [hc.2] at hdw
        simp at hdw
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
        rcases inv_split hI hlen a b with hL | hR
        · exact ih c _ (by simp [hlen]) hL hc.1
        · exact ih e _ (by simp [hlen]) hR hc.2

private theorem dom0_extra_ok :
    (List.range 29).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 29).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 29).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 29) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 29, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 29, (∀ w ∈ m x, w < 29 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
  intro x hx
  by_cases hlt : (base.getD x []).dedup.length < 3
  · have ex : ∃ w ∈ m x, w ∉ base.getD x [] := by
      by_contra! h
      have hs : (m x).toFinset ⊆ (base.getD x []).toFinset := fun z hz =>
        List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
      have h1 := Finset.card_le_card hs
      have h2 : (base.getD x []).toFinset.card ≤ (base.getD x []).dedup.length := by
        rw [← List.toFinset_dedup]
        exact List.toFinset_card_le (l := (base.getD x []).dedup)
      have h3 := (deg x hx).2
      omega
    obtain ⟨w, hwm, hwn⟩ := ex
    obtain ⟨hwb, hwne⟩ := (deg x hx).1 w hwm
    have h1 := List.all_eq_true.mp dom0_extra_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 w (List.mem_range.mpr hwb)
    simp only [hwne, hwn, or_self, decide_false, Bool.false_or] at h2
    exact ⟨w, hwb, h2, hwm⟩
  · have h1 := List.all_eq_true.mp dom0_base_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    obtain ⟨w, hw, hwb, hdw⟩ := h1
    exact ⟨w, hwb, hdw, sub x hx w hw⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_dom : checkD 47 90 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 29, (∀ w ∈ m v, w < 29 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 29, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 47 90 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31213

theorem PEqualNP.Outside.L_lib_31213 : let N : List (List ℕ) := [[1, 3], [2, 11], [0, 18], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [0, 2], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 1]]
∀ M : List (List ℕ), M.length = 29 →
  (∀ v : ℕ, v < 29 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 29 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31213.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
