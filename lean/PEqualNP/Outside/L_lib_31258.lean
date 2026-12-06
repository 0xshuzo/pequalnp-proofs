import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31258

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 13], [0, 18], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [1, 2], [2, 14], [0, 15], [2, 16], [0, 17], [0, 2], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [0, 1]]

def dom0 : List Nat := [17179869172, 17179860985, 17179607034, 17179869157, 17179869131, 17179869085, 17179868987, 17179868797, 17179868411, 17179867645, 17179866107, 17179863037, 17179865081, 17179844603, 17179820030, 17179770875, 17179672574, 17179738106, 17179082750, 17178296317, 17176723454, 17173577725, 17167286270, 17154703357, 17129537534, 17079205885, 16978542590, 16777215997, 16374562814, 15569256445, 13958643710, 10737418237, 4294967294, 8589934588]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 27 ∧ q 0 = 33 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 34, ∃ w < 34, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 34) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 34).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 27 && b.testBit 33 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 34, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 34) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 34 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 34 ∧ s.testBit y = true}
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
    (sub : ∀ x < 34, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 27 < 34) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 33 < 34) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 135004166, 17044865017, 0, 0), (0, 469770233, 16710098950, 0, 0), (0, 135004166, 17044860921, 0, 0), (0, 469766137, 16710103046, 0, 0), (0, 135004166, 17044858873, 0, 0), (0, 469764089, 16710105094, 0, 0), (0, 135004166, 17044857849, 0, 0), (0, 469763065, 16710106118, 0, 0), (0, 135004166, 17044857337, 0, 0), (0, 469762553, 16710106630, 0, 0), (0, 135004166, 17044857081, 0, 0), (0, 469762297, 16710106886, 0, 0), (0, 135004166, 17044856953, 0, 0), (0, 469762169, 16710107014, 0, 0), (0, 135004166, 17044856889, 0, 0), (0, 469762105, 16710107078, 0, 0), (0, 135004166, 17044856857, 0, 0), (0, 469762073, 16710107110, 0, 0), (0, 135004166, 17044856841, 0, 0), (0, 469762057, 16710107126, 0, 0), (0, 135004166, 17044856833, 0, 0), (0, 469762049, 16710107134, 0, 0), (0, 134471682, 17045397501, 0, 0), (0, 134471690, 17045397493, 0, 0), (0, 134471714, 17045397469, 0, 0), (0, 134471810, 17045397373, 0, 0), (0, 134472194, 17045396989, 0, 0), (0, 134473730, 17045395453, 0, 0), (0, 134475778, 17045393405, 0, 0), (0, 134995970, 17044873213, 0, 0), (0, 136568834, 17043300349, 0, 0), (0, 142860290, 17037008893, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 168026114, 17011843069, 0, 0), (0, 235134978, 16944734205, 0, 0), (0, 671342594, 16508526589, 0, 0), (0, 2281955330, 14897913853, 0, 0), (0, 134471906, 17045397277, 0, 0), (0, 134472578, 17045396605, 0, 0), (0, 135265794, 17044603389, 0, 0), (0, 138141698, 17041727485, 0, 0), (0, 149151746, 17030717437, 0, 0), (0, 193191938, 16986677245, 0, 0), (0, 939778050, 16240091133, 0, 0), (0, 3892568066, 13287301117, 0, 0), (0, 402653213, 16710107106, 0, 0), (0, 134471730, 17045397453, 0, 0), (0, 134471730, 17045397445, 0, 0), (0, 135266258, 17044602925, 0, 0), (0, 134471698, 17045397485, 0, 0), (0, 134471826, 17045397357, 0, 0), (0, 134472210, 17045396973, 0, 0), (0, 134473746, 17045395437, 0, 0), (0, 134475794, 17045393389, 0, 0), (0, 134995986, 17044873197, 0, 0), (0, 134472594, 17045396589, 0, 0), (0, 135265810, 17044603373, 0, 0), (0, 134471890, 17045397293, 0, 0), (0, 135266130, 17044603053, 0, 0), (0, 134471762, 17045397421, 0, 0), (0, 134472274, 17045396909, 0, 0), (0, 134473810, 17045395373, 0, 0), (0, 134475858, 17045393325, 0, 0), (0, 134996050, 17044873133, 0, 0), (0, 135265874, 17044603309, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 134472530, 17045396653, 0, 0), (0, 135265618, 17044603565, 0, 0), (0, 134472018, 17045397165, 0, 0), (0, 134474066, 17045395117, 0, 0), (0, 134476114, 17045393069, 0, 0), (0, 134996306, 17044872877, 0, 0), (0, 135258450, 17044610733, 0, 0), (0, 134475090, 17045394093, 0, 0), (0, 135263570, 17044605613, 0, 0), (0, 134473042, 17045396141, 0, 0), (0, 134477138, 17045392045, 0, 0), (0, 135259474, 17044609709, 0, 0), (2, 10, 134477138, 74, 75), (2, 10, 134473042, 73, 76), (2, 11, 17044605613, 72, 77), (2, 9, 17045394093, 71, 78), (2, 8, 135258450, 70, 79), (2, 8, 134996306, 69, 80), (2, 8, 134476114, 68, 81), (2, 8, 134474066, 67, 82), (2, 8, 134472018, 66, 83), (2, 9, 17044603565, 65, 84), (2, 7, 17045396653, 64, 85), (2, 6, 135265874, 63, 86), (2, 6, 134996050, 62, 87), (2, 6, 134475858, 61, 88), (2, 6, 134473810, 60, 89), (2, 6, 134472274, 59, 90), (2, 6, 134471762, 58, 91), (2, 7, 17044603053, 57, 92), (2, 5, 17045397293, 56, 93), (2, 4, 135265810, 55, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 134472594, 54, 95), (2, 4, 134995986, 53, 96), (2, 4, 134475794, 52, 97), (2, 4, 134473746, 51, 98), (2, 4, 134472210, 50, 99), (2, 4, 134471826, 49, 100), (2, 4, 134471698, 48, 101), (2, 5, 17044602925, 47, 102), (2, 0, 17045397445, 46, 103), (2, 3, 17045397453, 45, 104), (2, 17, 16710107106, 44, 105), (2, 17, 3892568066, 43, 106), (2, 17, 939778050, 42, 107), (2, 17, 193191938, 41, 108), (2, 17, 149151746, 40, 109), (2, 17, 138141698, 39, 110), (2, 17, 135265794, 38, 111), (2, 17, 134472578, 37, 112), (2, 17, 134471906, 36, 113), (2, 17, 2281955330, 35, 114), (2, 17, 671342594, 34, 115), (2, 17, 235134978, 33, 116), (2, 17, 168026114, 32, 117), (2, 17, 142860290, 31, 118), (2, 17, 136568834, 30, 119), (2, 17, 134995970, 29, 120), (2, 17, 134475778, 28, 121), (2, 17, 134473730, 27, 122), (2, 17, 134472194, 26, 123), (2, 17, 134471810, 25, 124), (2, 17, 134471714, 24, 125), (2, 17, 134471690, 23, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 134471682, 22, 127), (2, 0, 469762049, 21, 128), (2, 0, 17044856833, 20, 129), (2, 3, 469762057, 19, 130), (2, 3, 17044856841, 18, 131), (2, 4, 469762073, 17, 132), (2, 4, 17044856857, 16, 133), (2, 5, 469762105, 15, 134), (2, 5, 17044856889, 14, 135), (2, 6, 469762169, 13, 136), (2, 6, 17044856953, 12, 137), (2, 7, 469762297, 11, 138), (2, 7, 17044857081, 10, 139), (2, 8, 469762553, 9, 140), (2, 8, 17044857337, 8, 141), (2, 9, 469763065, 7, 142), (2, 9, 17044857849, 6, 143), (2, 10, 469764089, 5, 144), (2, 10, 17044858873, 4, 145), (2, 11, 469766137, 3, 146), (2, 11, 17044860921, 2, 147), (2, 12, 469770233, 1, 148), (2, 12, 17044865017, 0, 149)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 34) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 34) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 34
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
    (sub : ∀ x < 34, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 34) (hI : Inv m d)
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
    (List.range 34).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 34).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 34).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 34) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 34, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 34, (∀ w ∈ m x, w < 34 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 77 150 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 34, (∀ w ∈ m v, w < 34 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 34, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 77 150 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31258

theorem PEqualNP.Outside.L_lib_31258 : let N : List (List ℕ) := [[1, 3], [2, 13], [0, 18], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [1, 2], [2, 14], [0, 15], [2, 16], [0, 17], [0, 2], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [0, 1]]
∀ M : List (List ℕ), M.length = 34 →
  (∀ v : ℕ, v < 34 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 34 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 27 ∧ q 0 = 33 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31258.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
