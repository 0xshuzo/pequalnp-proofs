import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31315

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 13], [0, 36], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [1, 2], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 27], [2, 28], [0, 29], [2, 30], [0, 31], [2, 32], [0, 33], [2, 34], [0, 35], [0, 2], [0, 37], [1, 38], [0, 39], [0, 1]]

def dom0 : List Nat := [1099511627764, 1099511619577, 1030792151034, 1099511627749, 1099511627723, 1099511627677, 1099511627579, 1099511627389, 1099511627003, 1099511626237, 1099511624699, 1099511621629, 1099511623673, 1099511603195, 1099511578622, 1099511529467, 1099511431166, 1099511234555, 1099510841342, 1099510054907, 1099508482046, 1099505336315, 1099499044862, 1099486461947, 1099461296126, 1099410964475, 1099310301182, 1099108974587, 1098706321406, 1097901015035, 1096290402302, 1093069176827, 1086626725886, 1073741823995, 1047972020222, 1065151889402, 893353197566, 687194767357, 274877906942, 549755813884]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 22 ∧ q 0 = 34 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 40, ∃ w < 40, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 40) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 40).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 22 && b.testBit 34 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 40) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 40 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 40 ∧ s.testBit y = true}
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
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 22 < 40) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 34 < 40) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4218883, 1099507408892, 0, 0), (0, 1030806831108, 68704796667, 0, 0), (0, 4218883, 549751595004, 0, 0), (0, 481051017220, 618460610555, 0, 0), (0, 4218883, 274873688060, 0, 0), (0, 206173110276, 893338517499, 0, 0), (0, 4218883, 137434734588, 0, 0), (0, 68734156804, 1030777470971, 0, 0), (0, 4218883, 68715257852, 0, 0), (0, 14680068, 1099496947707, 0, 0), (0, 4194311, 68711088128, 0, 0), (0, 4202489, 1099507425286, 0, 0), (0, 4218873, 1099507408902, 0, 0), (0, 4268025, 1099507359750, 0, 0), (0, 4464633, 1099507163142, 0, 0), (0, 5251065, 1099506376710, 0, 0), (0, 7348217, 1099504279558, 0, 0), (0, 20979705, 1099490648070, 0, 0), (0, 71311353, 1099440316422, 0, 0), (0, 272637945, 1099238989830, 0, 0), (0, 1077944313, 1098433683462, 0, 0), (0, 4299169785, 1095212457990, 0, 0), (0, 68723679225, 1030787948550, 0, 0), (0, 274882109433, 824629518342, 0, 0), (0, 549760016377, 549751611398, 0, 0), (0, 4227065, 1099507400710, 0, 0), (0, 4317177, 1099507310598, 0, 0), (0, 4661241, 1099506966534, 0, 0), (0, 6037497, 1099505590278, 0, 0), (0, 29368313, 1099482259462, 0, 0), (0, 893365837830, 206143692793, 0, 0), (0, 68734156806, 1030777470969, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 68734164998, 1030777462777, 0, 0), (0, 68734214150, 1030777413625, 0, 0), (0, 893365780486, 206143750137, 0, 0), (0, 343612121094, 755899506681, 0, 0), (0, 618487930884, 481021599737, 0, 0), (2, 36, 343612121094, 35, 36), (2, 37, 206143750137, 34, 37), (2, 36, 68734214150, 33, 38), (2, 36, 68734164998, 32, 39), (2, 36, 68734156806, 31, 40), (2, 37, 206143692793, 30, 41), (2, 12, 29368313, 29, 42), (2, 12, 6037497, 28, 43), (2, 12, 4661241, 27, 44), (2, 12, 4317177, 26, 45), (2, 12, 4227065, 25, 46), (2, 12, 549760016377, 24, 47), (2, 12, 274882109433, 23, 48), (2, 12, 68723679225, 22, 49), (2, 12, 4299169785, 21, 50), (2, 12, 1077944313, 20, 51), (2, 12, 272637945, 19, 52), (2, 12, 71311353, 18, 53), (2, 12, 20979705, 17, 54), (2, 12, 7348217, 16, 55), (2, 12, 5251065, 15, 56), (2, 12, 4464633, 14, 57), (2, 12, 4268025, 13, 58), (2, 12, 4218873, 12, 59), (2, 12, 4202489, 11, 60), (2, 35, 68711088128, 10, 61), (2, 2, 14680068, 9, 62)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 68715257852, 8, 63), (2, 36, 68734156804, 7, 64), (2, 36, 137434734588, 6, 65), (2, 37, 206173110276, 5, 66), (2, 37, 274873688060, 4, 67), (2, 38, 481051017220, 3, 68), (2, 38, 549751595004, 2, 69), (2, 39, 1030806831108, 1, 70), (2, 39, 1099507408892, 0, 71)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 40) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 40) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 40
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
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 40) (hI : Inv m d)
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
    (List.range 40).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 40).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 40).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 40) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 40, (∀ w ∈ m x, w < 40 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 38 72 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 40, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 38 72 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31315

theorem PEqualNP.Outside.L_lib_31315 : let N : List (List ℕ) := [[1, 3], [2, 13], [0, 36], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [1, 2], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 27], [2, 28], [0, 29], [2, 30], [0, 31], [2, 32], [0, 33], [2, 34], [0, 35], [0, 2], [0, 37], [1, 38], [0, 39], [0, 1]]
∀ M : List (List ℕ), M.length = 40 →
  (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 22 ∧ q 0 = 34 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31315.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
