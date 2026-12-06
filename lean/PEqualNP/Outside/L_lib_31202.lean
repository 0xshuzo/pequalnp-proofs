import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31202

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 11], [0, 18], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [0, 2], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 24 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 29).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 29) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 29, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 29) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 29 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 29 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 10 && b.testBit 24 && closed g a && closed g b &&
    (List.range 29).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 29, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 29) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 24 < 29) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [0, 9, 0, 1, 2, 10, 11, 12, 13, 14, 9, 9, 9, 9, 9, 9, 9, 0, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]), (0, [0, 0, 26, 0, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 47, 47, 47, 47]), (3, [48, 0, 49, 0, 0, 3, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 48, 48, 48, 48, 48]), (4, [68, 69, 0, 68, 0, 0, 4, 70, 71, 72, 69, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 68, 68, 68, 68, 68]), (5, [86, 0, 87, 86, 86, 0, 0, 5, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 86, 86, 86, 86, 86]), (6, [104, 105, 0, 104, 104, 104, 0, 0, 6, 106, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 104, 104, 104, 104, 104]), (7, [120, 0, 121, 120, 120, 120, 120, 0, 0, 7, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 120, 120, 120, 120, 120]), (8, [136, 137, 0, 136, 136, 136, 136, 136, 0, 0, 8, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 136, 136, 136, 136, 136]), (9, [151, 0, 152, 151, 151, 151, 151, 151, 151, 0, 0, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 151, 151, 151, 151, 151])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(261122, 536609277), (261154, 536608797), (261314, 536608797), (261250, 536608893), (261890, 536608893), (261634, 536609277), (1047554, 520094205), (785410, 520356349), (3406850, 520356349), (2358274, 521929213), (12844034, 521929213), (8649730, 528220669), (1053, 520353794), (33815554, 33292797), (201587714, 33292797), (134478850, 133956093), (268696578, 133956093), (261130, 536608773), (261130, 536609269), (261130, 536609253), (261130, 536609221), (261130, 536609157), (261130, 536609029), (1541, 520354042), (1029, 520354810), (787462, 520353793), (787462, 520351745), (787462, 520347649), (787462, 520339457), (787462, 520323073), (787462, 520290305), (787462, 520224769)]
private def lf_1 : List (Nat × Nat) := [(261130, 536608769), (261130, 536346625), (787462, 535822337), (787462, 534773761), (787462, 532676609), (787462, 528482305), (787462, 520093697), (787462, 520093705), (261170, 536608781), (261170, 536609229), (261170, 536609165), (261170, 536609037), (1549, 520354034), (1037, 520354802), (787462, 520353801), (787462, 520351753), (787462, 520347657), (787462, 520339465), (787462, 520323081), (787462, 520290313), (787462, 520224777), (261170, 536608777), (261170, 536346633), (787462, 535822345), (787462, 534773769), (787462, 532676617), (787462, 528482313), (787462, 520093721), (261138, 536609261), (261266, 536608877), (261906, 536608877), (261650, 536609261)]
private def lf_2 : List (Nat × Nat) := [(787462, 520353817), (787462, 520351769), (787462, 520347673), (787462, 520339481), (787462, 520323097), (787462, 520290329), (787462, 520224793), (1047570, 520094189), (785426, 520356333), (787462, 535822361), (787462, 534773785), (787462, 532676633), (787462, 528482329), (787462, 520093753), (261330, 536608813), (261330, 536609069), (1581, 520354002), (1069, 520354770), (787462, 520353849), (787462, 520351801), (787462, 520347705), (787462, 520339513), (787462, 520323129), (787462, 520290361), (787462, 520224825), (261330, 536608809), (261330, 536346665), (787462, 535822393), (787462, 534773817), (787462, 532676665), (787462, 528482361), (787462, 520093817)]
private def lf_3 : List (Nat × Nat) := [(261202, 536609197), (261714, 536609197), (787462, 520353913), (787462, 520351865), (787462, 520347769), (787462, 520339577), (787462, 520323193), (787462, 520290425), (787462, 520224889), (1047634, 520094125), (785490, 520356269), (787462, 535822457), (787462, 534773881), (787462, 532676729), (787462, 528482425), (787462, 520093945), (261970, 536608941), (1197, 520354642), (787462, 520354041), (787462, 520351993), (787462, 520347897), (787462, 520339705), (787462, 520323321), (787462, 520290553), (787462, 520225017), (261970, 536608937), (261970, 536346793), (787462, 535822585), (787462, 534774009), (787462, 532676857), (787462, 528482553), (787462, 520094201)]
private def lf_4 : List (Nat × Nat) := [(1709, 520354130), (787462, 520354297), (787462, 520352249), (787462, 520348153), (787462, 520339961), (787462, 520323577), (787462, 520290809), (787462, 520225273), (1709, 536869202), (1709, 536607058), (787462, 535822841), (787462, 534774265), (787462, 532677113), (787462, 528482809), (787462, 520094713), (261458, 536609453), (787462, 520354809), (787462, 520352761), (787462, 520348665), (787462, 520340473), (787462, 520324089), (787462, 520291321), (787462, 520225785), (261458, 536609449), (261458, 536347305), (787462, 535823353), (787462, 534774777), (787462, 532677625), (787462, 528483321)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (29, [])
      decide (v < 29 ∧ (g v).length < 3) && (List.range 29).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 29, (∀ w ∈ m v, w < 29 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 29) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 29, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 29, w ≠ v → w ∉ g v →
      (∀ u < 29, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 29, (∀ w ∈ m v, w < 29 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 29, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (29, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 17 3) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 17 4

private def g_s2 : Graph := extend g_s1 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 4 (extend g_s2 4 6) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 29, (∀ w ∈ m v, w < 29 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 29, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 787462) (b := 520093721) sub' (by decide)
  · exact good_sound (a := 261138) (b := 536609261) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 787462) (b := 520093721) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 4 _ sub' cert_1
  · exact good_sound (a := 261266) (b := 536608877) sub' (by decide)
  · exact good_sound (a := 261906) (b := 536608877) sub' (by decide)
  · exact good_sound (a := 261650) (b := 536609261) sub' (by decide)
  · exact good_sound (a := 261138) (b := 536609261) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520353817) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520351769) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520347673) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520339481) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520323097) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520290329) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520224793) sub' (by decide)
  · exact good_sound (a := 1047570) (b := 520094189) sub' (by decide)
  · exact good_sound (a := 785426) (b := 520356333) sub' (by decide)
  · exact good_sound (a := 787462) (b := 535822361) sub' (by decide)
  · exact good_sound (a := 787462) (b := 534773785) sub' (by decide)
  · exact good_sound (a := 787462) (b := 532676633) sub' (by decide)
  · exact good_sound (a := 787462) (b := 528482329) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520093721) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520093721) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520093721) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520093721) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520093721) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 29, (∀ w ∈ m v, w < 29 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 29, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 787462) (b := 520093705) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 261170) (b := 536608781) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 261170) (b := 536609229) sub' (by decide)
  · exact good_sound (a := 261170) (b := 536609165) sub' (by decide)
  · exact good_sound (a := 261170) (b := 536609037) sub' (by decide)
  · exact good_sound (a := 1549) (b := 520354034) sub' (by decide)
  · exact good_sound (a := 1037) (b := 520354802) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520353801) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520351753) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520347657) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520339465) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520323081) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520290313) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520224777) sub' (by decide)
  · exact good_sound (a := 261170) (b := 536608777) sub' (by decide)
  · exact good_sound (a := 261170) (b := 536346633) sub' (by decide)
  · exact good_sound (a := 787462) (b := 535822345) sub' (by decide)
  · exact good_sound (a := 787462) (b := 534773769) sub' (by decide)
  · exact good_sound (a := 787462) (b := 532676617) sub' (by decide)
  · exact good_sound (a := 787462) (b := 528482313) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520093705) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520093705) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520093705) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520093705) sub' (by decide)
  · exact good_sound (a := 787462) (b := 520093705) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 29, (∀ w ∈ m v, w < 29 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 29, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 261122) (b := 536609277) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 1 _ sub' cert_0
  · exact node_1 deg sub'
  · exact good_sound (a := 261154) (b := 536608797) sub' (by decide)
  · exact good_sound (a := 261314) (b := 536608797) sub' (by decide)
  · exact good_sound (a := 261250) (b := 536608893) sub' (by decide)
  · exact good_sound (a := 261890) (b := 536608893) sub' (by decide)
  · exact good_sound (a := 261634) (b := 536609277) sub' (by decide)
  · exact good_sound (a := 261122) (b := 536609277) sub' (by decide)
  · exact good_sound (a := 261122) (b := 536609277) sub' (by decide)
  · exact good_sound (a := 261122) (b := 536609277) sub' (by decide)
  · exact good_sound (a := 261122) (b := 536609277) sub' (by decide)
  · exact good_sound (a := 261122) (b := 536609277) sub' (by decide)
  · exact good_sound (a := 261122) (b := 536609277) sub' (by decide)
  · exact good_sound (a := 261122) (b := 536609277) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1047554) (b := 520094205) sub' (by decide)
  · exact good_sound (a := 785410) (b := 520356349) sub' (by decide)
  · exact good_sound (a := 3406850) (b := 520356349) sub' (by decide)
  · exact good_sound (a := 2358274) (b := 521929213) sub' (by decide)
  · exact good_sound (a := 12844034) (b := 521929213) sub' (by decide)
  · exact good_sound (a := 8649730) (b := 528220669) sub' (by decide)
  · exact good_sound (a := 1053) (b := 520353794) sub' (by decide)
  · exact good_sound (a := 33815554) (b := 33292797) sub' (by decide)
  · exact good_sound (a := 201587714) (b := 33292797) sub' (by decide)
  · exact good_sound (a := 134478850) (b := 133956093) sub' (by decide)
  · exact good_sound (a := 268696578) (b := 133956093) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 29, (∀ w ∈ m v, w < 29 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 29, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_31202

theorem PEqualNP.Outside.L_lib_31202 : let N : List (List ℕ) := [[1, 3], [2, 11], [0, 18], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [1, 2], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [0, 2], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 1]]
∀ M : List (List ℕ), M.length = 29 →
  (∀ v : ℕ, v < 29 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 29 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 24 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31202.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
