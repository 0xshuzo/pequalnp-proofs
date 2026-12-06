import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31296

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2, 3], [0, 2, 7], [0, 1, 10], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [0, 2], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [1, 38], [0, 39], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 40).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 40) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 40) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 40 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 40 ∧ st.testBit v = true}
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
  a.testBit 7 && b.testBit 8 && closed g a && closed g b &&
    (List.range 40).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 40) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 40) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [3, 0, 0, 3, 3, 3, 0, 1, 3, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]), (7, [34, 35, 0, 36, 37, 38, 39, 0, 0, 2, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69]), (9, [0, 70, 0, 71, 72, 73, 74, 75, 76, 0, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(134, 889), (134, 1099511627641), (134, 1099511626617), (134, 1099511624569), (134, 1099511620473), (134, 1099511612281), (134, 1099511595897), (134, 1099511563129), (134, 1099511497593), (134, 1099511366521), (134, 1099511104377), (134, 1099510580089), (134, 1099509531513), (134, 1099507434361), (134, 1099503240057), (134, 1099494851449), (134, 1099478074233), (134, 1099444519801), (134, 1099377410937), (134, 1099243193209), (134, 1098974757753), (134, 1098437886841), (134, 1097364145017), (134, 1095216661369), (134, 1090921694073), (134, 1082331759481), (134, 1065151890297), (134, 1030792151929), (134, 962072675193), (134, 824633721721), (134, 549755814777), (249, 1099511627526)]
private def lf_1 : List (Nat × Nat) := [(130, 1099511627645), (138, 1099511627525), (178, 1099511627525), (162, 1099511627549), (192, 1099511627583), (1273, 774), (2178, 1917), (4345, 3846), (8322, 8061), (16633, 16134), (32898, 32637), (65785, 65286), (131202, 130941), (262393, 261894), (524418, 524157), (1048825, 1048326), (2097282, 2097021), (4194553, 4194054), (8388738, 8388477), (16777465, 16776966), (33554562, 33554301), (67109113, 67108614), (134217858, 134217597), (268435705, 268435206), (536871042, 536870781), (1073742073, 1073741574), (2147483778, 2147483517), (4294967545, 4294967046), (8589934722, 8589934461), (17179869433, 17179868934), (34359738498, 34359738237), (68719476985, 68719476486)]
private def lf_2 : List (Nat × Nat) := [(137438953602, 137438953341), (274877907193, 274877906694), (549755814018, 549755813757), (642, 1099511627133), (650, 1099511627013), (690, 1099511627013), (674, 1099511627037), (704, 1099511627071), (640, 1099511627135), (133, 768), (3714, 381), (2690, 1405), (12930, 1405), (8834, 7549), (49794, 7549), (33410, 32125), (197250, 32125), (131714, 130429), (787074, 130429), (524930, 523645), (3146370, 523645), (2097794, 2096509), (12583554, 2096509), (8389250, 8387965), (50332290, 8387965), (33555074, 33553789), (201327234, 33553789), (134218370, 134217085), (805307010, 134217085), (536871554, 536870269), (3221226114, 536870269), (2147484290, 2147483005)]
private def lf_3 : List (Nat × Nat) := [(12884902530, 2147483005), (8589935234, 8589933949), (51539608194, 8589933949), (34359739010, 34359737725), (206158430850, 34359737725), (137438954114, 137438952829), (824633721474, 137438952829), (549755814530, 549755813245)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 3 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (40, [])
      decide (v < 40 ∧ (g v).length < 3) && (List.range 40).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 3
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 40) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 40, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 40, w ≠ v → w ∉ g v →
      (∀ u < 40, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 40, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (40, []) = entry at hc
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 40, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31296

theorem PEqualNP.Outside.L_lib_31296 : let N : List (List ℕ) := [[1, 2, 3], [0, 2, 7], [0, 1, 10], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [0, 2], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [1, 38], [0, 39], [0, 1]]
∀ M : List (List ℕ), M.length = 40 →
  (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31296.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
