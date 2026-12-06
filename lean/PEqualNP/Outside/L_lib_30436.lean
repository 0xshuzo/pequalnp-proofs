import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30436

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [4, 15], [5, 6], [16, 17], [7, 8], [8, 18], [19, 20], [10, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [6, 7, 17], [6, 7], [8, 9], [9, 10, 20], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 22).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 22) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 22) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 22 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 22 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 16 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [13, 1, 13, 0, 0, 14, 2, 13, 7, 13, 8, 13, 13, 9, 0, 15, 13, 16, 13, 17, 18, 13]), (10, [0, 0, 19, 20, 21, 22, 23, 23, 23, 23, 0, 24, 25, 26, 27, 28, 23, 23, 23, 23, 23, 23]), (4, [29, 30, 29, 30, 0, 0, 0, 29, 31, 29, 32, 33, 34, 30, 29, 35, 29, 3, 29, 36, 37, 29]), (6, [38, 4, 39, 40, 41, 42, 0, 0, 0, 43, 5, 44, 45, 46, 47, 48, 49, 6, 50, 51, 52, 53]), (10, [0, 0, 54, 55, 56, 57, 58, 59, 59, 59, 0, 60, 61, 62, 63, 64, 59, 59, 59, 59, 59, 59]), (20, [65, 66, 67, 68, 69, 70, 71, 72, 72, 0, 0, 73, 74, 75, 76, 77, 72, 78, 72, 72, 0, 79]), (5, [80, 81, 81, 81, 81, 0, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 0, 0, 92, 93, 94, 95]), (6, [96, 97, 98, 99, 41, 100, 0, 0, 0, 101, 102, 103, 104, 105, 106, 107, 49, 108, 109, 110, 111, 112]), (20, [113, 114, 115, 116, 69, 117, 71, 118, 71, 0, 0, 119, 120, 121, 122, 123, 71, 118, 118, 71, 0, 124]), (10, [0, 0, 19, 125, 56, 126, 58, 127, 58, 127, 0, 24, 25, 10, 27, 128, 58, 127, 127, 58, 58, 127]), (1, [129, 0, 0, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 0, 140, 141, 11, 142, 143, 144, 145, 146]), (12, [147, 0, 0, 148, 149, 150, 151, 147, 151, 147, 151, 147, 0, 152, 12, 153, 147, 154, 147, 155, 156, 147]), (2, [157, 158, 0, 0, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 0, 169, 170, 171, 172, 173, 174, 175])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(664954, 2448005), (533850, 2579109), (533850, 2611877), (533850, 2579077), (1189242, 2972293), (664954, 3496581), (2534059, 1656148), (16390, 4163576), (16390, 4130800), (16390, 4130784), (16390, 4130752), (2536107, 1658196), (2534059, 1660244), (16390, 4171768), (2525871, 1656144), (16390, 4163568), (697706, 2448021), (8218, 4153285), (533786, 2579141), (9242, 4152261), (10266, 4151237), (12314, 4149189), (40986, 4153285), (533530, 3627973), (1057818, 3103685), (665018, 88133), (665018, 81988), (673174, 98408), (689582, 65616), (656798, 65632), (665018, 2185797), (665018, 88132)]
private def lf_1 : List (Nat × Nat) := [(665018, 86084), (673174, 106600), (656830, 81984), (656798, 98400), (656830, 65600), (665018, 2447941), (1189306, 2710085), (665018, 3234373), (665018, 2185285), (2501307, 1656132), (16454, 4163512), (2525871, 1639760), (94, 4130720), (2493119, 1639744), (94, 4130688), (2503355, 1658180), (2501307, 1660228), (16454, 4171704), (2493119, 1656128), (94, 4163488), (403130, 1661253), (1188282, 89157), (403130, 1655108), (17494, 2064808), (427694, 1638736), (1118, 2032032), (394942, 1638720), (132222, 1900928), (1714618, 87109), (1716666, 85061), (17494, 2073000), (394942, 1655104)]
private def lf_2 : List (Nat × Nat) := [(1118, 2064800), (1118, 2032000), (403130, 3758405), (2111, 196672), (62, 196672), (566634, 2579093), (525758, 196672), (525630, 196672), (1598, 196672), (1086, 196672), (2110, 196672), (4158, 196672), (8254, 196672), (16446, 196672), (32830, 196672), (787774, 196672), (525374, 196672), (1049662, 196672), (2098238, 196672), (697770, 88149), (8282, 4153221), (697770, 82004), (541958, 229496), (541958, 196704), (697770, 2185813), (140410, 4021125), (141434, 4020101), (143482, 4018053), (541958, 237688), (689582, 82000), (541958, 229488), (541958, 196672)]
private def lf_3 : List (Nat × Nat) := [(697770, 2447957), (664698, 3496837), (1188986, 2972549), (697770, 2185301), (435882, 1661269), (1188218, 2449029), (435882, 1655124), (17414, 2064888), (17414, 2032096), (17414, 2032064), (1714554, 2446981), (1716602, 2444933), (17414, 2073080), (427694, 1655120), (17414, 2064880), (435882, 3758421), (24582, 4163576), (24582, 4130784), (24582, 4130752), (24582, 4163568), (2051, 4188156), (656762, 2456197), (656754, 2456197), (656738, 2456197), (525634, 2620093), (2361987, 1828220), (525570, 2620157), (2099715, 2090492), (1026, 4193277), (2050, 4192253), (4098, 4190205), (542034, 2595501)]
private def lf_4 : List (Nat × Nat) := [(689522, 2456197), (656706, 2489021), (2361859, 1828348), (525314, 3668989), (1049602, 3144701), (2099203, 2091004), (656766, 2431617), (24582, 4169721), (24582, 4136945), (525662, 2562721), (24582, 4136897), (542038, 2603689), (525662, 2595489), (525662, 2562689), (1181054, 2955905), (656766, 3480193), (2055, 4171768), (6, 4194297), (525654, 2620073), (2493095, 1680728), (525638, 2620089), (2361991, 1811832), (525574, 2620153), (2099719, 2074104), (1030, 4193273), (2054, 4192249), (4102, 4171768), (8198, 4186105), (2525863, 1647960), (664954, 2431621), (656710, 2489017), (2361863, 1811960)]
private def lf_5 : List (Nat × Nat) := [(525318, 3668985), (1049606, 3144697), (2099207, 2074616)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 22) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 22, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 22, w ≠ v → w ∉ g v →
      (∀ u < 22, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (22, []) = entry at hc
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 22, (∀ w ∈ m v, w < 22 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 22, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30436

theorem PEqualNP.Outside.L_lib_30436 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 6], [16, 17], [7, 8], [8, 18], [19, 20], [10, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [6, 7, 17], [6, 7], [8, 9], [9, 10, 20], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30436.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
