import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30566

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [6, 17], [7, 18], [8, 19], [9, 20], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 12 ∧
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
  a.testBit 10 && b.testBit 12 && closed g a && closed g b &&
    (List.range 22).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 22, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 22) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 22) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [1, 11, 5, 11, 0, 0, 12, 7, 13, 8, 14, 15, 11, 11, 11, 0, 16, 9, 17, 10, 18, 19]), (9, [0, 20, 21, 20, 21, 21, 21, 21, 21, 0, 0, 2, 21, 22, 23, 20, 21, 21, 21, 21, 21, 24]), (19, [3, 25, 26, 25, 26, 26, 26, 26, 0, 0, 27, 28, 26, 29, 30, 25, 26, 26, 26, 0, 31, 32]), (0, [0, 33, 34, 35, 36, 37, 38, 39, 40, 4, 41, 0, 0, 42, 43, 44, 45, 46, 47, 48, 49, 50]), (20, [51, 52, 52, 52, 52, 52, 52, 52, 52, 0, 0, 53, 52, 52, 52, 52, 52, 52, 52, 52, 0, 54]), (14, [55, 55, 0, 0, 56, 57, 58, 59, 60, 61, 55, 55, 62, 63, 0, 6, 64, 65, 66, 67, 68, 69]), (3, [70, 71, 72, 0, 0, 73, 74, 75, 76, 77, 78, 79, 72, 80, 71, 0, 81, 82, 83, 84, 85, 86]), (17, [87, 88, 89, 88, 89, 89, 0, 0, 90, 91, 92, 93, 89, 94, 95, 88, 89, 0, 96, 97, 98, 99]), (19, [100, 25, 101, 25, 101, 101, 101, 101, 0, 0, 27, 102, 101, 103, 104, 25, 101, 101, 101, 0, 31, 32]), (5, [105, 106, 107, 106, 107, 0, 0, 108, 109, 110, 111, 112, 107, 113, 114, 106, 107, 0, 115, 116, 117, 118]), (7, [119, 120, 121, 120, 121, 121, 121, 0, 0, 122, 123, 124, 121, 125, 126, 120, 121, 121, 121, 0, 127, 128])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4085, 61450), (3450186, 727733), (3187978, 989941), (2139146, 2038773), (2141194, 2036725), (3515722, 662197), (3450122, 727797), (3187722, 990197), (4085, 2158602), (1379669, 717482), (44043, 2036724), (52235, 2044916), (44043, 2053108), (1379669, 2814634), (331605, 716970), (44043, 987380), (2794666, 1383253), (2796714, 1381205), (52235, 995572), (44043, 1003764), (3843242, 334677), (331605, 2814122), (41995, 2038772), (1377621, 719530), (33801, 2063350), (1377617, 719534), (656545, 1440606), (1312065, 785086), (525441, 1571710), (1049857, 1047294), (1025, 2096126), (1385813, 711338)]
private def lf_1 : List (Nat × Nat) := [(1394005, 703146), (33793, 2063358), (1377601, 719550), (656513, 1440638), (1312001, 785150), (525313, 1571838), (1049601, 1047550), (2098177, 2096126), (2795178, 1382741), (1537, 2093566), (1537, 2095614), (1537, 4190718), (19459, 36876), (28659, 36876), (28643, 36876), (28611, 36876), (28547, 36876), (28419, 36876), (28163, 36876), (35853, 28674), (27651, 36876), (94179, 36876), (159683, 36876), (290691, 36876), (552451, 36876), (1076227, 36876), (2124803, 36876), (2156530, 6157), (4085, 28682), (61427, 4108), (3532114, 662189), (3417418, 727733)]
private def lf_2 : List (Nat × Nat) := [(3466610, 531085), (3155210, 989941), (3204594, 6669), (2106378, 2038773), (2108426, 2036725), (53235, 12300), (3482954, 662197), (3466610, 662157), (3417354, 727797), (3204594, 530957), (3154954, 990197), (4085, 2125834), (2140042, 202805), (69589, 192554), (44939, 200756), (3319082, 858837), (3188106, 203317), (2270250, 1907669), (2272298, 1905621), (53131, 208948), (44939, 217140), (3581226, 596693), (3188106, 727605), (3318826, 859093), (69589, 2289706), (2139658, 989429), (44555, 987380), (2139658, 989428), (52747, 995572), (44555, 1003764), (2271178, 71733), (69589, 61482)]
private def lf_3 : List (Nat × Nat) := [(176075, 69684), (3581258, 596661), (3188010, 858837), (3319242, 72245), (2139178, 1907669), (2141226, 1905621), (184267, 77876), (176075, 86068), (3450154, 596693), (3319242, 596533), (3187754, 859093), (69589, 2158634), (2663946, 465141), (331605, 192682), (568843, 463092), (3712266, 465653), (2270378, 1383253), (2272426, 1381205), (577035, 471284), (568843, 479476), (3318954, 334677), (331605, 2289834)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (22, [])
      decide (v < 22 ∧ (g v).length < 3) && (List.range 22).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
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

end PEqualNP.Outside.L_lib_30566

theorem PEqualNP.Outside.L_lib_30566 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 16], [6, 17], [7, 18], [8, 19], [9, 20], [0, 10], [0, 21], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 22 →
  (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30566.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
