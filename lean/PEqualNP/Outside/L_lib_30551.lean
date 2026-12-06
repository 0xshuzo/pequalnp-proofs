import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30551

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [15, 16], [5, 17], [6, 18], [7, 19], [20, 21], [9, 10], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9, 21], [8, 9], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 18 ∧ q 0 = 20 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 24).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 24) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 24) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 24 ∧ st.testBit v = true}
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
  a.testBit 18 && b.testBit 20 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 18 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 20 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(22, [0, 9, 1, 10, 2, 11, 3, 12, 4, 13, 0, 14, 15, 16, 17, 18, 19, 7, 20, 8, 13, 21, 0, 22]), (12, [23, 0, 0, 24, 25, 26, 27, 28, 29, 23, 29, 23, 0, 30, 31, 32, 33, 34, 35, 36, 23, 37, 23, 29]), (2, [38, 39, 0, 0, 0, 40, 41, 42, 39, 38, 39, 38, 38, 43, 44, 45, 46, 47, 48, 49, 38, 50, 38, 39]), (17, [51, 52, 51, 52, 51, 0, 0, 53, 52, 51, 52, 51, 51, 54, 55, 56, 57, 0, 58, 59, 51, 60, 51, 52]), (19, [61, 62, 63, 64, 65, 66, 67, 0, 0, 68, 69, 70, 71, 72, 73, 74, 75, 76, 67, 0, 68, 5, 68, 77]), (21, [78, 79, 80, 81, 82, 83, 84, 84, 0, 0, 85, 86, 87, 88, 89, 90, 91, 92, 84, 93, 94, 0, 6, 95]), (9, [96, 97, 98, 99, 100, 101, 102, 103, 104, 0, 0, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 0, 116]), (4, [117, 118, 117, 118, 0, 0, 119, 120, 118, 117, 118, 117, 117, 121, 122, 123, 124, 0, 125, 126, 117, 127, 117, 118]), (6, [128, 129, 130, 131, 132, 133, 0, 0, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 0, 135, 145, 135, 146])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(6595242, 10100053), (6587048, 10124631), (6554272, 10222943), (830831, 7340672), (2403823, 5243392), (6597290, 10098005), (6599338, 10095957), (6595240, 10116439), (6603432, 10108247), (6587040, 10190175), (6619808, 10157407), (6554240, 10222975), (830831, 7340544), (14983850, 1711445), (10790382, 5249537), (6593193, 10118486), (6587052, 10100049), (6560417, 10216798), (6587052, 9968961), (9217390, 7346817), (6587116, 9444609), (6601385, 10110294), (6609577, 10102102), (6593185, 10184030), (6625953, 10151262), (6587052, 10100033), (6558337, 10216830), (6587116, 9968897), (9217390, 7346689), (10790378, 5249541), (6554352, 9469191), (6556325, 10216794)]
private def lf_1 : List (Nat × Nat) := [(6554288, 9993543), (9217386, 7346821), (10798570, 5257733), (10790378, 5265925), (6589093, 10184026), (6621861, 10151258), (6554288, 10124615), (6556293, 10216826), (6554352, 9993479), (9217386, 7346693), (10790378, 5380629), (6554304, 9698591), (9217386, 7477909), (10798570, 5388821), (10790378, 5397013), (10823146, 5413397), (10790378, 5446165), (6687381, 10085738), (6554304, 10222879), (9217386, 7477781), (829551, 7340800), (827502, 7340800), (819308, 7340800), (819304, 7340800), (786544, 7340800), (786528, 7340800), (786496, 7340800), (10790314, 5904981), (830575, 7340800), (829550, 7340800), (831598, 7340800), (827500, 7340800)]
private def lf_2 : List (Nat × Nat) := [(835692, 7340800), (819296, 7340800), (852064, 7340800), (917568, 7340800), (9218159, 7340800), (2402543, 5243648), (2400494, 5243648), (2392300, 5243648), (2392296, 5243648), (2359536, 5243648), (2359520, 5243648), (2359488, 5243648), (2403567, 5243648), (2402542, 5243648), (2404590, 5243648), (2400492, 5243648), (2408684, 5243648), (2392288, 5243648), (2425056, 5243648), (2490560, 5243648), (2883776, 5243648), (4981568, 3145728), (10791151, 5243648), (14984362, 1710933), (2400938, 10100053), (6596779, 1704788), (2392744, 10124631), (6596783, 1704784), (2359968, 10222943), (6596783, 1573696), (830831, 3146368), (6596847, 1049344)]
private def lf_3 : List (Nat × Nat) := [(2402986, 10098005), (2405034, 10095957), (2400936, 10116439), (2409128, 10108247), (2392736, 10190175), (2425504, 10157407), (6596783, 1704768), (2359936, 10222975), (6596847, 1573632), (2403823, 1049088), (830831, 3146240), (10789546, 1711445), (10790378, 5249557), (6685376, 9567519), (6685344, 10091871), (9217386, 7346837), (10798570, 5257749), (10790378, 5265941), (10823146, 5282325), (10790378, 5315093), (6556309, 10085738), (6685376, 10091807), (9217386, 7346709), (305263, 7865216), (303214, 7865216), (295020, 7865216), (295016, 7865216), (262256, 7865216), (262240, 7865216), (306543, 7864960), (10790314, 5380693), (306287, 7865216)]
private def lf_4 : List (Nat × Nat) := [(305262, 7865216), (307310, 7865216), (303212, 7865216), (311404, 7865216), (295008, 7865216), (327776, 7865216), (393280, 7865216), (262208, 7865216), (2403695, 5767808), (8693871, 7865216)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 24) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 24, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 24, w ≠ v → w ∉ g v →
      (∀ u < 24, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (24, []) = entry at hc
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30551

theorem PEqualNP.Outside.L_lib_30551 : let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 17], [6, 18], [7, 19], [20, 21], [9, 10], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9, 21], [8, 9], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 18 ∧ q 0 = 20 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30551.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
