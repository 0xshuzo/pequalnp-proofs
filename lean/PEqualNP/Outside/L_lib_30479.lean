import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30479

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 17], [5, 6], [6, 18], [19, 20], [8, 9], [9, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [6, 7], [7, 8, 20], [7, 8], [9, 10], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 21 ∧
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
  a.testBit 13 && b.testBit 21 && closed g a && closed g b &&
    (List.range 24).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 24, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 13 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 21 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(18, [1, 16, 2, 16, 13, 16, 0, 0, 17, 14, 16, 18, 19, 20, 16, 21, 22, 16, 0, 23, 24, 16, 15, 16]), (22, [0, 25, 26, 27, 28, 27, 29, 30, 31, 32, 0, 33, 34, 26, 35, 26, 36, 27, 27, 37, 38, 32, 0, 39]), (12, [40, 0, 0, 41, 42, 41, 43, 44, 45, 40, 40, 40, 0, 41, 3, 46, 47, 41, 41, 48, 49, 40, 40, 40]), (22, [0, 50, 4, 27, 51, 27, 52, 53, 54, 55, 0, 56, 57, 27, 58, 59, 60, 27, 27, 61, 62, 55, 0, 63]), (9, [5, 64, 9, 65, 66, 65, 67, 68, 69, 0, 0, 70, 71, 65, 72, 73, 74, 65, 65, 75, 76, 77, 0, 78]), (17, [79, 79, 6, 79, 0, 0, 80, 81, 82, 79, 79, 79, 79, 83, 79, 84, 85, 0, 8, 86, 87, 79, 79, 79]), (14, [88, 88, 0, 0, 89, 90, 91, 92, 93, 88, 88, 88, 88, 94, 0, 95, 96, 7, 97, 98, 99, 88, 88, 88]), (3, [100, 101, 102, 0, 0, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 102, 113, 0, 114, 115, 116, 112, 117, 118]), (5, [119, 120, 121, 122, 121, 0, 0, 123, 124, 125, 126, 127, 128, 121, 122, 121, 129, 122, 0, 130, 131, 122, 132, 133]), (17, [79, 79, 10, 79, 0, 0, 80, 81, 82, 79, 79, 79, 79, 83, 79, 84, 85, 0, 12, 86, 87, 79, 79, 79]), (14, [88, 88, 0, 0, 89, 90, 91, 92, 93, 88, 88, 88, 88, 94, 0, 95, 96, 11, 97, 98, 99, 88, 88, 88]), (3, [100, 101, 102, 0, 0, 103, 104, 134, 106, 135, 108, 109, 110, 111, 112, 102, 113, 0, 114, 136, 137, 112, 117, 118]), (5, [119, 120, 121, 138, 121, 0, 0, 139, 140, 141, 126, 127, 128, 121, 138, 121, 129, 138, 0, 142, 143, 138, 132, 133]), (16, [144, 145, 146, 0, 0, 147, 148, 149, 150, 151, 145, 152, 153, 146, 145, 154, 0, 155, 156, 157, 158, 145, 159, 145]), (7, [160, 161, 162, 161, 162, 161, 162, 0, 0, 0, 161, 163, 164, 162, 161, 162, 165, 161, 161, 162, 166, 161, 167, 161]), (9, [168, 169, 170, 65, 171, 65, 172, 173, 174, 0, 0, 175, 176, 170, 72, 170, 177, 65, 65, 178, 179, 180, 0, 181])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4762581, 10896426), (4762325, 10896682), (4764629, 10898474), (4762581, 10900522), (401448, 16375767), (4795349, 10929194), (4762581, 10961962), (5286613, 11420970), (4762325, 11945258), (4596394, 12164437), (4760532, 10902571), (4596392, 12180823), (436269, 7865296), (305213, 7865280), (305213, 6292352), (305213, 6292224), (305213, 6291968), (4762580, 10900523), (4764628, 10898475), (403499, 7979988), (436269, 7930832), (305213, 7865216), (305213, 7340928), (12985002, 3775829), (303164, 14687745), (4600489, 12174678), (434220, 16261073), (303164, 16261057), (303164, 14688129), (303164, 14688001), (466988, 16293841), (434220, 16326609)]
private def lf_1 : List (Nat × Nat) := [(303164, 16260993), (303164, 15736705), (4596394, 12180821), (434220, 7865296), (303164, 7865280), (303164, 6292352), (303164, 6292224), (303164, 6291968), (4598442, 12178773), (4600490, 12160341), (4612776, 12164437), (466988, 7898064), (434220, 7930832), (303164, 7865216), (303164, 7340928), (12985002, 3792213), (402090, 12180821), (402088, 12180823), (434220, 3670992), (303164, 3670976), (303164, 2098048), (303164, 2097920), (404138, 12178773), (406186, 12160341), (418472, 12164437), (466988, 3703760), (434220, 3736528), (303164, 3670912), (303164, 3146624), (303164, 2097664), (8790698, 3792213), (303156, 14835211)]
private def lf_2 : List (Nat × Nat) := [(303156, 16408523), (303156, 14835595), (303156, 14835467), (139272, 16637943), (335924, 14867979), (303156, 14900747), (303156, 16408459), (303156, 15884171), (172044, 14704131), (172044, 16539635), (172044, 16539619), (172044, 16277443), (172044, 14704515), (172044, 14704387), (24576, 16752637), (204812, 16572403), (172044, 16605171), (172044, 16539587), (172044, 16277379), (172044, 15753091), (43021, 16664562), (40974, 16670705), (40972, 16670707), (303148, 16408531), (303156, 16277451), (4235916, 12475763), (303156, 14704395), (4235788, 12475891), (8430606, 8281073), (43020, 16668659), (45068, 16666611), (8200, 16769015)]
private def lf_3 : List (Nat × Nat) := [(303156, 14704139), (106508, 16670707), (303116, 16408563), (4760204, 11951475), (5284492, 11427187), (4235276, 12476403), (8429582, 8282097), (43061, 16664522), (41014, 16670665), (41012, 16670667), (4760532, 10640427), (4235956, 12475723), (4760276, 10640683), (4235828, 12475851), (8430646, 8281033), (43060, 16668619), (45108, 16666571), (106548, 16670667), (4760244, 11951435), (5284532, 11427147), (4235316, 12476363), (8429622, 8282057), (41612, 12475763), (41484, 12475891), (565900, 11951475), (1090188, 11427187), (565972, 10640427), (41652, 12475723), (565972, 10640683), (41524, 12475851), (565940, 11951435), (1090228, 11427147)]
private def lf_4 : List (Nat × Nat) := [(108549, 16664570), (270392, 14802439), (73732, 16670715), (4565669, 12207450), (4828101, 10896442), (4303749, 10896442), (4303621, 10896442), (4303365, 12469754), (108548, 16668667), (110596, 16666619), (106500, 16670715), (4696741, 12076378), (4565637, 12207482), (4828037, 10896442), (5352325, 10896442), (4302853, 12470266), (567509, 15091242), (4762453, 10896554), (565460, 15097387), (567508, 15095339), (569556, 15093291), (630996, 15097387), (1614036, 15097387), (4761813, 10896938), (568277, 15090730), (402090, 12164437), (565972, 15096875), (4630573, 3670992), (4499517, 3670976), (4499517, 2098048), (4499517, 2097920), (568276, 15094827)]
private def lf_5 : List (Nat × Nat) := [(570324, 15092779), (4630573, 3736528), (4499517, 3670912), (4499517, 3146624), (4499517, 2097664), (8790698, 3775829)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (24, [])
      decide (v < 24 ∧ (g v).length < 3) && (List.range 24).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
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
private theorem cert_0 : check 2 1 (extend g_0 18 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 18 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 12 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 303164) (b := 14687745) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4600489) (b := 12174678) sub' (by decide)
  · exact good_sound (a := 434220) (b := 16261073) sub' (by decide)
  · exact good_sound (a := 4600489) (b := 12174678) sub' (by decide)
  · exact good_sound (a := 303164) (b := 16261057) sub' (by decide)
  · exact good_sound (a := 303164) (b := 14688129) sub' (by decide)
  · exact good_sound (a := 303164) (b := 14688001) sub' (by decide)
  · exact good_sound (a := 303164) (b := 14687745) sub' (by decide)
  · exact good_sound (a := 303164) (b := 14687745) sub' (by decide)
  · exact good_sound (a := 303164) (b := 14687745) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4600489) (b := 12174678) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 466988) (b := 16293841) sub' (by decide)
  · exact good_sound (a := 434220) (b := 16326609) sub' (by decide)
  · exact good_sound (a := 4600489) (b := 12174678) sub' (by decide)
  · exact good_sound (a := 4600489) (b := 12174678) sub' (by decide)
  · exact good_sound (a := 303164) (b := 16260993) sub' (by decide)
  · exact good_sound (a := 303164) (b := 15736705) sub' (by decide)
  · exact good_sound (a := 303164) (b := 14687745) sub' (by decide)
  · exact good_sound (a := 303164) (b := 14687745) sub' (by decide)
  · exact good_sound (a := 303164) (b := 14687745) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 13 (extend g_0 18 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 14 (extend g_0 18 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 15 (extend g_0 18 22) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 24, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 4762581) (b := 10896426) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 4762581) (b := 10896426) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_2
  · exact good_sound (a := 4762581) (b := 10896426) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4762325) (b := 10896682) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_3
  · exact good_sound (a := 4762581) (b := 10896426) sub' (by decide)
  · exact good_sound (a := 4764629) (b := 10898474) sub' (by decide)
  · exact good_sound (a := 4762581) (b := 10900522) sub' (by decide)
  · exact good_sound (a := 401448) (b := 16375767) sub' (by decide)
  · exact good_sound (a := 4762581) (b := 10896426) sub' (by decide)
  · exact good_sound (a := 4795349) (b := 10929194) sub' (by decide)
  · exact good_sound (a := 4762581) (b := 10961962) sub' (by decide)
  · exact good_sound (a := 4762581) (b := 10896426) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 5286613) (b := 11420970) sub' (by decide)
  · exact good_sound (a := 4762325) (b := 11945258) sub' (by decide)
  · exact good_sound (a := 4762581) (b := 10896426) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_4
  · exact good_sound (a := 4762581) (b := 10896426) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30479

theorem PEqualNP.Outside.L_lib_30479 : let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [5, 6], [6, 18], [19, 20], [8, 9], [9, 21], [10, 22], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [6, 7], [7, 8, 20], [7, 8], [9, 10], [0, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 21 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30479.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
