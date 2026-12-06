import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29741_aux

abbrev Graph := ℕ → List ℕ

def base : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 12], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [5, 13], [5, 6], [6, 15], [0, 6]]

def baseGraph : Graph := fun v => base.getD v []

def extend (g : Graph) (v w : ℕ) : Graph := fun u => if u = v then w :: g v else g u

def closed (g : Graph) (st : ℕ) : Bool :=
  (List.range 16).all (fun v => !st.testBit v || (g v).any (fun w => decide (w < 16) && st.testBit w))

theorem walk {g m : Graph} (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : ℕ} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : ℕ → ℕ, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧ ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : ℕ // v < 16 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have hv := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    rw [v.property.2] at hv
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨w, hw, hb, ht⟩ := hv
    exact ⟨⟨w, hb, ht⟩, sub v.val v.property.1 w hw⟩
  let seq : ℕ → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => Classical.choose (step v))
  refine ⟨fun i => (seq i).val, rfl, ?_, fun i => (seq i).property⟩
  intro i
  exact Classical.choose_spec (step (seq i))

def good (g : Graph) (a b : ℕ) : Bool :=
  a.testBit 7 && b.testBit 9 && closed g a && closed g b &&
    (List.range 16).all (fun i => !(a.testBit i && b.testBit i))

theorem good_sound {g m : Graph} {a b : ℕ}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) :
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 9 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  unfold good at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := List.all_eq_true.mp hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  cases d

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br0 : List (ℕ × List ℕ) := [(15, [0,42,43,42,43,43,0,43,44,42,42,42,45,46,43,0]), (3, [55,56,57,0,0,58,59,57,60,56,56,0,61,62,63,64]), (10, [48,49,0,0,50,51,52,53,54,49,0,1,65,66,67,68]), (1, [72,0,0,73,74,75,76,77,78,79,0,80,81,82,83,84]), (0, [0,0,70,70,70,70,70,0,71,70,3,85,86,87,88,89]), (3, [55,56,57,0,0,58,59,57,60,56,56,0,61,62,63,64]), (10, [48,49,0,0,50,51,52,4,54,49,0,5,65,66,67,68]), (5, [93,94,95,94,95,0,0,95,96,94,94,94,97,98,0,99]), (14, [100,101,102,101,102,102,0,102,103,101,101,101,104,105,0,0]), (11, [0,47,2,47,0,0,69,6,90,47,47,0,91,92,7,8]), (15, [0,111,112,111,112,112,0,44,113,112,111,111,114,115,112,0]), (3, [123,124,125,0,0,126,127,60,128,125,124,0,129,130,131,132]), (10, [117,53,0,0,118,119,120,53,121,122,0,11,133,134,135,136]), (10, [140,70,0,0,141,142,143,70,144,122,0,145,146,147,148,149]), (1, [151,0,0,73,152,153,154,77,155,156,0,80,157,158,159,160]), (10, [163,164,0,0,165,166,167,164,168,169,0,170,171,172,173,174]), (3, [161,162,15,0,0,175,176,162,177,124,162,0,178,179,180,181]), (0, [0,0,139,13,139,139,139,0,150,139,14,16,182,183,184,185]), (15, [0,111,138,111,138,138,0,17,186,138,111,111,187,188,138,0]), (1, [199,0,0,200,201,202,203,204,205,156,0,206,207,208,209,210]), (6, [0,0,194,195,194,196,0,197,198,194,19,211,194,194,212,213]), (3, [123,124,125,0,0,126,127,60,128,125,124,0,129,130,131,132]), (10, [189,190,0,0,191,192,193,190,20,122,0,21,214,215,216,217]), (5, [220,221,222,221,222,0,0,96,223,222,221,221,224,225,0,226]), (14, [227,228,229,228,229,229,0,103,230,229,228,228,231,232,0,0]), (11, [10,116,12,116,0,0,137,18,22,116,116,0,218,219,23,24]), (10, [234,235,0,0,236,237,238,235,239,122,0,240,241,242,243,244]), (1, [247,0,0,248,249,250,251,252,253,156,0,254,255,256,257,258]), (10, [163,164,0,0,165,166,167,164,168,169,0,125,171,261,173,262]), (3, [259,260,28,0,0,263,264,260,265,124,260,0,266,267,268,269]), (13, [110,25,233,26,233,0,0,245,246,233,27,29,233,0,270,271]), (7, [41,0,9,106,107,108,109,0,0,30,272,273,274,275,276,277])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def br1 : List (ℕ × List ℕ) := [(8, [40,31,0,278,279,280,281,282,0,0,283,284,285,286,287,288]), (13, [110,290,233,290,233,0,0,245,246,233,290,291,233,0,270,271]), (8, [301,302,0,303,304,305,306,302,0,0,307,308,309,310,311,312]), (1, [295,0,0,296,297,298,299,300,34,156,0,313,314,315,316,317]), (4, [319,320,321,320,0,0,322,323,324,321,320,325,0,326,327,328]), (12, [329,330,331,330,331,0,332,333,334,331,330,335,0,0,336,337]), (2, [39,32,0,0,0,289,33,292,293,294,35,318,36,37,338,339])]

def branches : List (List (ℕ × List ℕ)) := [br0, br1]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf0 : List (ℕ × ℕ) := [(389, 1658), (385, 518), (129, 518), (12501, 52778), (49332, 3595), (49588, 3595), (53428, 3595), (57524, 3595), (245, 3594), (2188, 1539), (253, 1538), (2188, 1650), (2188, 1634), (49341, 1602), (1154, 2572), (253, 1794), (141, 3698), (245, 1546), (140, 3698), (49325, 15954), (49333, 1610), (396, 3698), (49333, 13898), (49333, 9802), (49293, 3698), (32909, 3698), (49341, 13890), (49341, 9794), (2188, 17986), (2188, 34307), (49333, 3658), (1154, 637)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf1 : List (ℕ × ℕ) := [(1154, 893), (2188, 515), (2186, 1653), (2188, 626), (2188, 610), (49341, 578), (130, 1661), (253, 770), (253, 514), (2178, 1661), (49341, 12866), (49341, 8770), (2188, 16962), (2188, 33283), (1154, 2685), (1154, 4733), (1154, 8829), (1154, 17021), (1154, 33405), (245, 3850), (49333, 15946), (49333, 11850), (181, 20042), (12501, 3626), (180, 20042), (436, 20042), (4276, 20042), (8372, 20042), (32949, 20042), (16565, 36426), (12501, 20010), (16564, 36363)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf2 : List (ℕ × ℕ) := [(16820, 36363), (20660, 36363), (24756, 36363), (249, 518), (241, 518), (225, 518), (193, 518), (12693, 3690), (12757, 52778), (3211, 49716), (3211, 49972), (3211, 53812), (3211, 57908), (501, 3594), (1155, 2572), (1266, 2572), (1250, 2572), (1218, 2572), (1410, 2572), (509, 1538), (397, 3698), (501, 1546), (3314, 524), (493, 15890), (461, 15890), (3314, 780), (501, 13834), (501, 9738), (16845, 15890), (33165, 3698), (5346, 2572), (9346, 2572)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf3 : List (ℕ × ℕ) := [(17602, 2572), (33923, 2572), (49589, 3658), (3210, 49716), (3210, 629), (49596, 1539), (13458, 2669), (50338, 12893), (1218, 49725), (1410, 637), (3202, 637), (13442, 637), (9346, 637), (50306, 637), (33922, 637), (3210, 885), (49596, 515), (12434, 3693), (49314, 13917), (194, 50749), (386, 1661), (509, 514), (12418, 1661), (8322, 1661), (49282, 1661), (32898, 1661), (49588, 1547), (1162, 2677), (1155, 524), (1154, 524), (1266, 524), (1250, 524)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf4 : List (ℕ × ℕ) := [(1218, 524), (1410, 524), (396, 1538), (3202, 524), (5346, 524), (9346, 524), (17602, 524), (33922, 524), (50346, 14933), (1226, 51765), (1418, 2677), (13450, 2677), (9354, 2677), (50314, 2677), (33930, 2677), (3210, 4725), (3210, 8821), (3210, 17013), (3210, 33397), (3210, 49972), (3210, 53812), (3210, 57908), (1155, 2828), (1154, 2828), (1266, 2828), (1250, 2828), (1218, 2828), (52395, 12884), (1410, 636), (3466, 628), (12756, 52779), (52395, 13140)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf5 : List (ℕ × ℕ) := [(131, 1660), (51371, 13908), (242, 2828), (226, 2828), (194, 2828), (130, 1660), (386, 1660), (51363, 13916), (4322, 2828), (8322, 1660), (16578, 2828), (32899, 1660), (1410, 2684), (3466, 17012), (3466, 33396), (5346, 2828), (9346, 2828), (17602, 2828), (33923, 2828), (501, 15882), (501, 11786), (437, 20042), (12757, 3626), (19658, 564), (19658, 820), (19658, 4660), (19658, 8756), (33205, 20042), (16821, 36426), (12757, 20010), (35979, 16948), (35979, 17204)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf6 : List (ℕ × ℕ) := [(35979, 21044), (35979, 25140), (3306, 12820), (1155, 12828), (1154, 12828), (51629, 13906), (1250, 12828), (1218, 12828), (1410, 12828), (3298, 12828), (49597, 13890), (49597, 9794), (17602, 12828), (33923, 12828), (12692, 3690), (3306, 13076), (131, 13852), (2282, 13844), (51629, 12882), (226, 13852), (194, 13852), (130, 13852), (386, 13852), (2274, 13852), (49597, 12866), (49597, 8770), (16578, 13852), (32899, 13852), (1163, 14868), (1162, 14868), (9442, 524), (33923, 524)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf7 : List (ℕ × ℕ) := [(1258, 14868), (1226, 14868), (1418, 14868), (49589, 13898), (49589, 9802), (17610, 14868), (33931, 14868), (61845, 3690), (45461, 3690), (1273, 518), (2289, 518), (4321, 518), (8417, 518), (16577, 518), (32897, 518), (505, 518), (497, 518), (481, 518), (449, 518), (384, 518), (1529, 518), (2545, 518), (4577, 518), (8673, 518), (16833, 518), (33153, 518), (49573, 13914), (453, 13850), (453, 15898), (388, 1658), (1274, 772), (1274, 516)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf8 : List (ℕ × ℕ) := [(131, 1540), (250, 1540), (242, 1540), (226, 1540), (194, 1540), (130, 1540), (387, 1540), (386, 1540), (506, 1540), (498, 1540), (482, 1540), (450, 1540), (52649, 12886), (2546, 1540), (4578, 1540), (8674, 1540), (16834, 1540), (33155, 1540), (2290, 1540), (4322, 1540), (8418, 1540), (16578, 1540), (32899, 1540), (51621, 13914), (405, 3690), (4581, 1562), (3306, 532), (53669, 1626), (404, 3690), (3306, 788), (4581, 3610), (53669, 9818)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def lf9 : List (ℕ × ℕ) := [(49557, 3690), (33173, 3690), (4501, 3690), (8677, 5658), (3306, 4628), (57765, 5722), (4500, 3690), (3306, 4884), (8677, 7706), (53653, 3690), (37269, 3690), (49541, 1658), (33157, 1658)]

def leaves : List (List (ℕ × ℕ)) := [lf0, lf1, lf2, lf3, lf4, lf5, lf6, lf7, lf8, lf9]

def check : ℕ → ℕ → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 39 then
      let br := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (br.1 < 16 ∧ (g br.1).length < 3) &&
        (List.range 16).all (fun w =>
          decide (w = br.1) || (g br.1).any (· == w) || check d (br.2.getD w 0) (extend g br.1 w))
    else
      let k := idx - 39
      let lf := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g lf.1 lf.2

theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : ℕ) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 9 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j) :
    ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 9 ∧
      (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra h
    have hsub : (m v).toFinset ⊆ (g v).toFinset := by
      intro z hz
      by_cases hzg : z ∈ g v
      · exact List.mem_toFinset.mpr hzg
      · exact (h ⟨z, List.mem_toFinset.mp hz, hzg⟩).elim
    have h1 := Finset.card_le_card hsub
    have h2 := List.toFinset_card_le (l := g v)
    have h3 := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst he
    dsimp only [extend] at hz
    simp only [↓reduceIte, List.mem_cons] at hz
    rcases hz with rfl | hzg
    · exact hw
    · exact sub u hu z hzg
  · dsimp only [extend] at hz
    simp only [he, ↓reduceIte] at hz
    exact sub u hu z hz

theorem check_sound (m : Graph)
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card) :
    ∀ (d idx : ℕ) (g : Graph), (∀ v < 16, ∀ w ∈ g v, w ∈ m v) → check d idx g = true →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 9 ∧
        (∀ i : ℕ, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j : ℕ, p i ≠ q j := by
  intro d
  induction d with
  | zero => intro _ _ _ h; simp [check] at h
  | succ d ih =>
    intro idx g sub hc
    unfold check at hc
    split at hc
    · dsimp only at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        List.any_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨hv, hl⟩, hall⟩
      refine step_branch deg _ hv g hl sub ?_
      intro w hw_lt hw_ne hw_not sub'
      have hw := hall w (List.mem_range.mpr hw_lt)
      rcases hw with (rfl | ⟨u, hu, heq⟩) | hc'
      · exact absurd rfl hw_ne
      · exact absurd (heq ▸ hu) hw_not
      · exact ih _ (extend g _ w) sub' hc'
    · exact good_sound sub hc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem hcert : check 11 38 baseGraph = true := by decide +kernel

end PEqualNP.Outside.L_lib_29741_aux

theorem PEqualNP.Outside.L_lib_29741 : (let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 12], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [5, 13], [5, 6], [6, 15], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  exact PEqualNP.Outside.L_lib_29741_aux.check_sound (fun v => M.getD v []) (fun v hv => ⟨(h v hv).2.1, (h v hv).2.2⟩) 11 38 PEqualNP.Outside.L_lib_29741_aux.baseGraph (fun v hv => (h v hv).1) PEqualNP.Outside.L_lib_29741_aux.hcert
