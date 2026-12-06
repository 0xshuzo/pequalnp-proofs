import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28853

abbrev V := Fin 12
def base : List (List ℕ) :=
  [[1,7],[2,8],[3,9],[4,10],[5,11],[0,6],[0,1],[1,2],[2,3],[3,4],[4,5],[5,6]]
def initial : List ℕ := [3964,3833,3571,3047,1999,3998,4028,3961,3827,3559,3023,1951]

def valid (d : List ℕ) (e : V → V) := ∀ v : V, (d.getD v 0).testBit (e v) = true
def narrow (d : List ℕ) (r s : ℕ) := d.set r (d.getD r 0 &&& s)

theorem narrow_ok {d e r s} (h : valid d e)
    (hs : ∀ v : V, v.val = r → s.testBit (e v : ℕ) = true) : valid (narrow d r s) e := by
  intro v
  by_cases hv : v.val = r
  · subst r
    have hn : v.val < d.length := by
      by_contra! hh
      have hz := h v
      simp [List.getD, List.getElem?_eq_none hh] at hz
    have hh := h v
    simpa [narrow, List.getD, List.getElem?_eq_getElem hn, hn, Nat.testBit_and, hs v rfl]
      using hh
  · simpa [narrow, List.getD, List.getElem?_set, hv, Ne.symm hv] using h v

def covered (d : List ℕ) (a : ℕ) :=
  (List.finRange 12).all fun v =>
    !(a.testBit v) || (base.getD v []).any (fun w => a.testBit w) ||
      (d.getD v 0 &&& a == d.getD v 0)

def pairOK (d : List ℕ) (a b : ℕ) :=
  a.testBit 4 && b.testBit 6 && (a &&& b == 0) && covered d a && covered d b

def Goal (M : List (List ℕ)) :=
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧
    ∀ i j, p i ≠ q j

def Edges (M : List (List ℕ)) (e : V → V) := ∀ v : V,
  (∀ w ∈ base.getD v [], w ∈ M.getD v [] ∧ w < 12) ∧ (e v).val ∈ M.getD v []

theorem walk {M e d a} (he : Edges M e) (hd : valid d e) (hc : covered d a = true)
    (s : V) (hs : a.testBit s = true) :
    ∃ p : ℕ → ℕ, p 0 = s.val ∧ (∀ i, p (i+1) ∈ M.getD (p i) []) ∧
      ∀ i, a.testBit (p i) = true := by
  classical
  let S := {v : V // a.testBit v}
  have step (x : S) : ∃ y : S, y.val.val ∈ M.getD x.val.val [] := by
    obtain ⟨v,hv⟩ := x
    have hh := List.all_eq_true.mp hc v (List.mem_finRange v)
    simp only [hv, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hh
    rcases hh with h | h
    · obtain ⟨w, hw, hb⟩ := List.any_eq_true.mp h
      obtain ⟨hm, hlt⟩ := (he v).1 w hw
      exact ⟨⟨⟨w,hlt⟩,hb⟩,hm⟩
    · have ht := congrArg (fun n : ℕ => n.testBit (e v)) h
      simp only [Nat.testBit_and, hd v, Bool.true_and] at ht
      exact ⟨⟨e v,ht⟩,(he v).2⟩
  let p : ℕ → S := Nat.rec ⟨s,hs⟩ (fun _ x => (step x).choose)
  exact ⟨fun i => (p i).val.val, rfl, fun i => (step (p i)).choose_spec, fun i => (p i).property⟩

theorem finish {M e d a b} (he : Edges M e) (hd : valid d e) (h : pairOK d a b = true) :
    Goal M := by
  simp only [pairOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hz⟩,ca⟩,cb⟩ := h
  obtain ⟨p,hp,sp,ap⟩ := walk he hd ca 4 ha
  obtain ⟨q,hq,sq,bq⟩ := walk he hd cb 6 hb
  refine ⟨p,q,hp,hq,fun i => ⟨sp i,sq i⟩,?_⟩
  intro i j hij
  have ht := congrArg (fun n : ℕ => n.testBit (p i)) hz
  have bp : b.testBit (p i) = true := hij ▸ bq j
  simp [Nat.testBit_and, ap i, bp] at ht

inductive Tree where
  | leaf (a b : ℕ)
  | fork (r s : ℕ) (yes no : Tree)

def verify : Tree → List ℕ → Bool
  | .leaf a b, d => pairOK d a b
  | .fork r s l t, d =>
    verify l (narrow d r s) && verify t (narrow d r (4095 ^^^ s))

theorem sound {M e} (he : Edges M e) (t : Tree) : ∀ d, valid d e → verify t d = true → Goal M := by
  induction t with
  | leaf a b => exact fun _ hd ht => finish he hd ht
  | fork r s l t il it =>
    intro d hd ht
    simp only [verify, Bool.and_eq_true] at ht
    obtain ⟨hl,hr⟩ := ht
    by_cases h : ∀ v : V, v.val = r → s.testBit (e v) = true
    · exact il _ (narrow_ok hd h) hl
    · push Not at h
      obtain ⟨u,hu,hs⟩ := h
      apply it _ (narrow_ok hd ?_) hr
      intro v hv
      have : v = u := Fin.ext (hv.trans hu.symm)
      subst v
      have allBits : ∀ w : V, (4095 : ℕ).testBit w = true := by decide
      simp [Nat.testBit_xor, allBits, hs]

def cuts (xs : List (ℕ × ℕ × ℕ)) (t : Tree) := xs.foldr (fun (a,b,r) k =>
  Tree.fork r (if a.testBit r then a else b) (.leaf a b) k) t

def cert : Tree :=
  let lll := cuts [(180,2891,5),(1330,2765,8),(310,2241,7),(314,3781,9),(913,3182,4),
    (945,3150,10),(2076,2019,11),(2323,1772,6),(2070,2025,11)] (.leaf 2961 1134)
  let x := cuts [(180,3915,5),(306,3789,8),(310,2241,7),(314,3781,9),(2076,2019,11),
    (2327,1640,6),(2070,2025,11),(2324,1771,1),(50,4045,5),(312,3783,9),(51,3012,6),
    (2324,1769,7),(2449,1646,8)] (.leaf 3344 751)
  let y := cuts [(2993,1102,8),(2737,1358,7),(441,3654,9),(2078,1505,11)] (.leaf 3344 751)
  let z := cuts [(276,3819,1),(279,3688,6),(278,3817,7),(401,3694,8),(409,3686,9),
    (51,3012,6),(2078,1505,11),(50,4045,5),(1298,2797,8),(304,3791,5),(180,3915,10)] (.leaf 433 3662)
  let ll := cuts [(53,4042,10),(53,3018,3),(22,4073,4),(560,3535,5)]
    (.fork 3 1 lll (.fork 4 64 (.fork 10 1 x y) z))
  let u := cuts [(2072,1511,11),(2327,1640,6),(3346,749,8),(2481,1614,10),(566,3529,5),
    (948,3147,1),(442,2629,9),(692,3403,5),(304,3791,8),(308,2241,7),(401,3694,4),
    (2078,1505,11)] (.leaf 2449 1646)
  let v := cuts [(442,2117,5),(2100,1995,10),(2481,1614,8),(3346,749,11)] (.leaf 2077 1506)
  let lr := cuts [(1595,2500,6),(560,2503,5),(689,2374,7),(534,3561,4),(2489,582,9),
    (3505,590,3)] (.fork 2 256 u v)
  let l := cuts [(61,3010,8),(565,3530,10),(565,2506,3)] (.fork 2 16 ll lr)
  let i := cuts [(313,2758,9),(534,3433,4),(2072,2023,11),(2327,1640,6),(3346,749,8),
    (2225,838,7),(945,3150,10),(2326,1769,7),(433,3662,10),(566,3529,5),(433,2638,3),
    (436,2115,1),(2078,1505,11),(2324,1771,1),(51,3012,6),(2449,1646,8),(304,3791,5),
    (305,3790,10)] (.leaf 692 3403)
  let j := cuts [(278,3689,4),(561,3534,10),(2326,1641,11),(2076,1507,8),(2076,1251,1),
    (306,3789,5),(2072,2023,9),(307,2756,6),(188,2625,5),(560,2511,3),(189,2626,1),
    (59,3012,6),(433,2630,7),(560,3535,10),(181,3914,2)] (.leaf 560 2503)
  let r := cuts [(825,2246,2)] (.fork 0 256 i j)
  cuts [(693,3402,10),(2709,1386,11),(3354,741,9),(693,2378,3),(661,3434,4),(3354,229,2),
    (189,2370,8),(3358,225,7),(56,4039,5),(189,2114,1),(3358,97,0),(24,4071,4),(63,2112,6),
    (1040,3055,4),(2096,1999,5),(1982,2113,0),(1853,2242,1),(3088,1007,11),(2335,1120,6),
    (2334,1249,7),(2334,1121,0),(2330,1765,9),(57,3014,0),(185,2886,7),(189,2882,8),
    (1072,3015,5),(2330,1253,2),(3001,70,2),(4017,78,3)] (.fork 0 4 l r)

set_option maxRecDepth 10000 in
theorem checked : verify cert initial = true := by decide +kernel

end PEqualNP.Outside.L_lib_28853

open PEqualNP.Outside.L_lib_28853

theorem PEqualNP.Outside.L_lib_28853 : (let N : List (List ℕ) := [[1, 7], [2, 8], [3, 9], [4, 10], [5, 11], [0, 6], [0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]]
∀ M : List (List ℕ), M.length = 12 →
  (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  change ∀ v : ℕ, v < 12 → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card at h
  have size : ∀ v : V, (base.getD v []).toFinset.card ≤ 2 := by decide +kernel
  have extra (v : V) : ∃ w : V, w.val ∈ M.getD v [] ∧ w.val ∉ base.getD v [] := by
    by_contra! hn
    have sub : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
      intro w hw
      have hm := List.mem_toFinset.mp hw
      exact List.mem_toFinset.mpr (hn ⟨w,((h v v.isLt).2.1 w hm).1⟩ hm)
    have := Finset.card_le_card sub
    have := size v
    have := (h v v.isLt).2.2
    omega
  let e := fun v => (extra v).choose
  have he : Edges M e := fun v => ⟨fun w hw => by
    have hm := (h v v.isLt).1 w hw
    exact ⟨hm,((h v v.isLt).2.1 w hm).1⟩, (extra v).choose_spec.1⟩
  have init : ∀ v w : V, w.val ≠ v.val → w.val ∉ base.getD v [] →
      (initial.getD v 0).testBit w = true := by decide +kernel
  exact sound he cert initial (fun v => init v (e v)
    (((h v v.isLt).2.1 _ (he v).2).2) (extra v).choose_spec.2) checked
