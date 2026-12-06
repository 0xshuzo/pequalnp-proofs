import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27743

def clL : List (List ℕ) := [[0, 2, 4], [5, 6, 8], [1, 3, 10], [11, 6, 8], [1, 2, 12], [13, 14, 16], [0, 3, 18], [19, 14, 17], [20, 22, 24], [25, 7, 8], [20, 22, 26], [27, 6, 9], [21, 22, 18], [19, 14, 16], [20, 23, 12], [18, 14, 17]]

def T1 : List (List (ℕ × Bool)) :=
  [[(0, false), (0, false), (3075, false), (0, false), (3073, false), (0, false), (3073, false), (0, false), (3074, true), (0, false), (3132, true), (0, false), (3073, false), (0, false), (3073, false), (0, false)],
   [(0, false), (0, false), (3075, false), (0, false), (3073, true), (0, false), (3132, true), (0, false), (3074, false), (0, false), (3074, false), (0, false), (3073, true), (0, false), (3074, false), (0, false)],
   [(0, false), (0, false), (3076, false), (0, false)],
   [(0, false), (0, false), (3100, false), (0, false), (3092, true), (0, false), (3107, true), (0, false), (3084, false), (0, false), (3084, false), (0, false), (3084, false), (0, false), (3084, false), (0, false)],
   [(0, false), (0, false), (3100, false), (0, false), (3092, false), (0, false), (3092, false), (0, false), (3084, true), (0, false), (3107, true), (0, false), (3084, true), (0, false), (3092, false), (0, false)],
   [(0, false), (0, false), (3100, true), (0, false)],
   [(0, false), (0, false), (1922, true), (0, false), (6100, false), (0, false), (3137, false), (0, false)],
   [(0, false), (0, false), (1794, true), (0, false), (1538, true), (0, false), (1538, true), (0, false), (1666, false), (0, false), (1666, false), (0, false), (0, false), (0, false), (1794, true), (0, false)],
   [(0, false), (0, false), (1794, false), (0, false), (1538, true), (0, false), (0, false), (0, false), (1666, true), (0, false), (1666, true), (0, false), (1538, true), (0, false), (1666, true), (0, false)],
   [(0, false), (0, false), (1794, false), (0, false), (5140, true), (0, false), (3265, true), (0, false), (1538, false), (0, false), (1538, false), (0, false), (3521, true), (0, false), (3265, true), (0, false), (1666, false), (0, false), (0, false), (0, false), (3393, true), (0, false), (5140, true), (0, false), (1538, false), (0, false), (1538, false), (0, false), (3393, true), (0, false), (3521, true), (0, false)],
   [(0, false), (0, false), (4116, true), (0, false), (5140, false), (0, false), (5076, true), (0, false), (6100, false), (0, false), (4116, true), (0, false), (5140, false), (0, false), (6164, true), (0, false)],
   [(0, false), (0, false), (4116, true), (0, false), (5140, true), (0, false), (4116, true), (0, false), (6100, true), (0, false), (5076, true), (0, false), (5140, true), (0, false), (5140, true), (0, false)],
   [(0, false), (0, false), (3092, true), (0, false)],
   [(0, false), (0, false), (3084, true), (0, false)]]

def T2 : List ((ℕ × ℕ) × (ℕ × Bool × Bool)) := [((7, 8), (1666, false, true)), ((7, 9), (1538, true, false)), ((8, 7), (1666, true, false)), ((8, 9), (1538, true, false)), ((9, 7), (1538, false, true)), ((9, 8), (1538, false, true))]

def Amin : List ℕ := [3072, 3076, 3075, 3100, 3073, 1922, 3074, 1794, 7188, 3092, 4116, 3084, 5140, 1538, 6100, 1666]

def lit (i : ℕ) : ℕ := (clL.getD (i / 3) []).getD (i % 3) 0
def vr (i : ℕ) : ℕ := lit i / 2
def sg (i : ℕ) : ℕ := lit i % 2
def Ox (x : ℕ) : List ℕ := (List.range 48).filter (fun i => vr i == x)
def rep (x : ℕ) : ℕ := (Ox x).getD 0 0
def labOf (x : ℕ) (l : List Bool) (i : ℕ) : Bool :=
  (vr i == x) && ((((Ox x).zip l).lookup i).getD false)
def bl : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bl n).flatMap (fun t => [false :: t, true :: t])
def idx (l : List Bool) : ℕ := l.foldr (fun b n => 2 * n + (if b then 1 else 0)) 0
def naeB (val : ℕ → Bool) : Bool :=
  (List.range 16).all (fun d => !(val (3 * d) == val (3 * d + 1) && val (3 * d + 1) == val (3 * d + 2)))
def val1 (x : ℕ) (l : List Bool) (A : ℕ) (b : Bool) (i : ℕ) : Bool :=
  (if labOf x l i then b else A.testBit (vr i)) != (sg i == 1)
def val2 (x : ℕ) (l : List Bool) (y : ℕ) (l' : List Bool) (A : ℕ) (bu bw : Bool) (i : ℕ) : Bool :=
  (if labOf x l i then bu else if labOf y l' i then bw else A.testBit (vr i)) != (sg i == 1)
def w1 (x : ℕ) (l : List Bool) : ℕ × Bool := (T1.getD x []).getD (idx l) (0, false)
def sat1 (x : ℕ) (l : List Bool) : Bool := naeB (val1 x l (w1 x l).1 (w1 x l).2)
def isU (x : ℕ) (l : List Bool) : Bool :=
  (x == 7 && l == [false, false, true, true]) || (x == 8 && l == [false, true, true, false]) ||
  (x == 9 && l == [false, true, false, false, true])
def w2 (x : ℕ) (l : List Bool) (y : ℕ) (l' : List Bool) : ℕ × Bool × Bool :=
  if isU y l' then (T2.lookup (x, y)).getD (0, false, false)
  else ((w1 y l').1, (w1 y l').1.testBit x, (w1 y l').2)
def sat2 (x : ℕ) (l : List Bool) (y : ℕ) (l' : List Bool) : Bool :=
  naeB (val2 x l y l' (w2 x l y l').1 (w2 x l y l').2.1 (w2 x l y l').2.2)

theorem fin1 : ∀ x < 14, ∀ l ∈ bl (Ox x).length, labOf x l (rep x) = false →
    (List.range 48).any (labOf x l) = true → (sat1 x l = true ∨ isU x l = true) := by
  decide +kernel

theorem fin2 : ∀ x < 14, ∀ l ∈ bl (Ox x).length, isU x l = true →
    ∀ y < 14, ∀ l' ∈ bl (Ox y).length, labOf y l' (rep y) = false →
    (List.range 48).any (labOf y l') = true →
    (List.range 48).all (fun i => !(labOf x l i && labOf y l' i)) = true → sat2 x l y l' = true := by
  decide +kernel

def naeAt (A e : ℕ) : Bool :=
  let v := fun i => A.testBit (vr i) != (sg i == 1)
  !(v (3 * e) == v (3 * e + 1) && v (3 * e + 1) == v (3 * e + 2))

theorem fmin : ∀ d < 16, ∀ e < 16, e ≠ d → naeAt (Amin.getD d 0) e = true := by decide +kernel
theorem flen : ∀ d < 16, (clL.getD d []).length = 3 := by decide +kernel
theorem fdist : ∀ d1 < 16, ∀ d2 < 16, clL.getD d1 [] = clL.getD d2 [] → d1 = d2 := by decide +kernel
theorem fvr : ∀ i < 48, vr i < 14 := by decide +kernel
theorem frep : ∀ x < 14, rep x < 48 ∧ vr (rep x) = x := by decide +kernel

theorem lit_eq (d p : ℕ) (hp : p < 3) : lit (3 * d + p) = (clL.getD d []).getD p 0 := by
  unfold lit
  congr 2 <;> omega

theorem lookup_zip_map (φ : ℕ → Bool) : ∀ (L : List ℕ) (i : ℕ), i ∈ L →
    (L.zip (L.map φ)).lookup i = some (φ i)
  | [], i, h => by simp at h
  | a :: L, i, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup]
    by_cases hia : i = a
    · subst hia; simp
    · have : (i == a) = false := by simpa using hia
      rw [this]
      exact lookup_zip_map φ L i (by simpa [hia] using h)

theorem mem_bl : ∀ (l : List Bool) (n : ℕ), l.length = n → l ∈ bl n
  | [], n, h => by subst h; exact List.mem_singleton_self _
  | b :: t, n, h => by
    subst h
    show b :: t ∈ bl (t.length + 1)
    simp only [bl, List.mem_flatMap]
    refine ⟨t, mem_bl t _ rfl, ?_⟩
    cases b <;> simp

theorem lab_spec (G : ℕ → ℕ) (u x : ℕ) (hux : ∀ i < 48, G i = u → vr i = x) :
    ∀ i < 48, (labOf x ((Ox x).map (fun i => decide (G i = u))) i = true ↔ G i = u) := by
  intro i hi
  unfold labOf
  by_cases hv : vr i = x
  · have hm : i ∈ Ox x := by simp [Ox, hv, hi]
    rw [lookup_zip_map _ _ _ hm]
    simp [hv]
  · have : (vr i == x) = false := by simpa using hv
    rw [this]
    simp only [Bool.false_and, Bool.false_eq_true, false_iff]
    exact fun h => hv (hux i hi h)

theorem naeB_congr (f g : ℕ → Bool) (h : ∀ i < 48, f i = g i) : naeB f = naeB g := by
  unfold naeB
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  simp only [List.mem_range]
  constructor
  · intro H d hd
    rw [← h (3 * d) (by omega), ← h (3 * d + 1) (by omega), ← h (3 * d + 2) (by omega)]
    exact H d hd
  · intro H d hd
    rw [h (3 * d) (by omega), h (3 * d + 1) (by omega), h (3 * d + 2) (by omega)]
    exact H d hd

theorem core (G F : ℕ → ℕ) (hF : ∀ i < 48, F (G i) = vr i) (hS : ∀ v < 16, ∃ i < 48, G i = v) :
    ∃ W : ℕ → Bool, naeB (fun i => W (G i) != (sg i == 1)) = true := by
  classical
  set R := (Finset.range 14).image (fun x => G (rep x)) with hR
  have hRc : R.card ≤ 14 := by
    calc R.card ≤ (Finset.range 14).card := Finset.card_image_le
      _ = 14 := by simp
  have hT : 1 < (Finset.range 16 \ R).card := by
    have := Finset.le_card_sdiff R (Finset.range 16)
    simp only [Finset.card_range] at this
    omega
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.1 hT
  simp only [Finset.mem_sdiff, Finset.mem_range, hR, Finset.mem_image, not_exists, not_and] at hu hw

  obtain ⟨iu, hiu, hGu⟩ := hS u hu.1
  obtain ⟨x, hx⟩ : ∃ x, x = vr iu := ⟨_, rfl⟩
  have hx14 : x < 14 := hx ▸ fvr iu hiu
  have hux : ∀ i < 48, G i = u → vr i = x := by
    intro i hi h; rw [← hF i hi, h, ← hGu, hF iu hiu, hx]
  obtain ⟨l, hl⟩ : ∃ l, l = (Ox x).map (fun i => decide (G i = u)) := ⟨_, rfl⟩
  have hls : ∀ i < 48, (labOf x l i = true ↔ G i = u) := by rw [hl]; exact lab_spec G u x hux
  have hlb : l ∈ bl (Ox x).length := mem_bl l _ (by simp [hl])
  have hlr : labOf x l (rep x) = false := by
    rcases frep x hx14 with ⟨h1, _⟩
    have := hls (rep x) h1
    cases h : labOf x l (rep x)
    · rfl
    · exact absurd (this.1 h) (hu.2 x hx14)
  have hla : (List.range 48).any (labOf x l) = true := by
    rw [List.any_eq_true]; exact ⟨iu, List.mem_range.2 hiu, (hls iu hiu).2 hGu⟩
  rcases fin1 x hx14 l hlb hlr hla with h1 | hU
  · refine ⟨fun v => if v = u then (w1 x l).2 else (w1 x l).1.testBit (F v), ?_⟩
    rw [← h1]; unfold sat1
    apply naeB_congr
    intro i hi
    unfold val1
    by_cases hg : G i = u
    · have : labOf x l i = true := (hls i hi).2 hg
      simp [hg, this]
    · have : labOf x l i = false := by
        cases h : labOf x l i
        · rfl
        · exact absurd ((hls i hi).1 h) hg
      simp [hg, this, hF i hi]
  · obtain ⟨iw, hiw, hGw⟩ := hS w hw.1
    obtain ⟨y, hy⟩ : ∃ y, y = vr iw := ⟨_, rfl⟩
    have hy14 : y < 14 := hy ▸ fvr iw hiw
    have hwy : ∀ i < 48, G i = w → vr i = y := by
      intro i hi h; rw [← hF i hi, h, ← hGw, hF iw hiw, hy]
    obtain ⟨l', hl'⟩ : ∃ l', l' = (Ox y).map (fun i => decide (G i = w)) := ⟨_, rfl⟩
    have hls' : ∀ i < 48, (labOf y l' i = true ↔ G i = w) := by rw [hl']; exact lab_spec G w y hwy
    have hlb' : l' ∈ bl (Ox y).length := mem_bl l' _ (by simp [hl'])
    have hlr' : labOf y l' (rep y) = false := by
      rcases frep y hy14 with ⟨h1, _⟩
      have := hls' (rep y) h1
      cases h : labOf y l' (rep y)
      · rfl
      · exact absurd (this.1 h) (hw.2 y hy14)
    have hla' : (List.range 48).any (labOf y l') = true := by
      rw [List.any_eq_true]; exact ⟨iw, List.mem_range.2 hiw, (hls' iw hiw).2 hGw⟩
    have hdis : (List.range 48).all (fun i => !(labOf x l i && labOf y l' i)) = true := by
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      cases h1 : labOf x l i
      · simp
      · cases h2 : labOf y l' i
        · simp
        · exact absurd (((hls i hi).1 h1).symm.trans ((hls' i hi).1 h2)) huw
    have h2 := fin2 x hx14 l hlb hU y hy14 l' hlb' hlr' hla' hdis
    refine ⟨fun v => if v = u then (w2 x l y l').2.1 else if v = w then (w2 x l y l').2.2
      else (w2 x l y l').1.testBit (F v), ?_⟩
    rw [← h2]; unfold sat2
    apply naeB_congr
    intro i hi
    unfold val2
    have e1 : labOf x l i = decide (G i = u) := by
      rw [Bool.eq_iff_iff, hls i hi]; simp
    have e2 : labOf y l' i = decide (G i = w) := by
      rw [Bool.eq_iff_iff, hls' i hi]; simp
    rw [e1, e2]
    by_cases hg : G i = u
    · simp [hg]
    · by_cases hg' : G i = w
      · simp [hg, hg']
      · simp [hg, hg', hF i hi]

theorem three (V : ℕ → Bool) (h : (!(V 0 == V 1 && V 1 == V 2)) = true) :
    ∃ p < 3, ∃ q < 3, V p ≠ V q := by
  by_cases h01 : V 0 = V 1
  · refine ⟨1, by norm_num, 2, by norm_num, ?_⟩
    intro h12; simp [h01, h12] at h
  · exact ⟨0, by norm_num, 1, by norm_num, h01⟩

theorem map_getD' (L : List ℕ) (g : ℕ → ℕ) (p : ℕ) (hp : p < L.length) :
    (L.map g).getD p 0 = g (L.getD p 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]

theorem imgval (f : ℕ → ℕ) (Z : ℕ → Bool) (l0 : ℕ) :
    ((Z (l0 / 2) != (f (l0 / 2) % 2 == 1)) != (l0 % 2 == 1)) =
      (Z (l0 / 2) != ((2 * (f (l0 / 2) / 2) + (f (l0 / 2) % 2 + l0 % 2) % 2) % 2 == 1)) := by
  rcases Nat.mod_two_eq_zero_or_one (f (l0 / 2)) with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one l0 with h2 | h2 <;>
  · have key : (2 * (f (l0 / 2) / 2) + (f (l0 / 2) % 2 + l0 % 2) % 2) % 2 =
        (f (l0 / 2) % 2 + l0 % 2) % 2 := by omega
    rw [key, h1, h2]; cases Z (l0 / 2) <;> decide

end PEqualNP.Outside.L_lib_27743

open PEqualNP.Outside.L_lib_27743 in
theorem PEqualNP.Outside.L_lib_27743 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [5, 6, 8], [1, 3, 10], [11, 6, 8], [1, 2, 12], [13, 14, 16], [0, 3, 18], [19, 14, 17], [20, 22, 24], [25, 7, 8], [20, 22, 26], [27, 6, 9], [21, 22, 18], [19, 14, 16], [20, 23, 12], [18, 14, 17]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 16) := by
  intro h
  have h1 := h clL rfl
  dsimp only at h1
  obtain ⟨Cp, f, ⟨⟨hsq1, hsq2⟩, hbad, -, honto⟩, hlen⟩ := h1
  have hCl : clL.length = 16 := rfl

  have hval : ∀ (Z : ℕ → Bool) (c e : ℕ), c < Cp.length → e < 16 →
      List.map (fun l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2) (Cp.getD c []) = clL.getD e [] →
      (Cp.getD c []).length = 3 ∧ ∀ p < 3,
        ((Z ((Cp.getD c []).getD p 0 / 2) != (f ((Cp.getD c []).getD p 0 / 2) % 2 == 1)) !=
          ((Cp.getD c []).getD p 0 % 2 == 1)) = (Z ((Cp.getD c []).getD p 0 / 2) != (sg (3 * e + p) == 1)) ∧
        f ((Cp.getD c []).getD p 0 / 2) / 2 = vr (3 * e + p) := by
    intro Z c e hc he hm
    have hl : (Cp.getD c []).length = 3 := by
      rw [← flen e he, ← hm, List.length_map]
    refine ⟨hl, fun p hp => ?_⟩
    have hlit : lit (3 * e + p) = 2 * (f ((Cp.getD c []).getD p 0 / 2) / 2) +
        (f ((Cp.getD c []).getD p 0 / 2) % 2 + (Cp.getD c []).getD p 0 % 2) % 2 := by
      rw [lit_eq e p hp, ← hm, map_getD' _ _ _ (by omega)]
    refine ⟨?_, ?_⟩
    · rw [imgval, sg, hlit]
    · rw [vr, hlit]; omega

  have cover : ∀ d < 16, ∃ c < Cp.length,
      List.map (fun l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2) (Cp.getD c []) = clL.getD d [] := by
    intro d hd
    by_contra hno
    push_neg at hno
    apply hbad
    refine ⟨fun v => (Amin.getD d 0).testBit (f v / 2) != (f v % 2 == 1), ?_⟩
    intro c hc
    obtain ⟨e, he, hm⟩ := honto c hc
    rw [hCl] at he
    have hed : e ≠ d := by rintro rfl; exact hno c hc hm
    obtain ⟨hl, hv⟩ := hval (fun v => (Amin.getD d 0).testBit (f v / 2)) c e hc he hm
    rw [hl]
    apply three (fun p => ((Amin.getD d 0).testBit (f ((Cp.getD c []).getD p 0 / 2) / 2) !=
      (f ((Cp.getD c []).getD p 0 / 2) % 2 == 1)) != ((Cp.getD c []).getD p 0 % 2 == 1))
    have := fmin d hd e he hed
    unfold naeAt at this
    simp only at this
    rw [(hv 0 (by norm_num)).1, (hv 1 (by norm_num)).1, (hv 2 (by norm_num)).1,
      (hv 0 (by norm_num)).2, (hv 1 (by norm_num)).2, (hv 2 (by norm_num)).2]
    simpa using this
  have cover' : ∀ d, ∃ c, d < 16 → c < Cp.length ∧
      List.map (fun l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2) (Cp.getD c []) = clL.getD d [] := by
    intro d
    by_cases hd : d < 16
    · obtain ⟨c, hc, hm⟩ := cover d hd; exact ⟨c, fun _ => ⟨hc, hm⟩⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose cc hcc using cover'
  have hinj : Set.InjOn cc (Finset.range 16 : Set ℕ) := by
    intro d1 h1 d2 h2 heq
    simp only [Finset.coe_range, Set.mem_Iio] at h1 h2
    apply fdist d1 h1 d2 h2
    rw [← (hcc d1 h1).2, ← (hcc d2 h2).2, heq]
  have hsub : (Finset.range 16).image cc ⊆ Finset.range Cp.length := by
    intro c hc
    simp only [Finset.mem_image, Finset.mem_range] at hc ⊢
    obtain ⟨d, hd, rfl⟩ := hc
    exact (hcc d hd).1
  have hcard : ((Finset.range 16).image cc).card = 16 := by
    rw [Finset.card_image_of_injOn hinj]; simp
  have hn : Cp.length = 16 := by
    have := Finset.card_le_card hsub
    simp only [hcard, Finset.card_range] at this
    omega
  have hsurj : ∀ c < Cp.length, ∃ d < 16, cc d = c := by
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range, hn])
    intro c hc
    have : c ∈ (Finset.range 16).image cc := by rw [heq]; simpa using hc
    simpa using this

  set G : ℕ → ℕ := fun i => (Cp.getD (cc (i / 3)) []).getD (i % 3) 0 / 2 with hG
  have hF : ∀ i < 48, (fun v => f v / 2) (G i) = vr i := by
    intro i hi
    have hd : i / 3 < 16 := by omega
    have := ((hval (fun _ => false) (cc (i / 3)) (i / 3) (hcc _ hd).1 hd (hcc _ hd).2).2 (i % 3)
      (Nat.mod_lt _ (by norm_num))).2
    have hi3 : 3 * (i / 3) + i % 3 = i := by omega
    rw [hi3] at this
    simpa [hG] using this
  have hS : ∀ v < 16, ∃ i < 48, G i = v := by
    intro v hv
    obtain ⟨c, hc, p, hp, hpv⟩ := hsq2 v (by omega)
    obtain ⟨d, hd, rfl⟩ := hsurj c hc
    have hl := (hval (fun _ => false) (cc d) d (hcc d hd).1 hd (hcc d hd).2).1
    rw [hl] at hp
    refine ⟨3 * d + p, by omega, ?_⟩
    have e1 : (3 * d + p) / 3 = d := by omega
    have e2 : (3 * d + p) % 3 = p := by omega
    simp only [hG, e1, e2]
    exact hpv
  obtain ⟨W, hW⟩ := core G (fun v => f v / 2) hF hS
  apply hbad
  refine ⟨fun v => W v != (f v % 2 == 1), ?_⟩
  intro c hc
  obtain ⟨d, hd, rfl⟩ := hsurj c hc
  obtain ⟨hl, hv⟩ := hval W (cc d) d (hcc d hd).1 hd (hcc d hd).2
  rw [hl]
  apply three (fun p => (W ((Cp.getD (cc d) []).getD p 0 / 2) !=
      (f ((Cp.getD (cc d) []).getD p 0 / 2) % 2 == 1)) != ((Cp.getD (cc d) []).getD p 0 % 2 == 1))
  unfold naeB at hW
  rw [List.all_eq_true] at hW
  have := hW d (List.mem_range.2 hd)
  have g0 : G (3 * d) = (Cp.getD (cc d) []).getD 0 0 / 2 := by
    show (Cp.getD (cc ((3 * d) / 3)) []).getD ((3 * d) % 3) 0 / 2 = _
    rw [show (3 * d) / 3 = d by omega, show (3 * d) % 3 = 0 by omega]
  have g1 : G (3 * d + 1) = (Cp.getD (cc d) []).getD 1 0 / 2 := by
    show (Cp.getD (cc ((3 * d + 1) / 3)) []).getD ((3 * d + 1) % 3) 0 / 2 = _
    rw [show (3 * d + 1) / 3 = d by omega, show (3 * d + 1) % 3 = 1 by omega]
  have g2 : G (3 * d + 2) = (Cp.getD (cc d) []).getD 2 0 / 2 := by
    show (Cp.getD (cc ((3 * d + 2) / 3)) []).getD ((3 * d + 2) % 3) 0 / 2 = _
    rw [show (3 * d + 2) / 3 = d by omega, show (3 * d + 2) % 3 = 2 by omega]
  simp only at this
  rw [g0, g1, g2] at this
  try simp only
  rw [(hv 0 (by norm_num)).1, (hv 1 (by norm_num)).1, (hv 2 (by norm_num)).1]
  simpa using this
