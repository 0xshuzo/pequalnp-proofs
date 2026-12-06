import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_287

/-- The ten triangles on five towns, as road masks. -/
def triangles : List ℕ := [7, 25, 42, 52, 193, 322, 388, 584, 656, 800]

/-- The five stars. -/
def stars : List ℕ := [75, 149, 294, 568, 960]

/-- Number of open roads. -/
def weight (g : ℕ) : ℕ := ((List.range 10).filter g.testBit).length

/-- Some triangle is open. -/
def triangle (g : ℕ) : Bool := triangles.any (fun t => g &&& t == t)

/-- Every test of the list passes. -/
def flags (a : List ℕ) (g : ℕ) : Bool := a.all (fun c => c &&& g != 0)

/-- The tests are right on every map of the layer. -/
def correct (s : Bool) (k : ℕ) (c : Fin k → ℕ) : Prop :=
  ∀ g : ℕ, (g < 1024 ∧ (s = true → weight g = 5)) → ((∀ i, c i &&& g ≠ 0) ↔ triangle g = true)

/-- Twenty two tests, right on the five-road layer. -/
def a22 : List ℕ := [116, 170, 225, 236, 242, 281, 338, 348, 369, 396, 410, 425, 519, 588, 598, 613, 654, 658, 675, 781, 787, 801]

/-- Twenty seven tests, right on every map. -/
def a27 : List ℕ := [63, 116, 170, 225, 236, 242, 281, 338, 348, 369, 396, 410, 425, 455, 519, 588, 598, 613, 654, 658, 675, 729, 781, 787, 801, 874, 948]

/-- Twenty two triangle-free five-road maps, no two inside one triangle-free map. -/
def H22 : List ℕ := [94, 109, 115, 173, 179, 230, 236, 242, 248, 286, 341, 348, 369, 395, 410, 425, 598, 613, 654, 675, 781, 787]

/-- The twenty seven maximal triangle-free maps. -/
def H27 : List ℕ := [75, 149, 222, 236, 242, 294, 348, 365, 369, 410, 425, 435, 504, 568, 598, 613, 627, 654, 675, 685, 742, 781, 787, 798, 853, 907, 960]

/-- For two distinct maps of `H22`, a five-road map with a triangle inside their union. -/
def G22 : List (List ℕ) :=
  [[0, 31, 31, 31, 31, 62, 62, 62, 62, 334, 31, 334, 31, 31, 334, 31, 590, 31, 590, 31, 31, 31],
    [31, 0, 31, 205, 31, 47, 205, 31, 61, 31, 61, 61, 61, 47, 31, 205, 31, 589, 47, 47, 589, 31],
    [31, 31, 0, 31, 211, 55, 31, 211, 59, 31, 55, 31, 339, 59, 59, 59, 55, 55, 31, 211, 31, 339],
    [31, 205, 31, 0, 31, 47, 205, 31, 61, 31, 61, 61, 61, 47, 31, 397, 31, 205, 47, 47, 397, 31],
    [31, 31, 211, 31, 0, 55, 31, 211, 59, 31, 55, 31, 211, 59, 59, 59, 55, 55, 31, 659, 31, 659],
    [62, 47, 55, 47, 55, 0, 110, 118, 62, 62, 55, 62, 55, 47, 62, 47, 118, 103, 110, 103, 47, 55],
    [62, 205, 31, 205, 31, 110, 0, 62, 124, 62, 61, 124, 61, 47, 62, 205, 62, 205, 110, 47, 205, 31],
    [62, 31, 211, 31, 211, 118, 62, 0, 122, 62, 55, 62, 211, 59, 122, 59, 118, 55, 62, 211, 31, 211],
    [62, 61, 59, 61, 59, 62, 124, 122, 0, 62, 61, 124, 121, 59, 122, 121, 62, 61, 62, 59, 61, 59],
    [334, 31, 31, 31, 31, 62, 62, 62, 62, 0, 31, 334, 31, 31, 398, 31, 334, 31, 398, 31, 31, 31],
    [31, 61, 55, 61, 55, 55, 61, 55, 61, 31, 0, 93, 117, 31, 31, 61, 87, 117, 31, 55, 93, 87],
    [334, 61, 31, 61, 31, 62, 124, 62, 124, 334, 93, 0, 61, 31, 334, 61, 334, 61, 334, 31, 93, 31],
    [31, 61, 339, 61, 211, 55, 61, 211, 121, 31, 117, 61, 0, 59, 59, 121, 55, 117, 31, 211, 61, 339],
    [31, 47, 59, 47, 59, 47, 47, 59, 59, 31, 31, 31, 59, 0, 155, 171, 31, 47, 143, 171, 143, 155],
    [334, 31, 59, 31, 59, 62, 62, 122, 122, 398, 31, 334, 59, 155, 0, 59, 334, 31, 398, 59, 31, 155],
    [31, 205, 59, 397, 59, 47, 205, 59, 121, 31, 61, 61, 121, 171, 59, 0, 31, 205, 47, 171, 397, 59],
    [590, 31, 55, 31, 55, 118, 62, 118, 62, 334, 87, 334, 55, 31, 334, 31, 0, 55, 590, 55, 31, 87],
    [31, 589, 55, 205, 55, 103, 205, 55, 61, 31, 117, 61, 117, 47, 31, 205, 55, 0, 47, 103, 589, 55],
    [590, 47, 31, 47, 31, 110, 110, 62, 62, 398, 31, 334, 31, 143, 398, 47, 590, 47, 0, 47, 143, 31],
    [31, 47, 211, 47, 659, 103, 47, 211, 59, 31, 55, 31, 211, 171, 59, 171, 55, 103, 47, 0, 47, 659],
    [31, 589, 31, 397, 31, 47, 205, 31, 61, 31, 93, 93, 61, 143, 31, 397, 31, 589, 143, 47, 0, 31],
    [31, 31, 339, 31, 659, 55, 31, 211, 59, 31, 87, 31, 339, 155, 155, 59, 87, 55, 31, 659, 31, 0]]

/-- Pick an entry of a table. -/
def ent (T : List (List ℕ)) (i j : ℕ) : ℕ := (T.getD i []).getD j 0

theorem flags_iff (a : List ℕ) (g : ℕ) :
    (∀ i : Fin a.length, a.get i &&& g ≠ 0) ↔ flags a g = true := by
  unfold flags
  rw [List.all_eq_true]
  constructor
  · intro h c hc
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hc
    simpa using h i
  · intro h i
    have h' := h (a.get i) (List.mem_iff_get.2 ⟨i, rfl⟩)
    simpa using h'

theorem and_zero_of_sub (x h1 h2 g : ℕ) (e1 : x &&& h1 = 0) (e2 : x &&& h2 = 0)
    (hs : g &&& (h1 ||| h2) = g) : x &&& g = 0 := by
  apply Nat.eq_of_testBit_eq
  intro n
  have t1 := congrArg (fun y => y.testBit n) e1
  have t2 := congrArg (fun y => y.testBit n) e2
  have t3 := congrArg (fun y => y.testBit n) hs
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at t1 t2 t3 ⊢
  cases hx : x.testBit n <;> cases hg : g.testBit n <;> cases ha : h1.testBit n <;>
    cases hb : h2.testBit n <;> simp_all

/-- The fooling-set count: special maps that must be refused, pairwise forced into different tests. -/
theorem fool (k n : ℕ) (c : Fin k → ℕ) (H : Fin n → ℕ) (G : Fin n → Fin n → ℕ)
    (hH : ∀ j, ∃ i, c i &&& H j = 0)
    (hG : ∀ j1 j2, j1 ≠ j2 → ∀ i, c i &&& G j1 j2 ≠ 0)
    (hs : ∀ j1 j2, j1 ≠ j2 → G j1 j2 &&& (H j1 ||| H j2) = G j1 j2) : n ≤ k := by
  classical
  let f : Fin n → Fin k := fun j => Classical.choose (hH j)
  have hf : Function.Injective f := by
    intro j1 j2 he
    by_contra hne
    have e1 : c (f j1) &&& H j1 = 0 := Classical.choose_spec (hH j1)
    have e2 : c (f j1) &&& H j2 = 0 := by rw [he]; exact Classical.choose_spec (hH j2)
    exact hG j1 j2 hne (f j1) (and_zero_of_sub _ _ _ _ e1 e2 (hs j1 j2 hne))
  simpa using Fintype.card_le_of_injective f hf

theorem up22_key : ∀ g : Fin 1024, weight g.val = 5 → flags a22 g.val = triangle g.val := by
  decide +kernel

theorem up27_key : ∀ g : Fin 1024, flags a27 g.val = triangle g.val := by
  decide +kernel

theorem up22 : correct true a22.length a22.get := by
  intro g ⟨hg, hw⟩
  rw [flags_iff, up22_key ⟨g, hg⟩ (hw rfl)]

theorem up27 : correct false a27.length a27.get := by
  intro g ⟨hg, _⟩
  rw [flags_iff, up27_key ⟨g, hg⟩]

theorem filt22 : (List.range 1024).filter (fun g => flags a22 g != triangle g) = stars := by
  decide +kernel

theorem H22_facts : ∀ j : Fin 22, H22.getD j.val 0 < 1024 ∧ weight (H22.getD j.val 0) = 5 ∧
    triangle (H22.getD j.val 0) = false := by
  decide +kernel

theorem G22_facts : ∀ j1 j2 : Fin 22, j1 ≠ j2 →
    ent G22 j1.val j2.val < 1024 ∧ weight (ent G22 j1.val j2.val) = 5 ∧
      triangle (ent G22 j1.val j2.val) = true ∧
      ent G22 j1.val j2.val &&& (H22.getD j1.val 0 ||| H22.getD j2.val 0) = ent G22 j1.val j2.val := by
  decide +kernel

theorem H27_facts : ∀ j : Fin 27, H27.getD j.val 0 < 1024 ∧ triangle (H27.getD j.val 0) = false := by
  decide +kernel

theorem G27_facts : ∀ j1 j2 : Fin 27, j1 ≠ j2 →
    (H27.getD j1.val 0 ||| H27.getD j2.val 0) < 1024 ∧
      triangle (H27.getD j1.val 0 ||| H27.getD j2.val 0) = true := by
  decide +kernel

theorem lb22 (k : ℕ) (c : Fin k → ℕ) (hc : correct true k c) : 22 ≤ k := by
  refine fool k 22 c (fun j => H22.getD j.val 0) (fun j1 j2 => ent G22 j1.val j2.val) ?_ ?_ ?_
  · intro j
    obtain ⟨h1, h2, h3⟩ := H22_facts j
    have hn : ¬ ∀ i, c i &&& H22.getD j.val 0 ≠ 0 := by
      rw [hc _ ⟨h1, fun _ => h2⟩, h3]
      simp
    obtain ⟨i, hi⟩ := not_forall.1 hn
    exact ⟨i, not_not.1 hi⟩
  · intro j1 j2 hne
    obtain ⟨h1, h2, h3, _⟩ := G22_facts j1 j2 hne
    exact (hc _ ⟨h1, fun _ => h2⟩).2 h3
  · intro j1 j2 hne
    exact (G22_facts j1 j2 hne).2.2.2

theorem lb27 (k : ℕ) (c : Fin k → ℕ) (hc : correct false k c) : 27 ≤ k := by
  refine fool k 27 c (fun j => H27.getD j.val 0)
    (fun j1 j2 => H27.getD j1.val 0 ||| H27.getD j2.val 0) ?_ ?_ ?_
  · intro j
    obtain ⟨h1, h3⟩ := H27_facts j
    have hn : ¬ ∀ i, c i &&& H27.getD j.val 0 ≠ 0 := by
      rw [hc _ ⟨h1, fun h => absurd h (by decide)⟩, h3]
      simp
    obtain ⟨i, hi⟩ := not_forall.1 hn
    exact ⟨i, not_not.1 hi⟩
  · intro j1 j2 hne
    obtain ⟨h1, h3⟩ := G27_facts j1 j2 hne
    exact (hc _ ⟨h1, fun h => absurd h (by decide)⟩).2 h3
  · intro j1 j2 _
    apply Nat.eq_of_testBit_eq
    intro n
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases (H27.getD j1.val 0).testBit n <;> cases (H27.getD j2.val 0).testBit n <;> rfl

end PEqualNP.Outside.L_clb_287

theorem PEqualNP.Outside.L_clb_287 :
    let triangles : List ℕ := [7,25,42,52,193,322,388,584,656,800]
    let stars : List ℕ := [75,149,294,568,960]
    let weight := fun (g : ℕ) => ((List.range 10).filter g.testBit).length
    let triangle := fun (g : ℕ) => triangles.any (fun t => g &&& t == t)
    let flags := fun (a : List ℕ) (g : ℕ) => a.all (fun c => c &&& g != 0)
    let correct := fun (s : Bool) (k : ℕ) (c : Fin k → ℕ) =>
      ∀ g : ℕ, (g < 1024 ∧ (s = true → weight g = 5)) →
        ((∀ i, c i &&& g ≠ 0) ↔ triangle g = true)
    (∃ a : List ℕ, a.length = 22 ∧ correct true a.length a.get ∧
      (List.range 1024).filter (fun g => flags a g != triangle g) = stars) ∧
    (∀ (k : ℕ) (c : Fin k → ℕ), correct true k c → 22 ≤ k) ∧
    (∃ a : List ℕ, a.length = 27 ∧ correct false a.length a.get) ∧
    (∀ (k : ℕ) (c : Fin k → ℕ), correct false k c → 27 ≤ k) := by
  intro triangles stars weight triangle flags correct
  exact ⟨⟨PEqualNP.Outside.L_clb_287.a22, rfl, PEqualNP.Outside.L_clb_287.up22,
      PEqualNP.Outside.L_clb_287.filt22⟩,
    PEqualNP.Outside.L_clb_287.lb22,
    ⟨PEqualNP.Outside.L_clb_287.a27, rfl, PEqualNP.Outside.L_clb_287.up27⟩,
    PEqualNP.Outside.L_clb_287.lb27⟩
