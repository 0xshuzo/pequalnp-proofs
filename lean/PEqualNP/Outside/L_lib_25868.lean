import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_25868_aux

private abbrev Edge := ℕ × ℕ × ℕ

private def edges : List Edge :=
  [(0, 1, 2), (3, 4, 0), (2, 5, 3), (6, 7, 3), (8, 0, 7),
   (9, 0, 10), (7, 11, 12), (10, 2, 13), (12, 13, 6), (8, 9, 11),
   (6, 1, 10), (7, 5, 4), (14, 15, 0), (15, 16, 17), (18, 2, 19),
   (14, 19, 17), (17, 1, 18), (14, 16, 1), (15, 3, 1), (20, 2, 21),
   (22, 20, 23), (24, 25, 23), (26, 27, 2), (22, 26, 25), (0, 27, 25),
   (22, 0, 24), (28, 29, 20), (30, 31, 28), (23, 30, 0), (23, 31, 29),
   (23, 21, 28), (32, 33, 2), (34, 32, 35), (36, 35, 37), (34, 0, 36),
   (34, 20, 37), (0, 33, 35), (32, 0, 20)]

private def labels : List ℕ :=
  [9, 13, 6, 5, 15, 14, 3, 4, 0, 10, 1, 11, 2, 7, 2, 8, 12, 3, 1,
   7, 1, 7, 0, 2, 4, 11, 10, 16, 3, 13, 8, 12, 10, 16, 0, 11, 4, 2]

private def masks : List ℕ :=
  [220812121456, 220811797154, 220811797138, 220811801394, 220811799154,
   220811798898, 220811797362, 220811793266, 220811801458, 220811799410,
   220811793778, 220811797170, 220811834154, 220811785002, 220811391786,
   220811916074, 220811653930, 220811850538, 220811801386, 106354234196,
   105374864212, 105286783828, 105454555988, 105387447124, 105320338260,
   105270006612, 105009959764, 106620572500, 105546830676, 104473088852,
   106352137044, 220811547476, 57602790228, 246581351252, 177861874516,
   109142397780, 212221612884, 164976972628]

private def base : List (List ℕ) :=
  [[0, 2, 4], [6, 8, 10], [2, 12, 14], [4, 16, 18], [0, 20, 22],
   [4, 24, 26], [0, 18, 8], [4, 14, 6], [16, 10, 26], [12, 28, 10],
   [16, 24, 6], [8, 28, 30], [6, 26, 2], [8, 22, 4], [10, 30, 18],
   [20, 18, 2], [20, 32, 12], [18, 26, 12], [18, 32, 22]]

private def edgeAt (es : List Edge) (i : ℕ) : Edge :=
  es.getD i (0, 0, 0)

private def encode (e : Edge) : List ℕ :=
  [2 * e.1, 2 * e.2.1, 2 * e.2.2]

private def cp : List (List ℕ) :=
  edges.map encode

private def project (v : ℕ) : ℕ :=
  2 * labels.getD v 0

private def assignment (c v : ℕ) : Bool :=
  (masks.getD c 0).testBit v

private def mixed (A : ℕ → Bool) (e : Edge) : Prop :=
  A e.1 ≠ A e.2.1 ∨ A e.1 ≠ A e.2.2

private instance (A : ℕ → Bool) (e : Edge) : Decidable (mixed A e) :=
  inferInstanceAs (Decidable (A e.1 ≠ A e.2.1 ∨ A e.1 ≠ A e.2.2))

private def value (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l / 2) != (l % 2 == 1)

private def difference (xs : List ℕ) (A : ℕ → Bool) : Prop :=
  ∃ p : ℕ, p < xs.length ∧ ∃ q : ℕ, q < xs.length ∧
    value A (xs.getD p 0) ≠ value A (xs.getD q 0)

private theorem value_even (A : ℕ → Bool) (x : ℕ) :
    value A (2 * x) = A x := by
  unfold value
  rw [show 2 * x / 2 = x by omega, show 2 * x % 2 = 0 by omega] <;>
    cases A x <;> rfl

private theorem difference_encode (A : ℕ → Bool) (e : Edge) :
    difference (encode e) A ↔ mixed A e := by
  rcases e with ⟨x, y, z⟩
  have h₀ : value A ((encode (x, y, z)).getD 0 0) = A x := value_even A x
  have h₁ : value A ((encode (x, y, z)).getD 1 0) = A y := value_even A y
  have h₂ : value A ((encode (x, y, z)).getD 2 0) = A z := value_even A z
  unfold difference mixed
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    change p < 3 at hp
    change q < 3 at hq
    by_cases hxy : A x = A y
    · by_cases hxz : A x = A z
      · exfalso
        have same (i : ℕ) (hi : i < 3) :
            value A ((encode (x, y, z)).getD i 0) = A x := by
          interval_cases i
          · exact h₀
          · exact h₁.trans hxy.symm
          · exact h₂.trans hxz.symm
        exact h ((same p hp).trans (same q hq).symm)
      · exact Or.inr hxz
    · exact Or.inl hxy
  · rintro (hxy | hxz)
    · exact ⟨0, by change 0 < 3; decide, 1, by change 1 < 3; decide,
        fun h => hxy (h₀.symm.trans (h.trans h₁))⟩
    · exact ⟨0, by change 0 < 3; decide, 2, by change 2 < 3; decide,
        fun h => hxz (h₀.symm.trans (h.trans h₂))⟩

private inductive Refutation where
  | leaf (i : ℕ) (b : Bool)
  | split (v : ℕ) (lo hi : Refutation)

private def mirror : Refutation → Refutation
  | .leaf i b => .leaf i (!b)
  | .split v lo hi => .split v (mirror hi) (mirror lo)

private def half : Refutation :=
  .split 0
    (.split 1
     (.leaf 0 false)
     (.split 3
      (.split 4
       (.leaf 1 false)
       (.split 5
        (.leaf 2 false)
        (.split 7
         (.split 6
          (.leaf 3 false)
          (.split 8
           (.leaf 4 false)
           (.split 10
            (.split 9
             (.leaf 5 false)
             (.split 11
              (.split 12
               (.leaf 6 false)
               (.split 13 (.leaf 7 false) (.leaf 8 true)))
              (.leaf 9 true)))
            (.leaf 10 true))))
         (.leaf 11 true))))
      (.split 15
       (.split 14
        (.leaf 12 false)
        (.split 16
         (.split 17
          (.leaf 13 false)
          (.split 18
           (.split 19 (.leaf 14 false) (.leaf 15 true))
           (.leaf 16 true)))
         (.leaf 17 true)))
       (.leaf 18 true))))
    (.split 20
     (.split 21
      (.leaf 19 false)
      (.split 23
       (.split 22
        (.leaf 20 false)
        (.split 24
         (.split 25
          (.leaf 21 false)
          (.split 27
           (.split 26 (.leaf 22 false) (.leaf 23 true))
           (.leaf 24 true)))
         (.leaf 25 true)))
       (.split 28
        (.split 29
         (.leaf 26 false)
         (.split 31
          (.split 30 (.leaf 27 false) (.leaf 28 true))
          (.leaf 29 true)))
        (.leaf 30 true))))
     (.split 32
      (.split 33
       (.leaf 31 false)
       (.split 35
        (.split 34
         (.leaf 32 false)
         (.split 37
          (.split 36 (.leaf 33 false) (.leaf 34 true))
          (.leaf 35 true)))
        (.leaf 36 true)))
      (.leaf 37 true)))

private def verify (es : List Edge) : Refutation → List (ℕ × Bool) → Bool
  | .leaf i b, bs =>
    let e := edgeAt es i
    decide (i < es.length ∧ (e.1, b) ∈ bs ∧
      (e.2.1, b) ∈ bs ∧ (e.2.2, b) ∈ bs)
  | .split v lo hi, bs =>
    verify es lo ((v, false) :: bs) && verify es hi ((v, true) :: bs)

private theorem verify_sound (es : List Edge) (A : ℕ → Bool)
    (hm : ∀ i : ℕ, i < es.length → mixed A (edgeAt es i))
    (t : Refutation) (bs : List (ℕ × Bool))
    (hc : verify es t bs = true) (ha : ∀ a ∈ bs, A a.1 = a.2) : False := by
  induction t generalizing bs with
  | leaf i b =>
    change decide (i < es.length ∧ ((edgeAt es i).1, b) ∈ bs ∧
      ((edgeAt es i).2.1, b) ∈ bs ∧ ((edgeAt es i).2.2, b) ∈ bs) = true at hc
    obtain ⟨hi, hx, hy, hz⟩ := of_decide_eq_true hc
    rcases hm i hi with hxy | hxz
    · exact hxy ((ha _ hx).trans (ha _ hy).symm)
    · exact hxz ((ha _ hx).trans (ha _ hz).symm)
  | split v lo hi ihlo ihhi =>
    have hh : verify es lo ((v, false) :: bs) = true ∧
        verify es hi ((v, true) :: bs) = true := by
      simpa [verify] using hc
    cases hv : A v with
    | false =>
      refine ihlo ((v, false) :: bs) hh.1 ?_
      intro a h
      rcases List.mem_cons.mp h with rfl | h
      · exact hv
      · exact ha a h
    | true =>
      refine ihhi ((v, true) :: bs) hh.2 ?_
      intro a h
      rcases List.mem_cons.mp h with rfl | h
      · exact hv
      · exact ha a h

set_option maxHeartbeats 0 in
private theorem refutation_check :
    verify edges (.split 2 half (mirror half)) [] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem encode_check (i : Fin cp.length) :
    cp.getD i.val [] = encode (edgeAt edges i.val) := by
  have h : ∀ j : Fin cp.length, cp.getD j.val [] = encode (edgeAt edges j.val) := by
    decide +kernel
  exact h i

set_option maxHeartbeats 0 in
private theorem minimal_check :
    ∀ c d : Fin cp.length, d.val ≠ c.val →
      mixed (assignment c.val) (edgeAt edges d.val) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem square_check :
    (∀ c : Fin cp.length, ∀ p : Fin (cp.getD c.val []).length,
      (cp.getD c.val []).getD p.val 0 / 2 < cp.length) ∧
    (∀ v : Fin cp.length, ∃ c : Fin cp.length, ∃ p : Fin (cp.getD c.val []).length,
      (cp.getD c.val []).getD p.val 0 / 2 = v.val) := by
  decide +kernel

private def image (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

set_option maxHeartbeats 0 in
private theorem image_check :
    ∀ c : Fin cp.length, ∃ d : Fin base.length,
      (cp.getD c.val []).map (image project) = base.getD d.val [] := by
  decide +kernel

private def square (F : List (List ℕ)) : Prop :=
  (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length →
    (F.getD c []).getD p 0 / 2 < F.length) ∧
  (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧
    ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)

private def bad (F : List (List ℕ)) : Prop :=
  ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → difference (F.getD c []) A

private def minimal (F : List (List ℕ)) : Prop :=
  ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool,
    ∀ d : ℕ, d < F.length → d ≠ c → difference (F.getD d []) A

private def mapsTo (Cp F : List (List ℕ)) (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, c < Cp.length → ∃ d : ℕ,
    d < F.length ∧ (Cp.getD c []).map (image f) = F.getD d []

private theorem cp_at (i : ℕ) (hi : i < cp.length) :
    cp.getD i [] = encode (edgeAt edges i) :=
  encode_check ⟨i, hi⟩

private theorem cp_square : square cp := by
  constructor
  · intro c hc p hp
    exact square_check.1 ⟨c, hc⟩ ⟨p, hp⟩
  · intro v hv
    obtain ⟨c, p, hp⟩ := square_check.2 ⟨v, hv⟩
    exact ⟨c.val, c.isLt, p.val, p.isLt, hp⟩

private theorem cp_bad : bad cp := by
  rintro ⟨A, hA⟩
  have hlen : cp.length = edges.length := by
    simp only [cp, List.length_map]
  have hm (i : ℕ) (hi : i < edges.length) : mixed A (edgeAt edges i) := by
    have hi' : i < cp.length := hlen.symm ▸ hi
    have h := hA i hi'
    rw [cp_at i hi'] at h
    exact (difference_encode A (edgeAt edges i)).mp h
  exact verify_sound edges A hm (.split 2 half (mirror half)) []
    refutation_check (by intro a ha; simp at ha)

private theorem cp_minimal : minimal cp := by
  intro c hc
  refine ⟨assignment c, ?_⟩
  intro d hd hne
  rw [cp_at d hd]
  exact (difference_encode (assignment c) (edgeAt edges d)).mpr
    (minimal_check ⟨c, hc⟩ ⟨d, hd⟩ hne)

private theorem cp_maps : mapsTo cp base project := by
  intro c hc
  obtain ⟨d, hd⟩ := image_check ⟨c, hc⟩
  exact ⟨d.val, d.isLt, hd⟩

theorem witness :
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ),
      (square Cp ∧ bad Cp ∧ minimal Cp ∧ mapsTo Cp base f) ∧ Cp.length ≤ 38 :=
  ⟨cp, project, ⟨cp_square, cp_bad, cp_minimal, cp_maps⟩, by decide⟩

end PEqualNP.Outside.L_lib_25868_aux

theorem PEqualNP.Outside.L_lib_25868 : (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [2, 12, 14], [4, 16, 18], [0, 20, 22], [4, 24, 26], [0, 18, 8], [4, 14, 6], [16, 10, 26], [12, 28, 10], [16, 24, 6], [8, 28, 30], [6, 26, 2], [8, 22, 4], [10, 30, 18], [20, 18, 2], [20, 32, 12], [18, 26, 12], [18, 32, 22]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 38) := by
  intro Cl hCl
  subst Cl
  exact PEqualNP.Outside.L_lib_25868_aux.witness
