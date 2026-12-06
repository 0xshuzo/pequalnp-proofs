import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29405

def ok (M : List (List ℕ)) (K : List (ℕ × ℕ)) : Prop := ∀ e ∈ K, e.2 ∈ M.getD e.1 []

def okV (M : List (List ℕ)) (V : List (ℕ × List ℕ)) : Prop := ∀ e ∈ V, ∃ x ∈ M.getD e.1 [], x ∈ e.2

theorem ok_nil (M : List (List ℕ)) : ok M [] := by
  intro e he
  cases he

theorem okV_nil (M : List (List ℕ)) : okV M [] := by
  intro e he
  cases he

theorem ok_cons {M : List (List ℕ)} {K : List (ℕ × ℕ)} {v w : ℕ} (h : w ∈ M.getD v []) (hK : ok M K) :
    ok M ((v, w) :: K) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hK e he

theorem okV_cons {M : List (List ℕ)} {V : List (ℕ × List ℕ)} {v : ℕ} {C : List ℕ}
    (h : ∃ x ∈ M.getD v [], x ∈ C) (hV : okV M V) : okV M ((v, C) :: V) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hV e he

theorem init {A L C : List ℕ} {n v : ℕ} (hc : 3 ≤ A.toFinset.card) (hA : ∀ w ∈ A, w < n ∧ w ≠ v)
    (hL : L.length ≤ 2) (hC : (List.range n).all (fun x => x == v || L.contains x || C.contains x) = true) :
    ∃ x ∈ A, x ∈ C := by
  have hex : ∃ w ∈ A, w ∉ L := by
    by_contra hne
    have hs : A.toFinset ⊆ L.toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      by_contra hxL
      exact hne ⟨x, hx, hxL⟩
    have h1 := Finset.card_le_card hs
    have h2 := List.toFinset_card_le L
    omega
  obtain ⟨w, hw, hwL⟩ := hex
  have h1 := hA w hw
  have := List.all_eq_true.mp hC w (List.mem_range.mpr h1.1)
  exact ⟨w, hw, by simpa [h1.2, hwL] using this⟩

theorem split {M : List (List ℕ)} {V : List (ℕ × List ℕ)} (hV : okV M V) (u : ℕ) (C C1 C2 : List ℕ)
    (hm : V.contains (u, C) = true) (h : C.all (fun x => C1.contains x || C2.contains x) = true) :
    okV M ((u, C1) :: V) ∨ okV M ((u, C2) :: V) := by
  have hm' : (u, C) ∈ V := by simpa using hm
  obtain ⟨x, hx, hxC⟩ := hV _ hm'
  have := List.all_eq_true.mp h x hxC
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  rcases this with h1 | h1
  · exact Or.inl (okV_cons ⟨x, hx, h1⟩ hV)
  · exact Or.inr (okV_cons ⟨x, hx, h1⟩ hV)

def good (K : List (ℕ × ℕ)) (V : List (ℕ × List ℕ)) (P : List ℕ) (u : ℕ) : Bool :=
  P.any (fun x => K.contains (u, x)) || V.any (fun e => e.1 == u && e.2.all (fun x => P.contains x))

def chk (K : List (ℕ × ℕ)) (V : List (ℕ × List ℕ)) (a b : ℕ) (P Q : List ℕ) : Bool :=
  P.contains a && Q.contains b && P.all (good K V P) && Q.all (good K V Q) && P.all (fun u => !Q.contains u)

theorem good_ok {M : List (List ℕ)} {K : List (ℕ × ℕ)} {V : List (ℕ × List ℕ)} (hK : ok M K) (hV : okV M V)
    (P : List ℕ) (h : ∀ u ∈ P, good K V P u = true) : ∀ u ∈ P, ∃ x ∈ M.getD u [], x ∈ P := by
  intro u hu
  have hg := h u hu
  simp only [good, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at hg
  rcases hg with ⟨x, hxP, hxK⟩ | ⟨e, heV, he1, he2⟩
  · exact ⟨x, hK _ hxK, hxP⟩
  · obtain ⟨x, hx, hxe⟩ := hV e heV
    rw [he1] at hx
    exact ⟨x, hx, by simpa using he2 x hxe⟩

theorem swalk {M : List (List ℕ)} {P : List ℕ} (hP : ∀ u ∈ P, ∃ x ∈ M.getD u [], x ∈ P) (a : ℕ) (ha : a ∈ P) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ ∀ i, p i ∈ P ∧ p (i + 1) ∈ M.getD (p i) [] := by
  classical
  let t : ℕ → ℕ := fun u => if hu : u ∈ P then Classical.choose (hP u hu) else 0
  have ht : ∀ u ∈ P, t u ∈ M.getD u [] ∧ t u ∈ P := by
    intro u hu
    have hs := Classical.choose_spec (hP u hu)
    have he : t u = Classical.choose (hP u hu) := by simp [t, hu]
    rw [he]
    exact hs
  let p : ℕ → ℕ := fun i => Nat.rec a (fun _ v => t v) i
  have hp : ∀ i, p i ∈ P := by
    intro i
    induction i with
    | zero => exact ha
    | succ k ih => exact (ht _ ih).2
  exact ⟨p, rfl, fun i => ⟨hp i, (ht _ (hp i)).1⟩⟩

theorem leaf {M : List (List ℕ)} {K : List (ℕ × ℕ)} {V : List (ℕ × List ℕ)} (hK : ok M K) (hV : okV M V)
    (a b : ℕ) (P Q : List ℕ) (h : chk K V a b P Q = true) :
    ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [chk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hP⟩, hQ⟩, hD⟩ := h
  have ha' : a ∈ P := by simpa using ha
  have hb' : b ∈ Q := by simpa using hb
  obtain ⟨p, hp0, hp⟩ := swalk (good_ok hK hV P (List.all_eq_true.mp hP)) a ha'
  obtain ⟨q, hq0, hq⟩ := swalk (good_ok hK hV Q (List.all_eq_true.mp hQ)) b hb'
  refine ⟨p, q, hp0, hq0, fun i => ⟨(hp i).2, (hq i).2⟩, ?_⟩
  intro i j hij
  have hD' := List.all_eq_true.mp hD _ (hp i).1
  rw [hij] at hD'
  have := (hq j).1
  simp_all

set_option maxHeartbeats 0 in
theorem main : (let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 6], [6, 17], [7, 18], [8, 19], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [6, 7], [7, 8], [8, 9], [9, 10, 21], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M _ h
  have hK := PEqualNP.Outside.L_lib_29405.ok_cons ((h 0 (by decide)).1 11 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 0 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 1 (by decide)).1 13 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 1 (by decide)).1 14 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 2 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 2 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 3 (by decide)).1 15 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 3 (by decide)).1 16 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 4 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 4 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 5 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 5 (by decide)).1 17 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 6 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 6 (by decide)).1 18 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 7 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 7 (by decide)).1 19 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 8 (by decide)).1 20 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 8 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 9 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 9 (by decide)).1 22 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 10 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 10 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 11 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 11 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 11 (by decide)).1 12 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 12 (by decide)).1 1 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 12 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 13 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 13 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 13 (by decide)).1 14 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 14 (by decide)).1 2 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 14 (by decide)).1 3 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 15 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 15 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 15 (by decide)).1 16 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 16 (by decide)).1 4 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 16 (by decide)).1 5 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 17 (by decide)).1 6 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 17 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 18 (by decide)).1 7 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 18 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 19 (by decide)).1 8 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 19 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 20 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 20 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 20 (by decide)).1 21 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 21 (by decide)).1 9 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 21 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 22 (by decide)).1 0 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_cons ((h 22 (by decide)).1 10 (by decide)) (PEqualNP.Outside.L_lib_29405.ok_nil M))))))))))))))))))))))))))))))))))))))))))))))))))
  have hV := PEqualNP.Outside.L_lib_29405.okV_nil M
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 0) (L := [11, 12]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (h 0 (by decide)).2.2 (h 0 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 1) (L := [13, 14]) (C := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22]) (h 1 (by decide)).2.2 (h 1 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 2) (L := [3, 4]) (C := [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (h 2 (by decide)).2.2 (h 2 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 3) (L := [15, 16]) (C := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22]) (h 3 (by decide)).2.2 (h 3 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 4) (L := [5, 6]) (C := [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (h 4 (by decide)).2.2 (h 4 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 5) (L := [6, 17]) (C := [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22]) (h 5 (by decide)).2.2 (h 5 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 6) (L := [7, 18]) (C := [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22]) (h 6 (by decide)).2.2 (h 6 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 7) (L := [8, 19]) (C := [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22]) (h 7 (by decide)).2.2 (h 7 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 8) (L := [20, 21]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22]) (h 8 (by decide)).2.2 (h 8 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 9) (L := [10, 22]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 9 (by decide)).2.2 (h 9 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 10) (L := [0, 1]) (C := [2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (h 10 (by decide)).2.2 (h 10 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 12) (L := [1, 2]) (C := [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (h 12 (by decide)).2.2 (h 12 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 14) (L := [2, 3]) (C := [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22]) (h 14 (by decide)).2.2 (h 14 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 16) (L := [4, 5]) (C := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22]) (h 16 (by decide)).2.2 (h 16 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 17) (L := [6, 7]) (C := [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22]) (h 17 (by decide)).2.2 (h 17 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 18) (L := [7, 8]) (C := [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22]) (h 18 (by decide)).2.2 (h 18 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 19) (L := [8, 9]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22]) (h 19 (by decide)).2.2 (h 19 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 21) (L := [9, 10]) (C := [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22]) (h 21 (by decide)).2.2 (h 21 (by decide)).2.1 (by decide) (by decide)) hV
  have hV := PEqualNP.Outside.L_lib_29405.okV_cons (PEqualNP.Outside.L_lib_29405.init (n := 23) (v := 22) (L := [0, 10]) (C := [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (h 22 (by decide)).2.2 (h 22 (by decide)).2.1 (by decide) (by decide)) hV
  rcases PEqualNP.Outside.L_lib_29405.split hV 10 [2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] [2, 4, 6, 8, 11, 13, 15, 18, 20, 21] [3, 5, 7, 9, 12, 14, 16, 17, 19, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 1, 3, 5, 7, 9, 12, 14, 16, 17, 19, 22] [2, 4, 6, 8, 10, 11, 13, 15, 18, 20, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 10 [3, 5, 7, 9, 12, 14, 16, 17, 19, 22] [9] [3, 5, 7, 12, 14, 16, 17, 19, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] [9, 10] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 10 [3, 5, 7, 12, 14, 16, 17, 19, 22] [12, 14, 16] [3, 5, 7, 17, 19, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 22] [2, 4, 6, 8, 10, 12, 14, 16, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 10 [3, 5, 7, 17, 19, 22] [22] [3, 5, 7, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [10, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 12 [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] [0, 3, 5, 7, 9, 11, 13, 15, 16, 17, 19, 20, 22] [4, 6, 8, 10, 14, 18, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 7, 9, 11, 12, 13, 15, 16, 17, 19, 20, 22] [1, 2, 4, 6, 8, 10, 14, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 12 [4, 6, 8, 10, 14, 18, 21] [14, 21] [4, 6, 8, 10, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 7, 9, 12, 14, 16, 17, 19, 21, 22] [1, 2, 4, 6, 8, 10, 13, 18, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 22 [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [1, 2, 3, 5, 7, 9, 11, 13, 14, 15, 16, 17, 19, 20] [4, 6, 8, 12, 18, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 2, 3, 5, 7, 9, 11, 13, 14, 15, 16, 17, 19, 20, 22] [0, 4, 6, 8, 10, 12, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 22 [4, 6, 8, 12, 18, 21] [12, 21] [4, 6, 8, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 7, 9, 12, 14, 16, 17, 19, 21, 22] [0, 2, 4, 6, 8, 10, 11, 18, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] [1, 2, 3, 5, 7, 11, 13, 14, 15, 16, 17, 19, 20] [0, 4, 6, 8, 12, 18, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 2, 3, 5, 7, 9, 11, 13, 14, 15, 16, 17, 19, 20] [0, 4, 6, 8, 10, 12, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 9 [0, 4, 6, 8, 12, 18, 21] [12, 21] [0, 4, 6, 8, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 7, 9, 12, 14, 16, 17, 19, 21] [0, 2, 4, 6, 8, 10, 11, 18, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 14 [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22] [0, 1, 10, 11, 12, 13, 20] [4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 21, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19, 21, 22] [0, 1, 10, 11, 12, 13, 14, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 14 [4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 21, 22] [4, 6, 8, 15, 18, 21] [5, 7, 9, 16, 17, 19, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 7, 9, 12, 16, 17, 19, 22] [1, 4, 6, 8, 10, 14, 15, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 16, 17, 19, 22] [16] [5, 7, 9, 17, 19, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 7, 9, 12, 15, 17, 19, 22] [1, 4, 6, 8, 10, 14, 16, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19, 22] [22] [5, 7, 9, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 18, 19, 21] [1, 10, 14, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] [3, 5, 7, 9, 13, 15, 16, 17, 19, 20, 22] [1, 2, 4, 6, 8, 10, 14, 18, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 7, 9, 13, 15, 16, 17, 19, 20, 22] [1, 2, 4, 6, 8, 10, 14, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 0 [1, 2, 4, 6, 8, 10, 14, 18, 21] [10, 21] [1, 2, 4, 6, 8, 14, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 22] [0, 10, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 0 [1, 2, 4, 6, 8, 14, 18] [14] [1, 2, 4, 6, 8, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 7, 9, 14, 16, 17, 19, 22] [1, 2, 4, 6, 8, 10, 13, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22] [0, 2, 3, 4, 6, 8, 11, 12, 13, 15, 16, 18, 20, 22] [1, 5, 7, 14, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 6, 8, 11, 12, 13, 15, 16, 18, 20, 21, 22] [1, 5, 7, 9, 10, 14, 17, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 18 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22] [0, 2, 3, 4, 6, 11, 12, 13, 15, 16, 22] [1, 5, 9, 10, 14, 17, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 6, 11, 12, 13, 15, 16, 18, 22] [1, 5, 7, 9, 10, 14, 17, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 9, 10, 14, 17, 19, 20, 21] [9, 10, 20] [1, 5, 14, 17, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 7, 8, 14, 16, 17, 19, 21] [0, 2, 4, 6, 9, 10, 12, 18, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 1 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22] [0, 10, 11, 12, 20] [2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 21, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19, 21, 22] [0, 1, 10, 11, 12, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 1 [2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 21, 22] [4, 6, 8, 15, 18, 21] [2, 3, 5, 7, 9, 16, 17, 19, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 7, 9, 12, 16, 17, 19, 22] [1, 4, 6, 8, 10, 15, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 1 [2, 3, 5, 7, 9, 16, 17, 19, 22] [16] [2, 3, 5, 7, 9, 17, 19, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 7, 9, 12, 15, 17, 19, 22] [1, 4, 6, 8, 10, 16, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 1 [2, 3, 5, 7, 9, 17, 19, 22] [22] [2, 3, 5, 7, 9, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 18, 19, 21] [1, 10, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 6 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22] [0, 2, 3, 4, 11, 12, 13, 15, 16, 22] [1, 5, 8, 9, 10, 14, 17, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 6, 11, 12, 13, 15, 16, 22] [1, 5, 7, 9, 10, 14, 17, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 5, 8, 9, 10, 14, 17, 19, 20, 21] [9, 10, 20] [1, 5, 8, 14, 17, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 7, 8, 14, 16, 17, 19, 21] [0, 2, 4, 6, 9, 10, 12, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22] [1, 2, 3, 5, 7, 11, 13, 14, 15, 16, 17, 21] [0, 4, 6, 10, 12, 18, 20, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 2, 3, 5, 7, 11, 13, 14, 15, 16, 17, 19, 21] [0, 4, 6, 8, 10, 12, 18, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 12, 18, 20, 22] [12] [0, 4, 6, 10, 18, 20, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 7, 12, 14, 16, 17, 19] [0, 2, 4, 6, 8, 10, 11, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 4 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] [0, 2, 3, 11, 12, 13, 15, 16, 22] [1, 7, 8, 9, 10, 14, 17, 18, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 11, 12, 13, 15, 16, 22] [1, 5, 7, 9, 10, 14, 17, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 9, 10, 14, 17, 18, 19, 20, 21] [9, 10, 20] [1, 7, 8, 14, 17, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 7, 8, 14, 16, 17, 19, 21] [0, 2, 4, 9, 10, 12, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22] [0, 2, 3, 4, 6, 11, 12, 13, 15, 16, 18, 22] [1, 5, 7, 9, 10, 14, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 6, 8, 11, 12, 13, 15, 16, 18, 22] [1, 5, 7, 9, 10, 14, 17, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 2 [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] [0, 1, 10, 11, 12, 13, 14, 20] [5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 21, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19, 21, 22] [0, 1, 2, 10, 11, 12, 13, 14, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 21, 22] [9, 22] [5, 6, 7, 8, 15, 16, 17, 18, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 7, 8, 14, 16, 17, 19, 21] [0, 2, 9, 10, 12, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 6, 7, 8, 15, 16, 17, 18, 19, 21] [21] [5, 6, 7, 8, 15, 16, 17, 18, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19, 20, 22] [1, 2, 10, 14, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22] [1, 2, 3, 5, 11, 13, 14, 15, 16, 17] [0, 4, 6, 9, 10, 12, 18, 20, 21, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 2, 3, 5, 7, 11, 13, 14, 15, 16, 17] [0, 4, 6, 8, 10, 12, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 12, 18, 20, 21, 22] [12] [0, 4, 6, 9, 10, 18, 20, 21, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 7, 12, 14, 16, 17] [0, 2, 4, 6, 8, 10, 11, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 16 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22] [0, 2, 3, 11, 12, 13, 15, 22] [1, 6, 7, 8, 9, 10, 14, 17, 18, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 11, 12, 13, 15, 16, 22] [1, 5, 7, 9, 10, 14, 17, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 16 [1, 6, 7, 8, 9, 10, 14, 17, 18, 19, 20, 21] [1, 14] [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 14, 16] [0, 2, 4, 6, 8, 10, 12, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22] [1, 2, 3, 5, 11, 13, 14, 15, 16] [0, 4, 8, 9, 10, 12, 18, 19, 20, 21, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 2, 3, 5, 11, 13, 14, 15, 16, 17] [0, 4, 6, 8, 10, 12, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 12, 18, 19, 20, 21, 22] [12] [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 12, 14, 16, 17] [0, 2, 4, 6, 8, 10, 11, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22] [1, 2, 3, 11, 13, 14, 15, 16] [0, 4, 7, 8, 9, 10, 12, 18, 19, 20, 21, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 2, 3, 5, 11, 13, 14, 15, 16] [0, 4, 6, 8, 10, 12, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 12, 18, 19, 20, 21, 22] [12] [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 12, 14, 16] [0, 2, 4, 6, 8, 10, 11, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 3 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22] [0, 2, 11, 12, 13, 22] [1, 4, 5, 6, 7, 8, 9, 10, 14, 17, 18, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 11, 12, 13, 22] [1, 5, 7, 9, 10, 14, 17, 19] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 3 [1, 4, 5, 6, 7, 8, 9, 10, 14, 17, 18, 19, 20, 21] [1, 14] [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 14] [0, 2, 4, 6, 8, 10, 12, 18, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 10 [3, 5, 7, 17, 19] [7] [3, 5, 17, 19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 1, 3, 5, 6, 9, 12, 14, 16, 17, 18, 19, 21, 22] [7, 8, 10, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 12 [4, 6, 8, 10, 18] [10] [4, 6, 8, 18] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19, 21, 22] [0, 10, 12] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 5, 8, 14, 17, 19, 21] [5] [1, 8, 14, 17, 19, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16] [1, 2, 4, 7, 8, 10, 14, 17, 18, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 10 [3, 5, 17, 19] [3] [5, 17, 19] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_29405.split hV 12 [4, 6, 8, 18] [4] [6, 8, 18] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 6, 7, 8, 15, 16, 17, 18, 19] [6, 8, 18] [5, 7, 15, 16, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 9, 12, 16, 17, 19, 22] [1, 2, 6, 8, 10, 14, 18, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 22 [4, 6, 8, 18] [4] [6, 8, 18] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_29405.split hV 0 [1, 2, 4, 6, 8, 18] [6, 8, 18] [1, 2, 4] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 7, 9, 16, 17, 19, 22] [0, 6, 8, 10, 18, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 7, 15, 16, 17, 19] [7] [5, 15, 16, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 16, 17, 18, 19, 21, 22] [0, 2, 7, 8, 10, 12, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 0 [1, 2, 4] [1] [2, 4] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 15, 16, 17, 19] [5] [15, 16, 17, 19] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 7, 14, 17, 19, 21] [8, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 7, 9, 14, 16, 17, 19, 21, 22] [0, 2, 5, 6, 8, 10, 12, 18, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 14, 17, 21] [8, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 20, 22] [1, 2, 5, 6, 10, 14, 17, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 6 [8, 19] [19] [8] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 9, 16, 19, 22] [1, 2, 5, 7, 8, 10, 14, 17, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 6, 10, 20] [4, 18, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 21, 22] [0, 1, 2, 5, 6, 7, 10, 14, 17, 19, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 18, 22] [18] [4, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 16, 17, 18, 19] [1, 2, 4, 6, 8, 10, 14, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 22] [22] [4] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 8, 9, 12, 16, 18, 21] [1, 2, 5, 7, 10, 14, 17, 19, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 9, 10, 18, 20, 21, 22] [4, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 16, 19] [0, 1, 2, 5, 8, 9, 10, 14, 17, 18, 20, 21, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 6, 10, 20] [4, 9, 18, 21, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 21, 22] [0, 1, 2, 5, 6, 7, 10, 14, 17, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [4, 9, 18, 21, 22] [18, 21] [4, 9, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 8, 9, 16, 20, 22] [1, 2, 5, 7, 10, 14, 17, 18, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [4, 9, 22] [22] [4, 9] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 8, 9, 12, 16, 18, 21] [1, 2, 5, 7, 10, 14, 17, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 9, 10, 18, 20, 21, 22] [4, 7, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 16, 19] [0, 1, 2, 5, 8, 9, 10, 14, 18, 20, 21, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 5 [4, 7, 19] [19] [4, 7] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 9, 16, 18, 22] [1, 2, 5, 8, 10, 14, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [7, 9] [5, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 16, 17, 19] [1, 7, 8, 9, 10, 14, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 17, 19] [17, 19] [5] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 7, 9, 16, 22] [1, 6, 8, 10, 14, 17, 18, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 7, 8, 9, 18, 20, 21] [10, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 6, 7, 8, 9, 12, 16, 18, 20, 21, 22] [1, 4, 5, 10, 14, 17, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [10, 17, 19] [17, 19] [10] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 16, 17, 19, 22] [1, 5, 6, 8, 10, 14, 18, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 7, 8, 9, 18, 20, 21] [4, 5, 10, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 6, 7, 8, 9, 12, 18, 20, 21, 22] [1, 4, 5, 10, 14, 17, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 10, 17, 19] [17, 19] [4, 5, 10] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 17, 19, 22] [1, 5, 6, 8, 10, 14, 18, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 14, 19, 21] [5, 17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 6, 9, 14, 16, 18, 19, 21, 22] [0, 2, 5, 7, 8, 10, 12, 17, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 4 [8, 18] [8] [18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 2, 4, 8, 10, 14, 21] (by decide)
            exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 7, 16, 18, 19] [1, 2, 5, 6, 8, 10, 14, 17, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 2 [15, 16, 17, 19] [15] [16, 17, 19] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 7, 14, 17, 19, 21] [8, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 7, 9, 14, 16, 17, 19, 21, 22] [0, 2, 5, 6, 8, 10, 12, 15, 18, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 14, 17, 21] [8, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 20, 22] [1, 2, 5, 6, 10, 14, 15, 17, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 6 [8, 19] [19] [8] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 9, 16, 19, 22] [1, 2, 5, 7, 8, 10, 14, 15, 17, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 6, 10, 20] [4, 18, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 21, 22] [0, 1, 2, 5, 6, 7, 10, 14, 15, 17, 19, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 18, 22] [18] [4, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 16, 17, 18, 19] [1, 2, 4, 6, 8, 10, 14, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 22] [22] [4] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 8, 9, 12, 16, 18, 21] [1, 2, 5, 7, 10, 14, 15, 17, 19, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 9, 10, 18, 20, 21, 22] [4, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 16, 19] [0, 1, 2, 5, 8, 9, 10, 14, 15, 17, 18, 20, 21, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 6, 10, 20] [4, 9, 18, 21, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 21, 22] [0, 1, 2, 5, 6, 7, 10, 14, 15, 17, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [4, 9, 18, 21, 22] [18, 21] [4, 9, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 8, 9, 16, 20, 22] [1, 2, 5, 7, 10, 14, 15, 17, 18, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [4, 9, 22] [22] [4, 9] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 8, 9, 12, 16, 18, 21] [1, 2, 5, 7, 10, 14, 15, 17, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 9, 10, 18, 20, 21, 22] [4, 7, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 16, 19] [0, 1, 2, 5, 8, 9, 10, 14, 15, 18, 20, 21, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 5 [4, 7, 19] [19] [4, 7] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 9, 16, 18, 22] [1, 2, 5, 8, 10, 14, 15, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [7, 9] [5, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 16, 17, 19] [1, 7, 8, 9, 10, 14, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 17, 19] [17, 19] [5] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 7, 9, 16, 22] [1, 6, 8, 10, 14, 17, 18, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 7, 8, 9, 18, 20, 21] [10, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 6, 7, 8, 9, 12, 16, 18, 20, 21, 22] [1, 4, 5, 10, 14, 17, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [10, 17, 19] [17, 19] [10] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 16, 17, 19, 22] [1, 5, 6, 8, 10, 14, 18, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21] [10] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21, 22] [1, 2, 10, 14, 15, 16] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 14, 19, 21] [5, 17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 6, 9, 14, 16, 18, 19, 21, 22] [0, 2, 5, 7, 8, 10, 12, 15, 17, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 4 [8, 18] [8] [18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 2, 4, 8, 10, 14, 21] (by decide)
            exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 7, 16, 18, 19] [1, 2, 5, 6, 8, 10, 14, 15, 17, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 2 [16, 17, 19] [16] [17, 19] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 8, 10, 18, 20, 21] [7, 9, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 9, 12, 15, 17, 19, 22] [1, 2, 6, 8, 10, 14, 16, 18, 20, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [7, 9, 17, 19] [7] [9, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 15, 17, 18, 19, 21, 22] [0, 2, 7, 8, 10, 12, 16, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [9, 17, 19] [9] [17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 7, 8, 14, 15, 17, 19, 21] [0, 2, 9, 10, 12, 16] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 5, 14, 21] [17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 15, 18, 21, 22] [0, 2, 7, 8, 10, 12, 16, 17, 19, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 18 [17, 19] [19] [17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 9, 15, 18, 19, 22] [1, 2, 5, 7, 8, 10, 14, 16, 17, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 4, 9, 20, 22] [7, 8, 10, 18, 19, 21] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 9, 12, 15, 20, 22] [1, 2, 7, 8, 10, 14, 16, 17, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 5 [7, 8, 10, 18, 19, 21] [7, 8, 10, 19, 21] [18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 15, 17, 18] [1, 2, 5, 7, 8, 10, 14, 16, 19, 21] (by decide)
            exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 9, 15, 19, 22] [1, 2, 5, 8, 10, 14, 16, 18, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 2 [17, 19] [17] [19] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 5, 14, 19, 21] [17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 16, 18, 19, 21, 22] [0, 2, 7, 8, 10, 12, 17, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 4, 7, 8, 9, 19, 20, 21, 22] [10, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 8, 9, 12, 16, 19, 20, 21, 22] [1, 2, 6, 10, 14, 17, 18] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [5] [7, 9, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 9, 16, 19, 22] [1, 5, 8, 10, 14, 18, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 14 [7, 9, 17, 19] [7, 9, 19] [17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 7, 9, 10, 14, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 7, 8, 14, 19, 21] [17, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 2, 4, 7, 8, 10, 14, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 10, 18, 20, 21] [4, 9, 19, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 9, 16, 19, 22] [0, 1, 2, 8, 10, 14, 17, 18, 20, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [4, 9, 19, 22] [4] [9, 19, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 7, 9, 12, 16, 19, 22] [1, 4, 10, 14, 17, 18] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [9, 19, 22] [22] [9, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 12, 16, 18, 21] [1, 2, 10, 14, 17, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 4, 6, 18, 22] [9, 10, 20, 21] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 12, 16, 18, 22] [1, 2, 9, 10, 14, 17, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [9, 10, 20, 21] [10, 20] [9, 21] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 8, 9, 12, 16, 18, 21, 22] [1, 7, 10, 14, 17, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [9, 21] [21] [9] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 8, 9, 12, 16, 18, 20, 22] [1, 7, 10, 14, 17, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 21 [1, 5, 7, 14, 17, 19] [1, 5, 7, 14] [17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 7, 8, 14, 16, 18, 21] [0, 2, 9, 10, 12, 17, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 21 [17, 19] [19] [17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 16, 18, 19, 21] [1, 2, 7, 9, 10, 14, 17] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 8, 17, 19, 20, 21] [7, 9, 10, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 6, 8, 14, 16, 17, 19, 20, 21] [0, 2, 4, 5, 7, 9, 10, 12, 18] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [7, 9, 10, 18] [7, 9, 18] [10] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 16, 18, 22] [1, 6, 8, 10, 14, 17, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 8, 17, 19, 20, 21] [4, 5, 7, 9, 10, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 6, 8, 14, 17, 19, 20, 21] [0, 2, 4, 5, 7, 9, 10, 12, 18] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 7, 9, 10, 18] [7, 9, 18] [4, 5, 10] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 18, 22] [1, 6, 8, 10, 14, 17, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 14, 19, 21] [8, 17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 16, 19, 21, 22] [0, 2, 7, 8, 10, 12, 17, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 8 [1, 5, 7, 9, 10, 14, 17, 19] [1, 5, 7, 14] [9, 10, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 7, 8, 14, 16, 18] [0, 2, 9, 10, 12, 17, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 8 [9, 10, 17, 19] [19] [9, 10, 17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 16, 18, 19] [1, 2, 7, 9, 10, 14, 17] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 1 [2, 3, 5, 7, 9, 17, 19] [5, 7, 9, 19] [2, 3, 17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 8, 16, 17, 21] [1, 5, 7, 9, 10, 18, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 10, 20] [4, 6, 18, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 8, 9, 16, 18, 21, 22] [0, 1, 2, 7, 10, 14, 17, 19, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 6, 18, 22] [22] [4, 6, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 12, 16, 18, 21] [1, 2, 7, 10, 14, 17, 19, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [9, 19] [9] [19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 16, 18, 19] [1, 2, 9, 10, 14, 17] (by decide)
            exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 8, 16, 17, 19, 21] [1, 2, 4, 6, 7, 9, 10, 14, 18] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 4, 6, 9, 18, 20, 22] [10, 21] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 9, 12, 16, 17, 18, 20, 22] [1, 2, 8, 10, 14, 19, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [10, 21] [21] [10] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 9, 12, 16, 17, 21, 22] [1, 2, 8, 10, 14, 19, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 5, 14, 17, 21] [19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 16, 17, 18, 21, 22] [0, 2, 8, 10, 12, 19, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 6, 10, 18, 20] [4, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 7, 8, 9, 16, 17, 21, 22] [0, 1, 2, 6, 10, 14, 18, 19, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 22] [22] [4] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 18, 21] [1, 2, 10, 14, 19, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [5, 7, 9, 17] [19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 16, 18, 19] [1, 5, 7, 9, 10, 14, 17] (by decide)
          exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 7, 8, 9, 12, 16, 17, 21, 22] [1, 4, 6, 10, 14, 18, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 0 [2, 4] [2] [4] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 15, 16, 17, 19] [5] [15, 16, 17, 19] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 7, 14, 17, 19, 21] [8, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 7, 9, 14, 16, 17, 19, 21, 22] [0, 2, 5, 6, 8, 10, 12, 18, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 14, 17, 21] [8, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 20, 22] [1, 2, 5, 6, 10, 14, 17, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 6 [8, 19] [19] [8] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 9, 16, 19, 22] [1, 2, 5, 7, 8, 10, 14, 17, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 6, 10, 20] [4, 18, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 21, 22] [0, 1, 2, 5, 6, 7, 10, 14, 17, 19, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 18, 22] [18] [4, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 16, 17, 18, 19] [1, 2, 4, 6, 8, 10, 14, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 22] [22] [4] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 8, 9, 12, 16, 18, 21] [1, 2, 5, 7, 10, 14, 17, 19, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 9, 10, 18, 20, 21, 22] [4, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 16, 19] [0, 1, 2, 5, 8, 9, 10, 14, 17, 18, 20, 21, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 6, 10, 20] [4, 9, 18, 21, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 21, 22] [0, 1, 2, 5, 6, 7, 10, 14, 17, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [4, 9, 18, 21, 22] [18, 21] [4, 9, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 8, 9, 16, 20, 22] [1, 2, 5, 7, 10, 14, 17, 18, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [4, 9, 22] [22] [4, 9] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 8, 9, 12, 16, 18, 21] [1, 2, 5, 7, 10, 14, 17, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 9, 10, 18, 20, 21, 22] [4, 7, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 16, 19] [0, 1, 2, 5, 8, 9, 10, 14, 18, 20, 21, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 5 [4, 7, 19] [19] [4, 7] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 9, 16, 18, 22] [1, 2, 5, 8, 10, 14, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [7, 9] [5, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 16, 17, 19] [1, 7, 8, 9, 10, 14, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 17, 19] [17, 19] [5] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 7, 9, 16, 22] [1, 6, 8, 10, 14, 17, 18, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 7, 8, 9, 18, 20, 21] [10, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 6, 7, 8, 9, 12, 16, 18, 20, 21, 22] [1, 4, 5, 10, 14, 17, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [10, 17, 19] [17, 19] [10] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 16, 17, 19, 22] [1, 5, 6, 8, 10, 14, 18, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 7, 8, 9, 18, 20, 21] [4, 5, 10, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 6, 7, 8, 9, 12, 18, 20, 21, 22] [1, 4, 5, 10, 14, 17, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 10, 17, 19] [17, 19] [4, 5, 10] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 17, 19, 22] [1, 5, 6, 8, 10, 14, 18, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 14, 19, 21] [5, 17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 6, 9, 14, 16, 18, 19, 21, 22] [0, 2, 5, 7, 8, 10, 12, 17, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 4 [8, 18] [8] [18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 2, 4, 8, 10, 14, 21] (by decide)
            exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 7, 16, 18, 19] [1, 2, 5, 6, 8, 10, 14, 17, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 2 [15, 16, 17, 19] [15] [16, 17, 19] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 7, 14, 17, 19, 21] [8, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 7, 9, 14, 16, 17, 19, 21, 22] [0, 2, 5, 6, 8, 10, 12, 15, 18, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 14, 17, 21] [8, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 20, 22] [1, 2, 5, 6, 10, 14, 15, 17, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 6 [8, 19] [19] [8] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 9, 16, 19, 22] [1, 2, 5, 7, 8, 10, 14, 15, 17, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 6, 10, 20] [4, 18, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 21, 22] [0, 1, 2, 5, 6, 7, 10, 14, 15, 17, 19, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 18, 22] [18] [4, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 16, 17, 18, 19] [1, 2, 4, 6, 8, 10, 14, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 22] [22] [4] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 8, 9, 12, 16, 18, 21] [1, 2, 5, 7, 10, 14, 15, 17, 19, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 9, 10, 18, 20, 21, 22] [4, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 16, 19] [0, 1, 2, 5, 8, 9, 10, 14, 15, 17, 18, 20, 21, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 6, 10, 20] [4, 9, 18, 21, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 21, 22] [0, 1, 2, 5, 6, 7, 10, 14, 15, 17, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [4, 9, 18, 21, 22] [18, 21] [4, 9, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 8, 9, 16, 20, 22] [1, 2, 5, 7, 10, 14, 15, 17, 18, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [4, 9, 22] [22] [4, 9] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 8, 9, 12, 16, 18, 21] [1, 2, 5, 7, 10, 14, 15, 17, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 9, 10, 18, 20, 21, 22] [4, 7, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 16, 19] [0, 1, 2, 5, 8, 9, 10, 14, 15, 18, 20, 21, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 5 [4, 7, 19] [19] [4, 7] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 9, 16, 18, 22] [1, 2, 5, 8, 10, 14, 15, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [7, 9] [5, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 16, 17, 19] [1, 7, 8, 9, 10, 14, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 17, 19] [17, 19] [5] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 7, 9, 16, 22] [1, 6, 8, 10, 14, 17, 18, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 7, 8, 9, 18, 20, 21] [10, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 6, 7, 8, 9, 12, 16, 18, 20, 21, 22] [1, 4, 5, 10, 14, 17, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [10, 17, 19] [17, 19] [10] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 16, 17, 19, 22] [1, 5, 6, 8, 10, 14, 18, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21] [10] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21, 22] [1, 2, 10, 14, 15, 16] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 14, 19, 21] [5, 17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 6, 9, 14, 16, 18, 19, 21, 22] [0, 2, 5, 7, 8, 10, 12, 15, 17, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 4 [8, 18] [8] [18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 2, 4, 8, 10, 14, 21] (by decide)
            exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 7, 16, 18, 19] [1, 2, 5, 6, 8, 10, 14, 15, 17, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 2 [16, 17, 19] [16] [17, 19] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 8, 10, 18, 20, 21] [7, 9, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 9, 12, 15, 17, 19, 22] [1, 2, 6, 8, 10, 14, 16, 18, 20, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [7, 9, 17, 19] [7] [9, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 15, 17, 18, 19, 21, 22] [0, 2, 7, 8, 10, 12, 16, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [9, 17, 19] [9] [17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 7, 8, 14, 15, 17, 19, 21] [0, 2, 9, 10, 12, 16] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 5, 14, 21] [17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 15, 18, 21, 22] [0, 2, 7, 8, 10, 12, 16, 17, 19, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 18 [17, 19] [19] [17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 9, 15, 18, 19, 22] [1, 2, 5, 7, 8, 10, 14, 16, 17, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 4, 9, 20, 22] [7, 8, 10, 18, 19, 21] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 9, 12, 15, 20, 22] [1, 2, 7, 8, 10, 14, 16, 17, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 5 [7, 8, 10, 18, 19, 21] [7, 8, 10, 19, 21] [18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 15, 17, 18] [1, 2, 5, 7, 8, 10, 14, 16, 19, 21] (by decide)
            exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 9, 15, 19, 22] [1, 2, 5, 8, 10, 14, 16, 18, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 2 [17, 19] [17] [19] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 5, 14, 19, 21] [17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 16, 18, 19, 21, 22] [0, 2, 7, 8, 10, 12, 17, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 4, 7, 8, 9, 19, 20, 21, 22] [10, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 8, 9, 12, 16, 19, 20, 21, 22] [1, 2, 6, 10, 14, 17, 18] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [5] [7, 9, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 9, 16, 19, 22] [1, 5, 8, 10, 14, 18, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 14 [7, 9, 17, 19] [7, 9, 19] [17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 7, 9, 10, 14, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 7, 8, 14, 19, 21] [17, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 2, 4, 7, 8, 10, 14, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 10, 18, 20, 21] [4, 9, 19, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 9, 16, 19, 22] [0, 1, 2, 8, 10, 14, 17, 18, 20, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [4, 9, 19, 22] [4] [9, 19, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 7, 9, 12, 16, 19, 22] [1, 4, 10, 14, 17, 18] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [9, 19, 22] [22] [9, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 12, 16, 18, 21] [1, 2, 10, 14, 17, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 4, 6, 18, 22] [9, 10, 20, 21] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 12, 16, 18, 22] [1, 2, 9, 10, 14, 17, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [9, 10, 20, 21] [10, 20] [9, 21] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 8, 9, 12, 16, 18, 21, 22] [1, 7, 10, 14, 17, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [9, 21] [21] [9] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 8, 9, 12, 16, 18, 20, 22] [1, 7, 10, 14, 17, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 21 [1, 5, 7, 14, 17, 19] [1, 5, 7, 14] [17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 7, 8, 14, 16, 18, 21] [0, 2, 9, 10, 12, 17, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 21 [17, 19] [19] [17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 16, 18, 19, 21] [1, 2, 7, 9, 10, 14, 17] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 8, 17, 19, 20, 21] [7, 9, 10, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 6, 8, 14, 16, 17, 19, 20, 21] [0, 2, 4, 5, 7, 9, 10, 12, 18] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 16 [7, 9, 10, 18] [7, 9, 18] [10] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 16, 18, 22] [1, 6, 8, 10, 14, 17, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 8, 17, 19, 20, 21] [4, 5, 7, 9, 10, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 6, 8, 14, 17, 19, 20, 21] [0, 2, 4, 5, 7, 9, 10, 12, 18] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 7, 9, 10, 18] [7, 9, 18] [4, 5, 10] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 18, 22] [1, 6, 8, 10, 14, 17, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 14, 19, 21] [8, 17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 16, 19, 21, 22] [0, 2, 7, 8, 10, 12, 17, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 8 [1, 5, 7, 9, 10, 14, 17, 19] [1, 5, 7, 14] [9, 10, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 7, 8, 14, 16, 18] [0, 2, 9, 10, 12, 17, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 8 [9, 10, 17, 19] [19] [9, 10, 17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 16, 18, 19] [1, 2, 7, 9, 10, 14, 17] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 1 [2, 3, 5, 7, 9, 17, 19] [5, 7, 9, 19] [2, 3, 17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 8, 16, 17, 21] [1, 5, 7, 9, 10, 18, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 10, 20] [4, 6, 18, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 8, 9, 16, 18, 21, 22] [0, 1, 2, 7, 10, 14, 17, 19, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 6, 18, 22] [22] [4, 6, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 12, 16, 18, 21] [1, 2, 7, 10, 14, 17, 19, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [9, 19] [9] [19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 16, 18, 19] [1, 2, 9, 10, 14, 17] (by decide)
            exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 8, 16, 17, 19, 21] [1, 2, 4, 6, 7, 9, 10, 14, 18] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 4, 6, 9, 18, 20, 22] [10, 21] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 9, 12, 16, 17, 18, 20, 22] [1, 2, 8, 10, 14, 19, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [10, 21] [21] [10] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 9, 12, 16, 17, 21, 22] [1, 2, 8, 10, 14, 19, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 5, 14, 17, 21] [19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 16, 17, 18, 21, 22] [0, 2, 8, 10, 12, 19, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 6, 10, 18, 20] [4, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 7, 8, 9, 16, 17, 21, 22] [0, 1, 2, 6, 10, 14, 18, 19, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 22] [22] [4] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 18, 21] [1, 2, 10, 14, 19, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [5, 7, 9, 17] [19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 16, 18, 19] [1, 5, 7, 9, 10, 14, 17] (by decide)
          exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 7, 8, 9, 12, 16, 17, 21, 22] [1, 4, 6, 10, 14, 18, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 15, 16, 17, 19] [5] [15, 16, 17, 19] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 7, 14, 17, 19, 21] [8, 18] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 7, 9, 14, 16, 17, 19, 21, 22] [0, 2, 5, 6, 8, 10, 12, 18, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 14, 17, 21] [8, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 20, 22] [1, 2, 5, 6, 10, 14, 17, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 6 [8, 19] [19] [8] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 9, 16, 19, 22] [1, 2, 5, 7, 8, 10, 14, 17, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 6, 10, 20] [4, 18, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 21, 22] [0, 1, 2, 5, 6, 7, 10, 12, 14, 17, 19, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 18, 22] [18] [4, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 16, 17, 18, 19] [1, 2, 4, 6, 8, 10, 14, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 22] [22] [4] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 8, 9, 16, 18, 21] [1, 2, 5, 7, 10, 14, 17, 19, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 9, 10, 18, 20, 21, 22] [4, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 16, 19] [0, 1, 2, 5, 8, 9, 10, 12, 14, 17, 18, 20, 21, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 6, 10, 20] [4, 9, 18, 21, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 21, 22] [0, 1, 2, 5, 6, 7, 10, 12, 14, 17, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [4, 9, 18, 21, 22] [18, 21] [4, 9, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 8, 9, 16, 20, 22] [1, 2, 5, 7, 10, 14, 17, 18, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [4, 9, 22] [22] [4, 9] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 8, 9, 16, 18, 21] [1, 2, 5, 7, 10, 14, 17, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 9, 10, 18, 20, 21, 22] [4, 7, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 16, 19] [0, 1, 2, 5, 8, 9, 10, 12, 14, 18, 20, 21, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 5 [4, 7, 19] [19] [4, 7] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 9, 16, 18, 22] [1, 2, 5, 8, 10, 14, 19, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [7, 9] [5, 17, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 16, 17, 19] [1, 7, 8, 9, 10, 14, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 17, 19] [17, 19] [5] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 7, 9, 16, 22] [1, 6, 8, 10, 14, 17, 18, 19, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 7, 8, 9, 18, 20, 21] [10, 17, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 6, 7, 8, 9, 12, 16, 18, 20, 21, 22] [1, 4, 5, 10, 14, 17, 19] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 16 [10, 17, 19] [17, 19] [10] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 16, 17, 19, 22] [1, 5, 6, 8, 10, 14, 18, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 7, 8, 9, 18, 20, 21] [4, 5, 10, 17, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 6, 7, 8, 9, 12, 18, 20, 21, 22] [1, 4, 5, 10, 14, 17, 19] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 10, 17, 19] [17, 19] [4, 5, 10] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 17, 19, 22] [1, 5, 6, 8, 10, 14, 18, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 14, 19, 21] [5, 17] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 6, 9, 14, 16, 18, 19, 21, 22] [0, 2, 5, 7, 8, 10, 12, 17, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 4 [8, 18] [8] [18] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 2, 4, 8, 10, 14, 21] (by decide)
          exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 7, 16, 18, 19] [1, 2, 5, 6, 8, 10, 14, 17, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 2 [15, 16, 17, 19] [15] [16, 17, 19] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 7, 14, 17, 19, 21] [8, 18] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 7, 9, 14, 16, 17, 19, 21, 22] [0, 2, 5, 6, 8, 10, 12, 15, 18, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 14, 17, 21] [8, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 20, 22] [1, 2, 5, 6, 10, 14, 15, 17, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 6 [8, 19] [19] [8] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 9, 16, 19, 22] [1, 2, 5, 7, 8, 10, 14, 15, 17, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 6, 10, 20] [4, 18, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 21, 22] [0, 1, 2, 5, 6, 7, 10, 12, 14, 15, 17, 19, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 18, 22] [18] [4, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 16, 17, 18, 19] [1, 2, 4, 6, 8, 10, 14, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 22] [22] [4] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 8, 9, 16, 18, 21] [1, 2, 5, 7, 10, 14, 15, 17, 19, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 9, 10, 18, 20, 21, 22] [4, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 16, 19] [0, 1, 2, 5, 8, 9, 10, 12, 14, 15, 17, 18, 20, 21, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 6, 10, 20] [4, 9, 18, 21, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 9, 16, 18, 21, 22] [0, 1, 2, 5, 6, 7, 10, 12, 14, 15, 17, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [4, 9, 18, 21, 22] [18, 21] [4, 9, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 8, 9, 16, 20, 22] [1, 2, 5, 7, 10, 14, 15, 17, 18, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [4, 9, 22] [22] [4, 9] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 8, 9, 16, 18, 21] [1, 2, 5, 7, 10, 14, 15, 17, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 9, 10, 18, 20, 21, 22] [4, 7, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 16, 19] [0, 1, 2, 5, 8, 9, 10, 12, 14, 15, 18, 20, 21, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 5 [4, 7, 19] [19] [4, 7] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 9, 16, 18, 22] [1, 2, 5, 8, 10, 14, 15, 19, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [7, 9] [5, 17, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 16, 17, 19] [1, 7, 8, 9, 10, 14, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 17, 19] [17, 19] [5] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 7, 9, 16, 22] [1, 6, 8, 10, 14, 17, 18, 19, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 7, 8, 9, 18, 20, 21] [10, 17, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 6, 7, 8, 9, 12, 16, 18, 20, 21, 22] [1, 4, 5, 10, 14, 17, 19] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 16 [10, 17, 19] [17, 19] [10] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 16, 17, 19, 22] [1, 5, 6, 8, 10, 14, 18, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21] [10] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21, 22] [1, 2, 10, 14, 15, 16] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 14, 19, 21] [5, 17] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 6, 9, 14, 16, 18, 19, 21, 22] [0, 2, 5, 7, 8, 10, 12, 15, 17, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 4 [8, 18] [8] [18] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 2, 4, 8, 10, 14, 21] (by decide)
          exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 7, 16, 18, 19] [1, 2, 5, 6, 8, 10, 14, 15, 17, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 2 [16, 17, 19] [16] [17, 19] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 8, 10, 18, 20, 21] [7, 9, 17, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 9, 12, 15, 17, 19, 22] [1, 2, 6, 8, 10, 14, 16, 18, 20, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 16 [7, 9, 17, 19] [7] [9, 17, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 15, 17, 18, 19, 21, 22] [0, 2, 7, 8, 10, 12, 16, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 16 [9, 17, 19] [9] [17, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 7, 8, 14, 15, 17, 19, 21] [0, 2, 9, 10, 12, 16] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 5, 14, 21] [17, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 15, 18, 21, 22] [0, 2, 7, 8, 10, 12, 16, 17, 19, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 18 [17, 19] [19] [17] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 9, 15, 18, 19, 22] [1, 2, 5, 7, 8, 10, 14, 16, 17, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 4, 9, 20, 22] [7, 8, 10, 18, 19, 21] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 9, 15, 20, 22] [1, 2, 7, 8, 10, 14, 16, 17, 19, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 5 [7, 8, 10, 18, 19, 21] [7, 8, 10, 19, 21] [18] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 15, 17, 18] [1, 2, 5, 7, 8, 10, 14, 16, 19, 21] (by decide)
          exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 9, 15, 19, 22] [1, 2, 5, 8, 10, 14, 16, 18, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 2 [17, 19] [17] [19] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 5, 14, 19, 21] [17] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 16, 18, 19, 21, 22] [0, 2, 7, 8, 10, 12, 17, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 4, 7, 8, 9, 19, 20, 21, 22] [10, 18] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 8, 9, 16, 19, 20, 21, 22] [1, 2, 6, 10, 14, 17, 18] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [5] [7, 9, 17, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 9, 16, 19, 22] [1, 5, 8, 10, 14, 18, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 14 [7, 9, 17, 19] [7, 9, 19] [17] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 7, 9, 10, 14, 19] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 7, 8, 14, 19, 21] [17, 18] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 2, 4, 7, 8, 10, 14, 19, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 10, 18, 20, 21] [4, 9, 19, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 9, 16, 19, 22] [0, 1, 2, 8, 10, 12, 14, 17, 18, 20, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 17 [4, 9, 19, 22] [4] [9, 19, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 7, 9, 12, 16, 19, 22] [1, 4, 10, 14, 17, 18] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 17 [9, 19, 22] [22] [9, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 16, 18, 21] [1, 2, 10, 14, 17, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 4, 6, 18, 22] [9, 10, 20, 21] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 16, 18, 22] [1, 2, 9, 10, 14, 17, 19] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [9, 10, 20, 21] [10, 20] [9, 21] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 8, 9, 12, 16, 18, 21, 22] [1, 7, 10, 14, 17, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [9, 21] [21] [9] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 8, 9, 12, 16, 18, 20, 22] [1, 7, 10, 14, 17, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 21 [1, 5, 7, 14, 17, 19] [1, 5, 7, 14] [17, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 7, 8, 14, 16, 18, 21] [0, 2, 9, 10, 12, 17, 19] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 21 [17, 19] [19] [17] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 16, 18, 19, 21] [1, 2, 7, 9, 10, 14, 17] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 8, 17, 19, 20, 21] [7, 9, 10, 18] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 6, 8, 14, 16, 17, 19, 20, 21] [0, 2, 4, 5, 7, 9, 10, 12, 18] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 16 [7, 9, 10, 18] [7, 9, 18] [10] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 16, 18, 22] [1, 6, 8, 10, 14, 17, 19, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 8, 17, 19, 20, 21] [4, 5, 7, 9, 10, 18] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 6, 8, 14, 17, 19, 20, 21] [0, 2, 4, 5, 7, 9, 10, 12, 18] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 7, 9, 10, 18] [7, 9, 18] [4, 5, 10] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 18, 22] [1, 6, 8, 10, 14, 17, 19, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 14, 19, 21] [8, 17] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 16, 19, 21, 22] [0, 2, 7, 8, 10, 12, 17, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 8 [1, 5, 7, 9, 10, 14, 17, 19] [1, 5, 7, 14] [9, 10, 17, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 7, 8, 14, 16, 18] [0, 2, 9, 10, 12, 17, 19] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 8 [9, 10, 17, 19] [19] [9, 10, 17] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 16, 18, 19] [1, 2, 7, 9, 10, 14, 17] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 1 [2, 3, 5, 7, 9, 17, 19] [5, 7, 9, 19] [2, 3, 17] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 8, 16, 17, 21] [1, 5, 7, 9, 10, 18, 19] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 10, 20] [4, 6, 18, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 8, 9, 16, 18, 21, 22] [0, 1, 2, 7, 10, 12, 14, 17, 19, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 6, 18, 22] [22] [4, 6, 18] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 16, 18, 21] [1, 2, 7, 10, 14, 17, 19, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 17 [9, 19] [9] [19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 16, 18, 19] [1, 2, 9, 10, 14, 17] (by decide)
          exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 8, 16, 17, 19, 21] [1, 2, 4, 6, 7, 9, 10, 14, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 4, 6, 9, 18, 20, 22] [10, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 9, 16, 17, 18, 20, 22] [1, 2, 8, 10, 14, 19, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 7 [10, 21] [21] [10] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 9, 12, 16, 17, 21, 22] [1, 2, 8, 10, 14, 19, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 5, 14, 17, 21] [19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 5, 6, 9, 14, 16, 17, 18, 21, 22] [0, 2, 8, 10, 12, 19, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 6, 10, 18, 20] [4, 22] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 7, 8, 9, 16, 17, 21, 22] [0, 1, 2, 6, 10, 12, 14, 18, 19, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 22] [22] [4] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 21] [1, 2, 10, 14, 19, 22] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [5, 7, 9, 17] [19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 16, 18, 19] [1, 5, 7, 9, 10, 14, 17] (by decide)
        exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 7, 8, 9, 12, 16, 17, 21, 22] [1, 4, 6, 10, 14, 18, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 22 [6, 8, 18] [6] [8, 18] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 8, 14, 18, 21] [7, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 7, 9, 16, 17, 19, 22] [1, 2, 4, 8, 10, 14, 18, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 4 [7, 17, 19] [7] [17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 9, 14, 16, 17, 18, 19, 21, 22] [0, 2, 4, 7, 8, 10, 12, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 7, 15, 16, 17, 19] [5, 15] [7, 16, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 7, 9, 12, 16, 17, 19, 22] [1, 2, 5, 6, 8, 10, 14, 15, 18, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 2 [7, 16, 17, 19] [7] [16, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 9, 14, 16, 17, 18, 19, 21, 22] [0, 2, 7, 8, 10, 12, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 2 [16, 17, 19] [16] [17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 7, 9, 12, 15, 17, 19, 22] [1, 2, 5, 6, 8, 10, 14, 16, 18, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 4, 10, 20] [6, 18, 22] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 9, 16, 18, 21, 22] [0, 1, 2, 4, 7, 10, 12, 14, 17, 19, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 19 [6, 18, 22] [22] [6, 18] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 12, 16, 18, 21] [1, 2, 7, 10, 14, 17, 19, 22] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 5, 14, 21] [17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 9, 14, 16, 18, 21, 22] [0, 2, 4, 7, 8, 10, 12, 17, 19, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 4, 7, 8, 9, 20, 21, 22] [10, 18, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 8, 9, 12, 16, 20, 21, 22] [1, 2, 6, 10, 14, 17, 18, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [5] [7, 9, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 7, 9, 12, 16, 17, 19, 22] [1, 5, 6, 8, 10, 14, 18, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 14 [7, 9, 17, 19] [7, 9] [17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18, 19] [1, 7, 8, 9, 10, 14, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 14, 21] [8, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 9, 14, 16, 21, 22] [0, 2, 4, 7, 8, 10, 12, 17, 19, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 21 [1, 5, 7, 14, 17, 19] [1, 5, 14] [7, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 8, 14, 16, 18, 21] [0, 2, 4, 7, 9, 10, 12, 17, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [7, 8, 9, 20, 21] [6, 10, 17, 18, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 8, 9, 12, 16, 20, 21, 22] [1, 6, 10, 14, 17, 18, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 1 [2, 3, 5, 7, 9, 17, 19] [5] [2, 3, 7, 9, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 7, 9, 12, 16, 17, 19, 22] [1, 5, 6, 8, 10, 18, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 1 [2, 3, 7, 9, 17, 19] [7, 9] [2, 3, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18, 19] [1, 7, 8, 9, 10, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [7, 8, 9, 20, 21] [4, 5, 6, 10, 17, 18, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 8, 9, 12, 20, 21, 22] [1, 6, 10, 14, 17, 18, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 8 [1, 5, 7, 9, 10, 14, 17, 19] [1, 5, 14] [7, 9, 10, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 8, 14, 16, 18] [0, 2, 4, 7, 9, 10, 12, 17, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 0 [1, 2, 4, 6, 8, 18] [8, 18] [1, 2, 4, 6] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 7, 9, 16, 17, 19, 22] [0, 8, 10, 18, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [6] [0, 4, 9, 10, 18, 20, 21, 22] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 7, 16] [0, 1, 2, 4, 8, 9, 10, 12, 14, 17, 18, 19, 20, 21, 22] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 2 [17, 19] [17] [19] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 9, 10, 20, 21, 22] [4, 18, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 7, 16, 18, 19] [0, 1, 2, 8, 9, 10, 12, 14, 17, 20, 21, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 17 [4, 18, 19] [18] [4, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 7, 9, 16, 19, 22] [1, 2, 8, 10, 14, 17, 18, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 9, 10, 18, 20, 21, 22] [0, 9, 18, 20, 22] [4, 10, 21] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 7, 9, 12, 16, 18, 20, 22] [1, 4, 8, 10, 14, 17, 19, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [4, 10, 21] [10, 21] [4] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 9, 16, 18, 20, 22] [1, 2, 7, 10, 14, 17, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 4 [17, 19] [17] [19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 9, 16, 18, 21, 22] [1, 2, 4, 7, 10, 14, 17] (by decide)
          exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 9, 12, 16, 19, 22] [1, 2, 7, 8, 10, 14, 17, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 18 [17, 19] [17] [19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 2, 9, 10, 14, 19] (by decide)
        exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 8, 9, 12, 16, 17, 21, 22] [1, 2, 6, 10, 14, 18, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 22 [8, 18] [8] [18] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 14, 21] [8, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 8, 9, 16, 17, 19, 20, 22] [1, 2, 4, 6, 10, 14, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 14, 21] [5, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 8, 9, 16, 17, 19, 20, 22] [1, 2, 4, 6, 10, 14, 18, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 14, 21] [7, 8, 17, 18, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 8, 9, 16, 17, 19, 20, 22] [1, 2, 4, 10, 14, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [7] [5, 9, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 9, 12, 16, 17, 18, 19, 22] [1, 7, 8, 10, 14, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 7, 15, 16, 17, 19] [7] [5, 15, 16, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 9, 12, 16, 17, 18, 19, 22] [1, 2, 7, 8, 10, 14, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 1 [2, 3, 5, 7, 9, 17, 19] [7] [2, 3, 5, 9, 17, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 9, 12, 16, 17, 18, 19, 22] [1, 7, 8, 10, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 6 [8, 17, 19] [8] [17, 19] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_29405.split hV 9 [0, 4, 6, 8, 18] [18] [0, 4, 6, 8] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 9, 16, 17, 18, 19] [1, 2, 4, 6, 8, 10, 14, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 0 [1, 2, 4, 6, 8, 18] [18] [1, 2, 4, 6, 8] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 7, 9, 16, 17, 18, 19, 22] [1, 2, 4, 6, 8, 10, 14, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [18] [0, 4, 6, 10, 20, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 16, 17, 18, 19] [1, 2, 4, 6, 8, 10, 14, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [18] [0, 4, 6, 9, 10, 20, 21, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 16, 17, 18] [1, 2, 4, 6, 8, 10, 14, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 18 [5, 17, 19] [5] [17, 19] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_29405.split hV 4 [7, 8, 17, 18, 19] [7, 8, 17, 19] [18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 18] [1, 2, 4, 7, 8, 10, 14, 17, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 9, 17, 19] [5, 17] [9, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 7, 9, 12, 16, 18, 19, 22] [1, 5, 6, 8, 10, 14, 17, 21] (by decide)
            exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 9, 10, 14, 19] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 18 [17, 19] [17] [19] (by decide) (by decide) with hV | hV
          · rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [7, 8, 9, 19, 20, 21, 22] [0, 4, 10, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 8, 9, 16, 19, 20, 21, 22] [1, 2, 4, 6, 10, 14, 17, 18] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 4 [7, 8, 17, 18, 19] [7, 8, 19] [17, 18] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 2, 4, 7, 8, 10, 14, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 15, 16, 17, 19] [5, 15] [16, 17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 7, 9, 12, 16, 17, 18, 19, 22] [1, 2, 5, 6, 8, 10, 14, 15, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 2 [16, 17, 19] [16] [17, 19] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 7, 9, 12, 15, 17, 18, 19, 22] [1, 2, 5, 6, 8, 10, 14, 16, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 2 [17, 19] [19] [17] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 2, 9, 10, 14, 19] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 20, 21, 22] [0, 4, 10, 20] [6, 9, 21, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 9, 16, 21, 22] [0, 1, 2, 4, 7, 10, 12, 14, 17, 18, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [6, 9, 21, 22] [6] [9, 21, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 7, 16] [0, 1, 2, 4, 8, 9, 10, 12, 14, 17, 18, 19, 20, 21, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 7 [9, 21, 22] [21, 22] [9] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 12, 16, 18, 20] [1, 2, 7, 10, 14, 17, 21, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [0, 4, 10, 18, 20] [8, 9, 19, 21, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 7, 8, 9, 16, 19, 21, 22] [0, 1, 2, 4, 10, 12, 14, 17, 18, 20] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [8, 9, 19, 21, 22] [8, 19, 21] [9, 22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 9, 12, 16, 18, 22] [1, 2, 8, 10, 14, 17, 19, 21] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 17 [9, 22] [22] [9] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 12, 16, 18, 21] [1, 2, 10, 14, 17, 22] (by decide)
            rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 20, 22] [0, 4, 6, 10, 20] [22] (by decide) (by decide) with hV | hV
            · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 8, 9, 16, 17, 21, 22] [0, 1, 2, 4, 6, 7, 10, 12, 14, 18, 19, 20] (by decide)
            exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 12, 16, 18, 21] [1, 2, 7, 10, 14, 17, 19, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 20, 22] [0, 4, 6, 10, 20] [22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 8, 9, 16, 17, 21, 22] [0, 1, 2, 4, 6, 10, 12, 14, 18, 19, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 9, 17, 19] [5, 9, 17] [19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 12, 16, 18, 19, 22] [1, 5, 7, 8, 9, 10, 14, 17, 21] (by decide)
          exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 21] [1, 10, 14, 19, 22] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 6 [17, 19] [17] [19] (by decide) (by decide) with hV | hV
        · rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 17] [7, 8, 9, 10, 18, 19, 20, 21] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 6, 16, 17] [0, 1, 2, 4, 5, 7, 8, 9, 10, 12, 14, 18, 19, 20, 21, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 16 [7, 8, 9, 10, 18, 19, 20, 21] [7, 8, 9, 18, 19, 20, 21] [10] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 7, 8, 9, 16, 18, 19, 20, 21, 22] [1, 2, 4, 6, 10, 14, 17] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 4 [7, 8, 17, 18, 19] [7, 8, 18, 19] [17] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17] [1, 2, 4, 7, 8, 10, 14, 18, 19, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 15, 16, 17, 19] [5, 15] [16, 17, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 7, 9, 12, 16, 17, 19, 22] [1, 2, 5, 6, 8, 10, 14, 15, 18, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 2 [16, 17, 19] [16, 19] [17] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 15, 17] [1, 2, 9, 10, 14, 16, 19] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 4, 7, 8, 9, 18, 19, 20, 21, 22] [10] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 8, 9, 12, 16, 18, 19, 20, 21, 22] [1, 2, 6, 10, 14, 17] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [0, 4, 10, 20] [8, 9, 18, 19, 21, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 9, 16, 18, 21, 22] [0, 1, 2, 4, 10, 12, 14, 17, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 17 [8, 9, 18, 19, 21, 22] [8, 18, 21] [9, 19, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 9, 12, 16, 19, 22] [1, 2, 8, 10, 14, 17, 18, 21] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 17 [9, 19, 22] [22] [9, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 12, 16, 18, 21] [1, 2, 10, 14, 17, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 4, 6, 10, 18, 20] [9, 21, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 8, 9, 16, 17, 19, 21, 22] [0, 1, 2, 4, 6, 7, 10, 12, 14, 18, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 7 [9, 21, 22] [21, 22] [9] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 12, 16, 18, 20] [1, 2, 7, 10, 14, 17, 21, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 21 [1, 5, 7, 14, 17, 19] [1, 5, 7, 14] [17, 19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 7, 8, 14, 16, 18, 21] [0, 2, 4, 9, 10, 12, 17, 19] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 21 [17, 19] [19] [17] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 16, 18, 19, 21] [1, 2, 4, 7, 9, 10, 14, 17] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 9, 17, 19] [5, 9, 19] [17] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 8, 16, 17, 18, 21] [1, 5, 9, 10, 14, 19] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 7, 8, 9, 17, 18, 19, 20, 21] [4, 5, 10] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 6, 7, 8, 9, 17, 18, 19, 20, 21, 22] [1, 2, 4, 5, 10, 14] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 4, 10, 20] [6, 18, 22] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 9, 16, 18, 21, 22] [0, 1, 2, 4, 7, 10, 12, 14, 17, 19, 20] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 19 [6, 18, 22] [22] [6, 18] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 12, 16, 18, 21] [1, 2, 7, 10, 14, 17, 19, 22] (by decide)
          rcases PEqualNP.Outside.L_lib_29405.split hV 17 [9, 19] [9] [19] (by decide) (by decide) with hV | hV
          · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 8, 9, 16, 17, 21, 22] [1, 2, 4, 6, 7, 10, 14, 18, 19] (by decide)
          exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 8, 16, 17, 19, 21] [1, 2, 4, 6, 7, 9, 10, 14, 18] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 21 [1, 5, 7, 14, 17, 19] [1, 5, 7, 14, 17] [19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 7, 8, 14, 16, 17, 21] [0, 2, 4, 6, 9, 10, 12, 19] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 15, 16, 17, 19] [5, 15, 17] [16, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 9, 12, 16, 19, 22] [1, 2, 5, 7, 8, 10, 14, 15, 17, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 2 [16, 19] [16] [19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 9, 12, 15, 19, 22] [1, 2, 5, 7, 8, 10, 14, 16, 17, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 4, 6, 9, 18, 20, 22] [10, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 9, 12, 16, 17, 18, 20, 22] [1, 2, 8, 10, 14, 19, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 7 [10, 21] [21] [10] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 9, 12, 16, 17, 21, 22] [1, 2, 8, 10, 14, 19, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [0, 4, 9, 20, 22] [8, 10, 18, 19, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 9, 12, 16, 17, 20, 22] [1, 2, 8, 10, 14, 19, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 17 [8, 10, 18, 19, 21] [8, 18, 19, 21] [10] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 8, 16, 17, 18, 19, 21] [1, 2, 4, 6, 7, 10, 14] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 4, 6, 10, 20] [18, 22] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 8, 9, 16, 17, 21, 22] [0, 1, 2, 4, 6, 10, 12, 14, 19, 20] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 19 [18, 22] [18] [22] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 7, 8, 9, 16, 21, 22] [1, 2, 5, 10, 14, 17, 18, 19] (by decide)
        exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 18, 21] [1, 2, 10, 14, 19, 22] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 8, 14, 21] [17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 9, 16, 17, 18, 19, 22] [1, 2, 4, 6, 8, 10, 14, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 8, 14, 21] [7, 17, 18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 9, 16, 17, 18, 19, 22] [1, 2, 4, 8, 10, 14, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 4 [7, 17, 18, 19] [7] [17, 18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 9, 14, 16, 17, 18, 19, 21, 22] [0, 2, 4, 7, 8, 10, 12, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [9, 18, 19, 21, 22] [0, 4, 8, 10, 20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 9, 14, 16, 17, 18, 19, 21, 22] [0, 2, 4, 6, 7, 8, 10, 12, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 7, 9, 18, 19, 21] [8, 10, 17, 20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 6, 7, 9, 16, 18, 19, 21, 22] [0, 1, 2, 4, 5, 8, 10, 12, 14, 17, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 7, 9, 18, 19, 21] [4, 5, 8, 10, 17, 20] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 6, 7, 9, 18, 19, 21, 22] [0, 1, 2, 4, 5, 8, 10, 12, 14, 17, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 4 [17, 18, 19] [17] [18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 7, 9, 16, 18, 19, 22] [0, 1, 2, 4, 8, 10, 12, 14, 17, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 6 [17, 19] [17] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17] [1, 2, 4, 8, 10, 14, 18, 19, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 7, 15, 16, 17, 19] [5, 7, 15, 17] [16, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 9, 12, 16, 19, 22] [1, 2, 5, 7, 8, 10, 14, 15, 17, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 2 [16, 19] [16] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 9, 12, 15, 19, 22] [1, 2, 7, 8, 10, 14, 16, 17, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 4, 6, 9, 18, 20, 22] [10, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 9, 12, 16, 17, 18, 20, 22] [1, 2, 8, 10, 14, 19, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 7 [10, 21] [21] [10] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 7, 9, 12, 16, 17, 21, 22] [1, 2, 8, 10, 14, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 4, 6, 10, 20] [18, 22] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 8, 9, 16, 17, 18, 21, 22] [0, 1, 2, 4, 6, 10, 12, 14, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 19 [18, 22] [22] [18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 18, 21] [1, 2, 10, 14, 19, 22] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 10, 20] [0, 4, 8, 20] [10] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 8, 9, 12, 16, 17, 20, 21, 22] [1, 2, 7, 10, 14, 18, 19] (by decide)
      exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 7, 8, 9, 12, 16, 20, 22] [1, 2, 5, 10, 14, 17, 18, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 12 [6, 8, 18] [6] [8, 18] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 8, 14, 18, 21] [7, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 6, 7, 9, 12, 16, 17, 19, 22] [1, 2, 4, 8, 10, 14, 18, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 5, 14] [17, 19, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 14, 16, 18] [0, 2, 4, 7, 9, 10, 12, 17, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 18 [17, 19, 21] [21] [17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 6, 9, 12, 16, 18, 21, 22] [1, 2, 4, 7, 8, 10, 14, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 14] [8, 17, 19, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 14, 16] [0, 2, 4, 7, 9, 10, 12, 17, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 6 [8, 17, 19, 21] [21] [8, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 6, 9, 12, 16, 21, 22] [1, 2, 4, 7, 8, 10, 14, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 21 [1, 5, 7, 14, 17, 19] [1, 5, 14] [7, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 8, 14, 16, 18, 21] [0, 2, 4, 7, 9, 10, 12, 17, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [5] [7, 9, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 7, 9, 12, 16, 17, 19, 22] [1, 5, 6, 8, 10, 14, 18, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 14 [7, 9, 17, 19] [7] [9, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 6, 9, 12, 16, 17, 18, 19, 22] [1, 7, 8, 10, 14, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 14 [9, 17, 19] [9] [17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 8, 16, 17, 19, 21] [1, 9, 10, 14] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 10, 20] [4, 6, 18, 22] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 8, 9, 16, 18, 21, 22] [0, 1, 7, 10, 12, 14, 17, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 6, 18, 22] [4] [6, 18, 22] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 7, 16, 17, 19] [0, 6, 8, 10, 12, 18, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 19 [6, 18, 22] [22] [6, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 12, 16, 18, 21] [1, 7, 10, 14, 17, 19, 22] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 4, 7, 8, 9, 20, 21, 22] [10, 18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 5, 7, 8, 9, 12, 16, 20, 21, 22] [1, 6, 10, 14, 17, 18, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [7, 8, 9, 20, 21] [6, 10, 17, 18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 8, 9, 12, 16, 20, 21, 22] [1, 6, 10, 14, 17, 18, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 1 [2, 3, 5, 7, 9, 17, 19] [5] [2, 3, 7, 9, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 7, 9, 12, 16, 17, 19, 22] [1, 5, 6, 8, 10, 18, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 1 [2, 3, 7, 9, 17, 19] [7, 9] [2, 3, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18, 19] [1, 7, 8, 9, 10, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [7, 8, 9, 20, 21] [4, 5, 6, 10, 17, 18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 8, 9, 12, 20, 21, 22] [1, 6, 10, 14, 17, 18, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 8 [1, 5, 7, 9, 10, 14, 17, 19] [1, 5, 14] [7, 9, 10, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 8, 14, 16, 18] [0, 2, 4, 7, 9, 10, 12, 17, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 4 [7, 17, 19] [7] [17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18, 19] [1, 2, 4, 7, 8, 10, 14, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 6, 7, 8, 15, 16, 17, 18, 19] [7, 8] [5, 6, 15, 16, 17, 18, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18, 19] [1, 2, 7, 8, 10, 14, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 6, 15, 16, 17, 18, 19] [18] [5, 6, 15, 16, 17, 19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 6, 7, 9, 12, 16, 17, 19, 22] [1, 2, 8, 10, 14, 18, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 22 [4, 6, 8, 18] [4] [6, 8, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 7, 9, 16, 17, 19, 22] [0, 6, 8, 10, 12, 18, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [4] [0, 6, 9, 10, 18, 20, 21, 22] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 7, 16, 17] [0, 6, 8, 10, 12, 18, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 6, 9, 10, 18, 20, 21, 22] [6] [0, 9, 10, 18, 20, 21, 22] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 7, 16] [0, 1, 2, 4, 8, 9, 10, 12, 14, 17, 18, 19, 20, 21, 22] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 9 [0, 4, 6, 8, 18] [4] [0, 6, 8, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 7, 9, 16, 17, 19] [0, 6, 8, 10, 12, 18, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 0 [1, 2, 4, 6, 8, 18] [8] [1, 2, 4, 6, 18] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 7, 16, 17, 18, 19] [0, 8, 10, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [4] [0, 8, 9, 10, 18, 19, 20, 21, 22] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 16, 17] [0, 6, 8, 10, 12, 18, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 4 [17, 19] [17] [19] (by decide) (by decide) with hV | hV
      · rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 8, 9, 10, 18, 19, 20, 21, 22] [0, 8, 9, 10, 20, 21, 22] [18, 19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 7, 16, 18, 19] [0, 1, 2, 4, 8, 9, 10, 12, 14, 17, 20, 21, 22] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 17 [18, 19] [18] [19] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 6, 7, 9, 12, 16, 19, 22] [1, 2, 4, 8, 10, 14, 17, 18, 21] (by decide)
        rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 9, 10, 18, 20, 21, 22] [0, 9, 18, 20, 22] [10, 21] (by decide) (by decide) with hV | hV
        · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 6, 7, 9, 12, 16, 18, 20, 22] [1, 2, 4, 8, 10, 14, 17, 19, 21] (by decide)
        exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 9, 16, 18, 20, 22] [1, 2, 4, 7, 10, 14, 17, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 9, 10, 18, 20, 21, 22] [0, 9, 18, 20, 22] [10, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 6, 7, 9, 12, 16, 17, 18, 20, 22] [1, 2, 4, 8, 10, 14, 19, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 7 [10, 21] [21] [10] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 6, 7, 9, 12, 16, 17, 21, 22] [1, 2, 4, 8, 10, 14, 19, 20] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 21 [7, 17, 19] [7, 17] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 8, 16, 17, 21] [1, 2, 4, 9, 10, 14, 19] (by decide)
      exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 8, 16, 19, 21] [0, 6, 7, 10, 12, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 12 [8, 18] [8] [18] (by decide) (by decide) with hV | hV
    · rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 5, 14, 17] [19, 21] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 14, 16, 17, 18] [0, 8, 10, 12, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 18 [19, 21] [21] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 7, 8, 9, 12, 16, 17, 19, 20, 22] [1, 2, 4, 6, 10, 14, 18, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 21 [1, 5, 7, 14, 17, 19] [1, 5, 7, 14, 17] [19] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 7, 8, 14, 16, 17, 21] [0, 2, 4, 6, 9, 10, 12, 18, 19] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 9 [0, 4, 6, 8, 18] [4, 6, 18] [0, 8] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 9, 16, 17, 18, 19] [0, 8, 10, 12, 21] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 9 [0, 8] [8] [0] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 8, 9, 16, 17, 21] [0, 1, 2, 4, 6, 10, 12, 14, 18, 19, 20, 22] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [4, 6, 10, 18, 20, 22] [0] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 7, 8, 9, 12, 16, 17, 21] [1, 2, 4, 6, 10, 14, 18, 19, 20, 22] (by decide)
      rcases PEqualNP.Outside.L_lib_29405.split hV 22 [4, 6, 8, 18] [4, 6, 18] [8] (by decide) (by decide) with hV | hV
      · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 9, 16, 17, 18, 19, 22] [0, 8, 10, 12, 21] (by decide)
      exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 8, 9, 16, 17, 21, 22] [0, 1, 2, 4, 6, 10, 12, 14, 18, 19] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 8, 14, 21] [17, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 7, 9, 12, 16, 17, 18, 19, 22] [1, 2, 4, 6, 8, 10, 14, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 6 [17, 19] [17] [19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17] [0, 8, 10, 12, 18, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 9, 18, 20, 22] [4, 6, 10, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 7, 9, 12, 16, 17, 18, 20, 22] [1, 2, 4, 6, 8, 10, 14, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 7 [4, 6, 10, 21] [4, 6] [10, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 16, 17] [0, 8, 10, 12, 18, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 7 [10, 21] [21] [10] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 5, 7, 9, 12, 16, 17, 18, 21, 22] [1, 2, 4, 6, 8, 10, 14, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 21 [1, 5, 7, 14, 17, 19] [1, 5, 7, 14, 17] [19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 7, 8, 14, 16, 17, 21] [0, 2, 4, 6, 9, 10, 12, 19] (by decide)
    exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 16, 17, 19, 21] [0, 7, 10, 12, 18] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 10 [5, 17, 19] [5] [17, 19] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 7, 14, 17, 19, 21] [8, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 1, 3, 4, 7, 9, 12, 14, 16, 17, 19, 21, 22] [5, 6, 8, 10, 18, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 14, 17] [8, 19, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 14, 16, 17] [0, 2, 4, 8, 10, 12, 18, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 6 [8, 19, 21] [19, 21] [8] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 6, 9, 12, 16, 19, 21, 22] [5, 7, 8, 10, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [6, 10, 20] [0, 4, 18, 22] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 8, 9, 12, 16, 18, 21, 22] [5, 6, 7, 10, 17, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 18, 22] [18] [0, 4, 22] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 7, 16, 17, 18, 19] [1, 2, 4, 6, 8, 10, 14, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 22] [22] [0, 4] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 6, 8, 9, 12, 16, 18, 21] [5, 7, 10, 17, 19, 22] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [7, 9, 17, 18, 19, 20] [6, 8, 10, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 16, 17, 18, 19, 20, 22] [5, 6, 8, 10, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 8, 10, 21] [21] [6, 8, 10] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 9, 12, 16, 21, 22] [5, 7, 8, 10, 17, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [8, 9, 10, 18, 20, 21, 22] [0, 4, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 6, 7, 12, 16, 19] [5, 8, 9, 10, 17, 18, 20, 21, 22] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 14, 19, 21] [5, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 1, 3, 4, 6, 9, 12, 14, 16, 18, 19, 21, 22] [5, 7, 8, 10, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 4 [8, 18] [8] [18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 2, 4, 8, 10, 14, 21] (by decide)
    exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 7, 9, 12, 16, 18, 19, 22] [5, 6, 8, 10, 17, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 10 [17, 19] [17] [19] (by decide) (by decide) with hV | hV
  · rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 5, 14, 19, 21] [17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 1, 3, 5, 6, 9, 12, 14, 16, 18, 19, 21, 22] [7, 8, 10, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 5 [0, 4, 7, 8, 9, 10, 18, 19, 20, 21, 22] [0, 4, 7, 8, 9, 19, 20, 21, 22] [10, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 5, 7, 8, 9, 12, 16, 19, 20, 21, 22] [6, 10, 17, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [5] [7, 9, 17, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 6, 7, 9, 12, 16, 19, 22] [1, 5, 8, 10, 14, 18, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 14 [7, 9, 17, 19] [7, 9, 19] [17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 7, 9, 10, 14, 19] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 4 [1, 7, 8, 14, 17, 18, 19, 21] [1, 7, 8, 14, 19, 21] [17, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 16, 17, 18] [1, 2, 4, 7, 8, 10, 14, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 17 [0, 4, 8, 9, 10, 18, 19, 20, 21, 22] [0, 10, 20] [4, 8, 9, 18, 19, 21, 22] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 8, 9, 16, 18, 21, 22] [0, 1, 10, 12, 14, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 17 [4, 8, 9, 18, 19, 21, 22] [4, 8, 18, 21] [9, 19, 22] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 7, 9, 12, 16, 19, 22] [1, 4, 8, 10, 14, 17, 18, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 17 [9, 19, 22] [22] [9, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 12, 16, 18, 21] [1, 10, 14, 17, 22] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 4, 6, 18, 22] [9, 10, 20, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 5, 6, 7, 12, 16, 18, 22] [1, 9, 10, 14, 17, 19] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 7 [9, 10, 20, 21] [10, 20] [9, 21] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 8, 9, 12, 16, 18, 21, 22] [1, 7, 10, 14, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 7 [9, 21] [21] [9] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 6, 8, 9, 12, 16, 18, 20, 22] [1, 7, 10, 14, 17, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 21 [1, 5, 7, 14, 17, 19] [1, 5, 7, 14] [17, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 7, 8, 14, 16, 18, 21] [9, 10, 17, 19] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 21 [17, 19] [19] [17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 16, 18, 19, 21] [1, 7, 9, 10, 14, 17] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 16 [6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 8, 17, 19, 20, 21] [7, 9, 10, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 6, 8, 14, 16, 17, 19, 20, 21] [0, 2, 4, 5, 7, 9, 10, 12, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 16 [7, 9, 10, 18] [7, 9, 18] [10] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 16, 18, 22] [1, 6, 8, 10, 14, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 2 [5, 6, 7, 8, 15, 16, 17, 18, 19] [5, 7, 15, 18] [6, 8, 16, 17, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 4, 6, 8, 14, 16, 17, 19, 21] [0, 2, 5, 7, 9, 10, 12, 15, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 2 [6, 8, 16, 17, 19] [8, 16, 19] [6, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 15, 17, 18] [1, 2, 8, 10, 14, 16, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21] [6, 8, 17, 19, 20, 21] [4, 5, 7, 9, 10, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 6, 8, 14, 17, 19, 20, 21] [0, 2, 4, 5, 7, 9, 10, 12, 18] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 3 [4, 5, 7, 9, 10, 18] [7, 9, 18] [4, 5, 10] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 7, 9, 12, 18, 22] [1, 6, 8, 10, 14, 17, 19, 21] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 6 [1, 8, 14, 17, 19, 21] [1, 14, 19, 21] [8, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 1, 3, 5, 6, 9, 12, 14, 16, 19, 21, 22] [7, 8, 10, 17, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 8 [1, 5, 7, 9, 10, 14, 17, 19] [1, 5, 7, 14] [9, 10, 17, 19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [1, 3, 5, 6, 7, 8, 14, 16, 18] [9, 10, 17, 19] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 8 [9, 10, 17, 19] [19] [9, 10, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 6, 8, 16, 18, 19] [1, 7, 9, 10, 14, 17] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 1 [2, 3, 5, 7, 9, 17, 19] [5, 7, 9, 19] [2, 3, 17] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 6, 8, 16, 17, 21] [1, 5, 7, 9, 10, 18, 19] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [0, 10, 20] [4, 6, 18, 22] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 8, 9, 16, 18, 21, 22] [0, 1, 7, 10, 12, 14, 17, 19, 20] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 19 [4, 6, 18, 22] [22] [4, 6, 18] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 8, 9, 12, 16, 18, 21] [1, 7, 10, 14, 17, 19, 22] (by decide)
    rcases PEqualNP.Outside.L_lib_29405.split hV 17 [9, 19] [9] [19] (by decide) (by decide) with hV | hV
    · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 16, 18, 19] [1, 9, 10, 14, 17] (by decide)
    exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 5, 8, 16, 17, 19, 21] [1, 2, 4, 6, 7, 9, 10, 14, 18] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 7 [0, 4, 6, 9, 10, 18, 20, 21, 22] [0, 4, 6, 9, 18, 20, 22] [10, 21] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 5, 6, 7, 9, 12, 16, 17, 18, 20, 22] [8, 10, 19, 21] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 7 [10, 21] [21] [10] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 7, 9, 12, 16, 17, 21, 22] [8, 10, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 18 [1, 5, 14, 17, 19, 21] [1, 5, 14, 17, 21] [19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 1, 3, 5, 6, 9, 12, 14, 16, 17, 18, 21, 22] [8, 10, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 4, 6, 10, 18, 20, 22] [4, 6, 10, 18, 20] [0, 22] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 5, 7, 8, 9, 12, 16, 17, 21, 22] [4, 6, 10, 18, 19, 20] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 19 [0, 22] [22] [0] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 18, 21] [10, 19, 22] (by decide)
  rcases PEqualNP.Outside.L_lib_29405.split hV 14 [5, 7, 9, 17, 19] [5, 7, 9, 17] [19] (by decide) (by decide) with hV | hV
  · exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [0, 2, 3, 4, 6, 12, 16, 18, 19] [1, 5, 7, 9, 10, 14, 17] (by decide)
  exact PEqualNP.Outside.L_lib_29405.leaf hK hV 3 10 [3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 21, 22] [0, 1, 10, 12, 14, 19] (by decide)

end PEqualNP.Outside.L_lib_29405

theorem PEqualNP.Outside.L_lib_29405 : (let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 6], [6, 17], [7, 18], [8, 19], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [6, 7], [7, 8], [8, 9], [9, 10, 21], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := PEqualNP.Outside.L_lib_29405.main
