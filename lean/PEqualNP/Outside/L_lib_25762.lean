import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25762 :
    ∀ (R C : ℕ) (X : List (List ℕ)) (T2 : ℕ) (S2 : List ℕ) (U : List ℕ) (U0 : List (List ℕ)) (V : List (List (List ℕ))),
  let D : ℕ → ℕ → ℕ := fun i j => (X.getD i []).getD j 0
  let al : ℕ → ℕ → ℕ → ℕ → Bool := fun T i j t => T.testBit (3 * (i * C + j) + t)
  let one : (ℕ → ℕ → ℕ → Bool) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun a i0 j0 t0 i j t => if i = i0 ∧ j = j0 then decide (t = t0) else a i j t
  let solok : (ℕ → ℕ → ℕ → Bool) → ℕ → ℕ → Prop := fun a M A =>
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C →
       (D i j = 1 → M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = false) ∧
       (D i j = 2 → M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = true) ∧
       (D i j = 0 →
          (a i j 0 = true ∧ M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = false) ∨
          (a i j 1 = true ∧ M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = true) ∨
          (a i j 2 = true ∧ M.testBit (i * C + j) = true ∧ A.testBit (i * C + j) = true) ∨
          (a i j 0 = true ∧ a i j 1 = true ∧ a i j 2 = true ∧ M.testBit (i * C + j) = false ∧ A.testBit (i * C + j) = false))) ∧
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 2 < R → j + 2 < C →
       (M.testBit (i * C + j) != M.testBit ((i + 1) * C + (j + 1))) = (A.testBit (i * C + (j + 1)) != A.testBit ((i + 1) * C + j)))
  let l1ok : (ℕ → ℕ → ℕ → Bool) → ℕ → List ℕ → List (List ℕ) → Prop := fun a0 T S0 S =>
    (∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C → D i j = 0 →
       (al T i j 0 = true ∨ al T i j 1 = true ∨ al T i j 2 = true) ∧
       (∀ t : ℕ, t < 3 → al T i j t = true →
          a0 i j t = true ∧
          solok (one (al T) i j t) ((S.getD (3 * (i * C + j) + t) []).getD 0 0) ((S.getD (3 * (i * C + j) + t) []).getD 1 0))) ∧
    solok (al T) (S0.getD 0 0) (S0.getD 1 0)
  ((∀ i : ℕ, i < R → ∀ j : ℕ, j < C → i + 1 < R → j + 1 < C → D i j = 0 →
     (al T2 i j 0 = true ∨ al T2 i j 1 = true ∨ al T2 i j 2 = true) ∧
     (∀ t : ℕ, t < 3 → al T2 i j t = true →
        l1ok (one (al T2) i j t) (U.getD (3 * (i * C + j) + t) 0) (U0.getD (3 * (i * C + j) + t) []) (V.getD (3 * (i * C + j) + t) []))) ∧
  solok (al T2) (S2.getD 0 0) (S2.getD 1 0)) →
  let sol : (ℕ → ℕ → ℕ → Bool) → Prop := fun T =>
    ∃ m a : ℕ → ℕ → Bool,
      (∀ i j : ℕ, i + 1 < R → j + 1 < C →
         (D i j = 1 → m i j = true ∧ a i j = false) ∧
         (D i j = 2 → m i j = false ∧ a i j = true) ∧
         (D i j = 0 →
            (T i j 0 = true ∧ m i j = true ∧ a i j = false) ∨
            (T i j 1 = true ∧ m i j = false ∧ a i j = true) ∨
            (T i j 2 = true ∧ m i j = true ∧ a i j = true) ∨
            (T i j 0 = true ∧ T i j 1 = true ∧ T i j 2 = true ∧ m i j = false ∧ a i j = false))) ∧
      (∀ i j : ℕ, i + 2 < R → j + 2 < C → (m i j != m (i + 1) (j + 1)) = (a i (j + 1) != a (i + 1) j))
  ∀ L : ℕ → (ℕ → ℕ → ℕ → Bool) → Prop,
    (∀ T : ℕ → ℕ → ℕ → Bool, ((L 0 T) ↔ (sol T))) →
    (∀ (k : ℕ) (T : ℕ → ℕ → ℕ → Bool), ((L (k + 1) T) ↔
       (∃ T' : ℕ → ℕ → ℕ → Bool,
          (∀ i j t : ℕ, T' i j t = true → T i j t = true) ∧
          (∀ i j : ℕ, i + 1 < R → j + 1 < C → D i j = 0 → (T' i j 0 = true ∨ T' i j 1 = true ∨ T' i j 2 = true)) ∧
          sol T' ∧
          (∀ i j t : ℕ, i + 1 < R → j + 1 < C → t < 3 → D i j = 0 → T' i j t = true →
             L k (fun i' j' t' => if i' = i ∧ j' = j then decide (t' = t) else T' i' j' t'))))) →
    L 2 (fun _ _ _ => true) := by
  intro R C X T2 S2 U U0 V D al one solok l1ok h sol L h0 hstep
  have lift (T : ℕ→ℕ→ℕ→Bool) (M A : ℕ) (h : solok T M A) : sol T := by
    refine ⟨fun i j=>M.testBit (i*C+j),fun i j=>A.testBit (i*C+j),?_,?_⟩
    · intro i j hi hj
      exact h.1 i (by omega) j (by omega) hi hj
    · intro i j hi hj
      exact h.2 i (by omega) j (by omega) hi hj
  have transport (S T : ℕ→ℕ→ℕ→Bool)
      (e : ∀ i j t, i+1 < R → j+1 < C → D i j=0 → t < 3 → S i j t=T i j t)
      (hs : sol S) : sol T := by
    obtain ⟨m,a,h₁,h₂⟩ := hs
    refine ⟨m,a,?_,h₂⟩
    intro i j hi hj
    obtain ⟨f,g,k⟩ := h₁ i j hi hj
    refine ⟨f,g,?_⟩
    intro hd
    have hh := k hd
    rw [e i j 0 hi hj hd (by decide),e i j 1 hi hj hd (by decide),
      e i j 2 hi hj hd (by decide)] at hh
    exact hh
  apply (hstep 1 _).mpr
  refine ⟨al T2,by simp,?_,lift _ _ _ h.2,?_⟩
  · intro i j hi hj hd
    exact (h.1 i (by omega) j (by omega) hi hj hd).1
  · intro i j t hi hj ht hd ht2
    let x := 3*(i*C+j)+t
    have first := (h.1 i (by omega) j (by omega) hi hj hd).2 t ht ht2
    change l1ok (one (al T2) i j t) (U.getD x 0) (U0.getD x []) (V.getD x []) at first
    obtain ⟨first,base⟩ := first
    let T := al (U.getD x 0)
    let T' (a b k : ℕ) := if a+1 < R ∧ b+1 < C ∧ D a b=0 ∧ k < 3 then T a b k else false
    have tr (a b k : ℕ) (ha : a+1 < R) (hb : b+1 < C) (hd : D a b=0) (hk : k < 3) :
        T a b k=T' a b k := by simp [T',ha,hb,hd,hk]
    have props (a b : ℕ) (ha : a+1 < R) (hb : b+1 < C) (hd : D a b=0) :=
      first a (by omega) b (by omega) ha hb hd
    apply (hstep 0 (one (al T2) i j t)).mpr
    refine ⟨T',?_,?_,transport T T' tr (lift _ _ _ base),?_⟩
    · intro a b k hk
      by_cases hh : a+1 < R ∧ b+1 < C ∧ D a b=0 ∧ k < 3
      · obtain ⟨ha,hb,hd,hk'⟩ := hh
        have hx : T a b k=true := (tr a b k ha hb hd hk').trans hk
        exact ((props a b ha hb hd).2 k hk' hx).1
      · simp [T',hh] at hk
    · intro a b ha hb hd
      simpa only [←tr a b 0 ha hb hd (by decide),←tr a b 1 ha hb hd (by decide),
        ←tr a b 2 ha hb hd (by decide)] using (props a b ha hb hd).1
    · intro a b k ha hb hk hd hallow
      apply (h0 _).mpr
      have hx : T a b k=true := (tr a b k ha hb hd hk).trans hallow
      have hs := ((props a b ha hb hd).2 k hk hx).2
      apply transport (one T a b k) (one T' a b k) _ (lift _ _ _ hs)
      intro p q l hp hq hd hl
      change (if p=a ∧ q=b then decide (l=k) else T p q l)=
        (if p=a ∧ q=b then decide (l=k) else T' p q l)
      split
      · rfl
      · exact tr p q l hp hq hd hl
