import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24967_aux
open PEqualNP.UniformTemplate
theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4]


def Agree (Z : Nat → Nat → Prop) (x y : Nat) := ∀ s t, Z s t → x.testBit s = y.testBit t
lemma zeroA (Z : Nat → Nat → Prop) : Agree Z 0 0 := by intro s t _; simp
lemma readA {Z : Nat → Nat → Prop} {x y : List Nat} (h : List.Forall₂ (Agree Z) x y) (i : Nat) :
    Agree Z (getRel x i) (getRel y i) := by
  unfold getRel
  generalize i - 1 = k
  induction h generalizing k with
  | nil => simpa using zeroA Z
  | cons h ht ih =>
    cases k with
    | zero => simpa using h
    | succ k => simpa using ih k

end PEqualNP.Outside.L_lib_24967_aux
open PEqualNP.Outside.L_lib_24967_aux PEqualNP.UniformTemplate in
theorem PEqualNP.Outside.L_lib_24967 : ∀ (r n n' m m' : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (Z : ℕ → ℕ → Prop),
  PEqualNP.UniformTemplate.WellFormed r false rules = true →
  (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n' ^ r) →
  (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
    ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n' t a = PEqualNP.UniformTemplate.dig n' t b) ∧
     PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n' t a) (PEqualNP.UniformTemplate.dig n' t b))) →
  (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n' ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
  (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n' → ∃ v : ℕ, v < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
  ∀ k i s t : ℕ, Z s t → 1 ≤ i → i ≤ rules.length →
    Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0)) i) s = Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n' r m' rules k (rules.map fun _ => 0)) i) t := by

  intro r n n' m m' rules Z wf ran atom forth back
  have step : ∀ (P Q : List Nat), List.Forall₂ (Agree Z) P Q →
      List.Forall₂ (Agree Z) (PEqualNP.UniformTemplate.round n r m rules P)
        (PEqualNP.UniformTemplate.round n' r m' rules Q) := by
    intro P Q old
    have aux : ∀ (rs : List Rule) (j : Nat) (A B : List Nat),
        wfAux r rules.length false j rs = true → List.Forall₂ (Agree Z) A B →
        List.Forall₂ (Agree Z) (rs.foldl (fun c l => c ++ [evalRule n r m P c l]) A)
          (rs.foldl (fun c l => c ++ [evalRule n' r m' Q c l]) B) := by
      intro rs
      induction rs with
      | nil => intro j A B _ h; exact h
      | cons l rest ih =>
        intro j A B h cur
        rw [wfAux.eq_def, Bool.and_eq_true] at h
        apply ih (j+1) _ _ h.2
        apply List.rel_append cur
        apply List.Forall₂.cons _ List.Forall₂.nil
        intro s t z
        obtain ⟨hs,ht⟩ := ran s t z
        have valid := h.1
        cases l with
        | E a b =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
          simpa [evalRule,tb_maskOf,hs,ht] using (atom s t z a b valid.1.1 valid.1.2 valid.2.1 valid.2.2).2
        | eq a b =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
          have eq := (atom s t z a b valid.1.1 valid.1.2 valid.2.1 valid.2.2).1
          apply Bool.eq_iff_iff.mpr
          simpa [evalRule,tb_maskOf,hs,ht] using eq
        | lt a b => simp at valid
        | and i j => simp only [evalRule,Nat.testBit_and,readA cur i s t z,readA cur j s t z]
        | or i j => simp only [evalRule,Nat.testBit_or,readA cur i s t z,readA cur j s t z]
        | not i => simp [evalRule,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hs,ht,readA cur i s t z]
        | prev i => exact readA old i s t z
        | ex a i =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
          simp only [evalRule,tb_maskOf,hs,ht,decide_true,Bool.true_and]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true,List.mem_range]
          constructor
          · rintro ⟨v,hv,hbit⟩
            obtain ⟨w,hw,zz⟩ := forth s t z a v valid.1.1 valid.1.2 hv
            exact ⟨w,hw,(readA cur i _ _ zz).symm.trans hbit⟩
          · rintro ⟨w,hw,hbit⟩
            obtain ⟨v,hv,zz⟩ := back s t z a w valid.1.1 valid.1.2 hw
            exact ⟨v,hv,(readA cur i _ _ zz).trans hbit⟩
    exact aux rules 0 [] [] (Bool.and_eq_true_iff.mp wf).2 .nil
  have rounds : ∀ k (P Q : List Nat), List.Forall₂ (Agree Z) P Q →
      List.Forall₂ (Agree Z) (iter n r m rules k P) (iter n' r m' rules k Q) := by
    intro k
    induction k with
    | zero => intro P Q h; exact h
    | succ k ih => intro P Q h; exact ih _ _ (step P Q h)
  have init (rs : List Rule) : List.Forall₂ (Agree Z) (rs.map fun _ => 0) (rs.map fun _ => 0) := by
    induction rs with
    | nil => exact .nil
    | cons l ls ih => exact .cons (zeroA Z) ih
  intro k i s t z _ _
  exact readA (rounds k _ _ (init rules)) i s t z
