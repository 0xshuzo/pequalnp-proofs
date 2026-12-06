import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2727 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, let m := (3*n+3)/4
  ∃ a : Fin n → Fin 10 → Fin m, ∀ S : Finset (Fin n), 2*S.card ≤ n →
    S.card ≤ ((S.product (Finset.univ : Finset (Fin 10))).image
      (fun z => a z.1 z.2)).card) := by
  have key : ∀ n m : ℕ, 3 * n ≤ 4 * m → ∃ a : Fin n → Fin 10 → Fin m,
      ∀ S : Finset (Fin n), 2 * S.card ≤ n →
        S.card ≤ ((S.product (Finset.univ : Finset (Fin 10))).image (fun z => a z.1 z.2)).card := by
    intro n m hnm

    have hfact : ∀ k : ℕ, k ^ k ≤ 3 ^ k * k.factorial := by
      clear * -
      intro k
      have h1 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp k :=
        Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
      have h2 : Real.exp (k : ℝ) ≤ 3 ^ k := by
        rw [← Real.exp_one_pow]
        gcongr
        linarith [Real.exp_one_lt_d9]
      have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      have h3 : (k : ℝ) ^ k ≤ 3 ^ k * (k.factorial : ℝ) :=
        calc (k : ℝ) ^ k ≤ Real.exp k * k.factorial := (div_le_iff₀ hf).1 h1
          _ ≤ 3 ^ k * k.factorial := by gcongr
      exact_mod_cast h3

    have hchoose : ∀ N k : ℕ, N.choose k * k.factorial ≤ N ^ k := by
      clear * -
      intro N k
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow N k

    have hck : ∀ N k : ℕ, N.choose k * k ^ k ≤ 3 ^ k * N ^ k := by
      clear * - hfact hchoose
      intro N k
      calc N.choose k * k ^ k ≤ N.choose k * (3 ^ k * k.factorial) :=
            Nat.mul_le_mul_left _ (hfact k)
        _ = 3 ^ k * (N.choose k * k.factorial) := by ring
        _ ≤ 3 ^ k * N ^ k := Nat.mul_le_mul_left _ (hchoose N k)

    have hnum : ∀ s : ℕ, 2 ^ (11 * s + 12) * 3 ^ s ≤ 3 ^ (8 * s + 9) := by
      clear * -
      intro s
      induction s with
      | zero => norm_num
      | succ s ih =>
        calc 2 ^ (11 * (s + 1) + 12) * 3 ^ (s + 1) = 2 ^ (11 * s + 12) * 3 ^ s * 6144 := by ring
          _ ≤ 3 ^ (8 * s + 9) * 6144 := Nat.mul_le_mul_right _ ih
          _ ≤ 3 ^ (8 * s + 9) * 6561 := Nat.mul_le_mul_left _ (by norm_num)
          _ = 3 ^ (8 * (s + 1) + 9) := by ring

    have hsplit : ∀ s : ℕ, s ^ (10 * (s + 1)) ≤ s ^ s * (s + 1) ^ (s + 1) * s ^ (8 * s + 9) := by
      clear * -
      intro s
      calc s ^ (10 * (s + 1)) = s ^ s * s ^ (s + 1) * s ^ (8 * s + 9) := by ring
        _ ≤ s ^ s * (s + 1) ^ (s + 1) * s ^ (8 * s + 9) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ s) _))

    have hterm : ∀ n m s : ℕ, 3 * n ≤ 4 * m → 3 * s ≤ 2 * m →
        2 ^ (s + 1) * n.choose (s + 1) * m.choose s * s ^ (10 * (s + 1)) ≤ m ^ (10 * (s + 1)) := by
      clear * - hck hnum hsplit
      intro n m s hn hs
      have hA := hck n (s + 1)
      have hB := hck m s
      have hn' : 3 * n ≤ 2 * (2 * m) := by omega
      have h4 : (3 * n) ^ (s + 1) ≤ 2 ^ (s + 1) * (2 * m) ^ (s + 1) := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left hn' _
      refine le_of_mul_le_mul_left ?_ (show 0 < 3 ^ (8 * s + 9) by positivity)
      calc 3 ^ (8 * s + 9) * (2 ^ (s + 1) * n.choose (s + 1) * m.choose s * s ^ (10 * (s + 1)))
          ≤ 3 ^ (8 * s + 9) * (2 ^ (s + 1) * n.choose (s + 1) * m.choose s *
              (s ^ s * (s + 1) ^ (s + 1) * s ^ (8 * s + 9))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hsplit s))
        _ = 2 ^ (s + 1) * (n.choose (s + 1) * (s + 1) ^ (s + 1)) * (m.choose s * s ^ s) *
              (3 * s) ^ (8 * s + 9) := by ring
        _ ≤ 2 ^ (s + 1) * (3 ^ (s + 1) * n ^ (s + 1)) * (3 ^ s * m ^ s) * (2 * m) ^ (8 * s + 9) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hA) hB) (Nat.pow_le_pow_left hs _)
        _ = 2 ^ (s + 1) * (3 * n) ^ (s + 1) * 3 ^ s * m ^ s * (2 * m) ^ (8 * s + 9) := by ring
        _ ≤ 2 ^ (s + 1) * (2 ^ (s + 1) * (2 * m) ^ (s + 1)) * 3 ^ s * m ^ s * (2 * m) ^ (8 * s + 9) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ h4)))
        _ = 2 ^ (11 * s + 12) * 3 ^ s * m ^ (10 * (s + 1)) := by ring
        _ ≤ 3 ^ (8 * s + 9) * m ^ (10 * (s + 1)) := Nat.mul_le_mul_right _ (hnum s)

    have hgeom : ∀ (t : ℕ → ℕ) (M K : ℕ), (∀ s < K, 2 ^ (s + 1) * t s ≤ M) → 0 < M →
        ∑ s ∈ Finset.range K, t s < M := by
      clear * -
      intro t M K h hM
      have h2 : 2 ^ K * ∑ s ∈ Finset.range K, t s + M ≤ 2 ^ K * M := by
        induction K with
        | zero => simp
        | succ K ih =>
          have h1 := ih (fun s hs => h s (by omega))
          have h3 := h K (by omega)
          rw [Finset.sum_range_succ, pow_succ]
          rw [pow_succ] at h3
          nlinarith
      have h4 : 0 < 2 ^ K := by positivity
      nlinarith

    have hcard : ∀ (S : Finset (Fin n)) (T : Finset (Fin m)),
        (Fintype.piFinset (fun i : Fin n => if i ∈ S then Fintype.piFinset (fun _ : Fin 10 => T)
          else Finset.univ)).card = (T.card ^ 10) ^ S.card * (m ^ 10) ^ (n - S.card) := by
      clear * -
      intro S T
      rw [Fintype.card_piFinset, ← Finset.prod_mul_prod_compl S]
      have h1 : ∀ i ∈ S, (if i ∈ S then Fintype.piFinset (fun _ : Fin 10 => T)
          else (Finset.univ : Finset (Fin 10 → Fin m))).card = T.card ^ 10 := by
        intro i hi
        simp [hi]
      have h2 : ∀ i ∈ Sᶜ, (if i ∈ S then Fintype.piFinset (fun _ : Fin 10 => T)
          else (Finset.univ : Finset (Fin 10 → Fin m))).card = m ^ 10 := by
        intro i hi
        simp [Finset.mem_compl.1 hi]
      rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2, Finset.prod_const, Finset.prod_const,
        Finset.card_compl, Fintype.card_fin]
    by_contra hcon

    have hbad : ∀ a : Fin n → Fin 10 → Fin m, ∃ S : Finset (Fin n), 2 * S.card ≤ n ∧
        ((S.product (Finset.univ : Finset (Fin 10))).image (fun z => a z.1 z.2)).card < S.card := by
      clear * - hcon
      intro a
      simp_all

    have hsub : (Finset.univ : Finset (Fin n → Fin 10 → Fin m)) ⊆
        (Finset.range (n / 2)).biUnion (fun s =>
          (Finset.powersetCard (s + 1) (Finset.univ : Finset (Fin n))).biUnion (fun S =>
            (Finset.powersetCard s (Finset.univ : Finset (Fin m))).biUnion (fun T =>
              Fintype.piFinset (fun i : Fin n => if i ∈ S then Fintype.piFinset (fun _ : Fin 10 => T)
                else Finset.univ)))) := by
      clear * - hbad hnm
      intro a _
      obtain ⟨S, hS2, hlt⟩ := hbad a
      obtain ⟨T, hNT, -, hTc⟩ := Finset.exists_subsuperset_card_eq
        (Finset.subset_univ ((S.product (Finset.univ : Finset (Fin 10))).image (fun z => a z.1 z.2)))
        (n := S.card - 1) (by omega) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      rw [Finset.mem_biUnion]
      refine ⟨S.card - 1, Finset.mem_range.2 (by omega), ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTc⟩, ?_⟩
      rw [Fintype.mem_piFinset]
      intro i
      split_ifs with hi
      · rw [Fintype.mem_piFinset]
        intro j
        have hij : (i, j) ∈ S ×ˢ (Finset.univ : Finset (Fin 10)) :=
          Finset.mem_product.2 ⟨hi, Finset.mem_univ j⟩
        exact hNT (Finset.mem_image.2 ⟨(i, j), hij, rfl⟩)
      · exact Finset.mem_univ _

    have hle : (Finset.univ : Finset (Fin n → Fin 10 → Fin m)).card ≤
        ∑ s ∈ Finset.range (n / 2), n.choose (s + 1) * (m.choose s *
          ((s ^ 10) ^ (s + 1) * (m ^ 10) ^ (n - (s + 1)))) := by
      clear * - hsub hcard
      have hc2 : ∀ s, ∀ S ∈ Finset.powersetCard (s + 1) (Finset.univ : Finset (Fin n)),
          ∀ T ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
          (Fintype.piFinset (fun i : Fin n => if i ∈ S then Fintype.piFinset (fun _ : Fin 10 => T)
            else Finset.univ)).card = (s ^ 10) ^ (s + 1) * (m ^ 10) ^ (n - (s + 1)) := by
        intro s S hS T hT
        rw [hcard, (Finset.mem_powersetCard.1 hS).2, (Finset.mem_powersetCard.1 hT).2]
      refine (Finset.card_le_card hsub).trans ?_
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum (fun s _ => Finset.card_biUnion_le)).trans ?_
      refine (Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun S _ =>
        Finset.card_biUnion_le))).trans ?_
      refine le_of_eq (Finset.sum_congr rfl (fun s _ => ?_))
      rw [Finset.sum_congr rfl (fun S hS => Finset.sum_congr rfl (fun T hT => hc2 s S hS T hT))]
      simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]

    have hterm' : ∀ s < n / 2, 2 ^ (s + 1) * (n.choose (s + 1) * (m.choose s *
        ((s ^ 10) ^ (s + 1) * (m ^ 10) ^ (n - (s + 1))))) ≤ (m ^ 10) ^ n := by
      clear * - hterm hnm
      intro s hs
      have h1 := hterm n m s hnm (by omega)
      obtain ⟨r, hr⟩ : ∃ r, n = s + 1 + r := ⟨n - (s + 1), by omega⟩
      rw [hr, Nat.add_sub_cancel_left]
      rw [hr] at h1
      calc 2 ^ (s + 1) * ((s + 1 + r).choose (s + 1) * (m.choose s *
            ((s ^ 10) ^ (s + 1) * (m ^ 10) ^ r)))
          = 2 ^ (s + 1) * (s + 1 + r).choose (s + 1) * m.choose s * s ^ (10 * (s + 1)) *
              m ^ (10 * r) := by ring
        _ ≤ m ^ (10 * (s + 1)) * m ^ (10 * r) := Nat.mul_le_mul_right _ h1
        _ = (m ^ 10) ^ (s + 1 + r) := by ring

    have hpos : 0 < (m ^ 10) ^ n := by
      clear * - hnm
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp
      · have hm : 0 < m := by omega
        positivity
    have hlt := hgeom _ _ _ hterm' hpos

    have huniv : (Finset.univ : Finset (Fin n → Fin 10 → Fin m)).card = (m ^ 10) ^ n := by
      clear * -
      simp [Finset.card_univ]

    clear * - hle hlt huniv
    have h := lt_of_le_of_lt hle hlt
    rw [huniv] at h
    exact lt_irrefl _ h
  show ∀ n : ℕ, _
  intro n m

  have hnm : 3 * n ≤ 4 * ((3 * n + 3) / 4) := by
    clear * -
    omega
  obtain ⟨a, ha⟩ := key n ((3 * n + 3) / 4) hnm

  clear * - ha
  exact ⟨a, fun S hS => by convert ha S hS⟩
