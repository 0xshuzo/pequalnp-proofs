import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25617_aux

open PEqualNP.UniformTemplate

private def encN (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => encN n f k + f k * n ^ k

private theorem encN_lt (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < n) :
    encN n f k < n ^ k := by
  induction k with
  | zero => simp [encN]
  | succ k ih =>
    simp only [encN]
    have h1 : encN n f k < n ^ k := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : f k + 1 ≤ n := hf k (Nat.lt_succ_self k)
    have h3 : (f k + 1) * n ^ k ≤ n * n ^ k := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at h3
    rw [pow_succ']
    omega

private theorem dig_encN (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < n) :
    ∀ u < k, dig n (encN n f k) (u + 1) = f u := by
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u hu
    simp only [encN, dig, Nat.add_sub_cancel]
    have hprev : encN n f k < n ^ k := encN_lt n hn f k (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    by_cases huk : u = k
    · subst huk
      have hpos : 0 < n ^ u := Nat.pow_pos hn
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hprev, Nat.zero_add]
      exact Nat.mod_eq_of_lt (hf u (Nat.lt_succ_self u))
    · have hult : u < k := by omega
      have hpow : n ^ k = n ^ u * (n * n ^ (k - 1 - u)) := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      have hpos : 0 < n ^ u := Nat.pow_pos hn
      have hmul : f k * n ^ k = (f k * n ^ (k - 1 - u) * n) * n ^ u := by
        rw [hpow]; ring
      rw [hmul, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right]
      exact ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) u hult

private theorem adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  dsimp only [adj, pairIdx]
  rw [Nat.min_comm, Nat.max_comm]
  by_cases h : u = v
  · subst h; simp
  · have h1 : (u != v) = true := bne_iff_ne.mpr h
    have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
    rw [h1, h2]

private theorem adj_self_false (m u : ℕ) : adj m u u = false := by
  simp [adj]

private theorem threeCol_iff_lt (n m : ℕ) :
    threeCol n m = true ↔
      ∃ c : ℕ → Fin 3, ∀ u v : ℕ, u < v → v < n → adj m u v = true → c u ≠ c v := by
  dsimp only [threeCol]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hall⟩
    refine ⟨fun u => ⟨dig 3 k (u + 1), Nat.mod_lt _ (by decide)⟩, ?_⟩
    intro u v huv hvn hadj heq
    have h1 := List.all_eq_true.mp hall u (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 v (List.mem_range.mpr hvn)
    have hval : dig 3 k (u + 1) = dig 3 k (v + 1) := congrArg Fin.val heq
    rw [hadj, hval] at h2; simp at h2
  · rintro ⟨c, hc⟩
    refine ⟨encN 3 (fun u => (c u).val) n, List.mem_range.mpr (encN_lt 3 (by decide) _ n (fun u _ => (c u).isLt)), ?_⟩
    rw [List.all_eq_true]; intro u hu
    rw [List.all_eq_true]; intro v hv
    have hu' := List.mem_range.mp hu
    have hv' := List.mem_range.mp hv
    rw [dig_encN 3 (by decide) (fun u => (c u).val) n (fun u _ => (c u).isLt) u hu',
        dig_encN 3 (by decide) (fun u => (c u).val) n (fun u _ => (c u).isLt) v hv']
    cases hadj : adj m u v
    · simp
    · simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne]
      intro hval
      have hcu : c u = c v := Fin.ext hval
      by_cases huv : u = v
      · subst huv; rw [adj_self_false] at hadj; exact Bool.noConfusion hadj
      · rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact hc u v hlt hv' hadj hcu
        · rw [adj_symm] at hadj; exact hc v u hgt hu' hadj hcu.symm

theorem main_25617 (R C : ℕ) (d : ℕ → ℕ → Fin 3) (m : ℕ) (hR : 1 ≤ R) (hC : 1 ≤ C)
    (hadj : ∀ u v : ℕ, u < v → v < R * C →
      (adj m u v = true ↔
        ((v = u + 1 ∧ u % C + 1 < C) ∨ v = u + C ∨
         (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨
         (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))) :
    threeCol (R * C) m = true ↔
      ∃ col : ℕ → ℕ → Fin 3,
        (∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧
        (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧
        (∀ i j : ℕ, i + 1 < R → j + 1 < C →
          (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧
          (d i j = 2 → col i (j + 1) ≠ col (i + 1) j)) := by
  rw [threeCol_iff_lt]
  have hCpos : 0 < C := by omega
  have hlt_RC : ∀ i j, i < R → j < C → i * C + j < R * C := by
    intro i j hi hj
    have h1 : (i + 1) * C ≤ R * C := Nat.mul_le_mul_right C (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hdiv_mod : ∀ i j, j < C → (i * C + j) / C = i ∧ (i * C + j) % C = j := by
    intro i j hj
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hCpos, Nat.div_eq_of_lt hj, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    exact ⟨rfl, rfl⟩
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i j => c (i * C + j), ?_, ?_, ?_⟩
    · intro i j hi hj
      have hv : i * C + (j + 1) < R * C := hlt_RC i (j + 1) hi hj
      have hdm := hdiv_mod i j (by omega)
      have he : adj m (i * C + j) (i * C + (j + 1)) = true :=
        (hadj _ _ (by omega) hv).mpr (Or.inl ⟨by omega, by rw [hdm.2]; exact hj⟩)
      exact hc _ _ (by omega) hv he
    · intro i j hi hj
      have hv : (i + 1) * C + j < R * C := hlt_RC (i + 1) j hi hj
      have hsum : (i + 1) * C + j = i * C + j + C := by ring
      have he : adj m (i * C + j) ((i + 1) * C + j) = true :=
        (hadj _ _ (by omega) hv).mpr (Or.inr (Or.inl hsum))
      exact hc _ _ (by omega) hv he
    · intro i j hi hj
      refine ⟨?_, ?_⟩
      · intro hd1
        have hv : (i + 1) * C + (j + 1) < R * C := hlt_RC (i + 1) (j + 1) hi hj
        have hdm := hdiv_mod i j (by omega)
        have hsum : (i + 1) * C + (j + 1) = i * C + j + C + 1 := by ring
        have he : adj m (i * C + j) ((i + 1) * C + (j + 1)) = true :=
          (hadj _ _ (by omega) hv).mpr (Or.inr (Or.inr (Or.inl ⟨hsum, by rw [hdm.2]; exact hj, by rw [hdm.1, hdm.2]; exact hd1⟩)))
        exact hc _ _ (by omega) hv he
      · intro hd2
        have hv : (i + 1) * C + j < R * C := hlt_RC (i + 1) j hi (by omega)
        have hdm := hdiv_mod i (j + 1) hj
        have hlt : i * C + (j + 1) < (i + 1) * C + j := by
          have : (i + 1) * C + j = i * C + C + j := by ring
          omega
        have hsum : (i + 1) * C + j + 1 = i * C + (j + 1) + C := by ring
        have he : adj m (i * C + (j + 1)) ((i + 1) * C + j) = true :=
          (hadj _ _ hlt hv).mpr (Or.inr (Or.inr (Or.inr ⟨hsum, by rw [hdm.2]; omega, by rw [hdm.1, hdm.2, Nat.add_sub_cancel]; exact hd2⟩)))
        exact hc _ _ hlt hv he
  · rintro ⟨col, hhor, hver, hdiag⟩
    refine ⟨fun u => col (u / C) (u % C), ?_⟩
    intro u v huv hvn he
    dsimp only
    have hu_lt : u < R * C := by omega
    have hi : u / C < R := (Nat.div_lt_iff_lt_mul hCpos).mpr hu_lt
    have hj : u % C < C := Nat.mod_lt u hCpos
    have hu_eq : u = (u / C) * C + u % C := by
      have := Nat.mod_add_div u C; rw [Nat.mul_comm] at this; omega
    have hvi : v / C < R := (Nat.div_lt_iff_lt_mul hCpos).mpr hvn
    rcases (hadj u v huv hvn).mp he with ⟨hv1, hj1⟩ | hvC | ⟨hvC1, hj1, hd1⟩ | ⟨hvC2, hj1, hd2⟩
    · have hv_eq : v = (u / C) * C + (u % C + 1) := by omega
      have hdm := hdiv_mod (u / C) (u % C + 1) hj1
      rw [hv_eq, hdm.1, hdm.2]
      exact hhor (u / C) (u % C) hi hj1
    · have hv_eq : v = (u / C + 1) * C + u % C := by
        have : (u / C + 1) * C + u % C = (u / C) * C + u % C + C := by ring
        omega
      have hdm := hdiv_mod (u / C + 1) (u % C) hj
      rw [hv_eq, hdm.1, hdm.2]
      have hi1 : u / C + 1 < R := by rw [hv_eq, hdm.1] at hvi; exact hvi
      exact hver (u / C) (u % C) hi1 hj
    · have hv_eq : v = (u / C + 1) * C + (u % C + 1) := by
        have : (u / C + 1) * C + (u % C + 1) = (u / C) * C + u % C + C + 1 := by ring
        omega
      have hdm := hdiv_mod (u / C + 1) (u % C + 1) hj1
      rw [hv_eq, hdm.1, hdm.2]
      have hi1 : u / C + 1 < R := by rw [hv_eq, hdm.1] at hvi; exact hvi
      exact (hdiag (u / C) (u % C) hi1 hj1).1 hd1
    · have hv_eq : v = (u / C + 1) * C + (u % C - 1) := by
        have : (u / C + 1) * C + (u % C - 1) = (u / C) * C + u % C + C - 1 := by
          have : (u / C + 1) * C = (u / C) * C + C := by ring
          omega
        omega
      have hdm := hdiv_mod (u / C + 1) (u % C - 1) (by omega)
      rw [hv_eq, hdm.1, hdm.2]
      have hi1 : u / C + 1 < R := by rw [hv_eq, hdm.1] at hvi; exact hvi
      have hjm : u % C - 1 + 1 = u % C := by omega
      have hdiag' := (hdiag (u / C) (u % C - 1) hi1 (by omega)).2 hd2
      rw [hjm] at hdiag'
      exact hdiag'

end PEqualNP.Outside.L_lib_25617_aux

theorem PEqualNP.Outside.L_lib_25617 : ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3) (m : ℕ), 1 ≤ R → 1 ≤ C →
  (∀ u v : ℕ, u < v → v < R * C → (PEqualNP.UniformTemplate.adj m u v = true ↔ ((v = u + 1 ∧ u % C + 1 < C) ∨ v = u + C ∨ (v = u + C + 1 ∧ u % C + 1 < C ∧ d (u / C) (u % C) = 1) ∨ (v + 1 = u + C ∧ 1 ≤ u % C ∧ d (u / C) (u % C - 1) = 2)))) →
  (PEqualNP.UniformTemplate.threeCol (R * C) m = true ↔
   ∃ col : ℕ → ℕ → Fin 3, (∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧ (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧ (∀ i j : ℕ, i + 1 < R → j + 1 < C → (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) := by
  intro R C d m hR hC hadj
  exact PEqualNP.Outside.L_lib_25617_aux.main_25617 R C d m hR hC hadj
