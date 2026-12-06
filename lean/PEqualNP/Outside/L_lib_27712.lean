import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27712

def s (a b : Fin 3) : ℤ :=
  if (a.val + 1) % 3 = b.val then 1
  else if (b.val + 1) % 3 = a.val then -1
  else 0

lemma s_antisymm (a b : Fin 3) : s a b = - s b a := by
  fin_cases a <;> fin_cases b <;> decide

lemma s_mod_two (a b : Fin 3) (h : a ≠ b) : s a b % 2 = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all [s]

lemma s_four_cycle (a b c d : Fin 3)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    s a b + s b c + s c d + s d a = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [s]

lemma fin3_ne_eq (a b d p : Fin 3)
    (hap : a ≠ p) (hbp : b ≠ p) (hdp : d ≠ p) (hab : a ≠ b) (hbd : b ≠ d) :
    a = d := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases p <;> simp_all

lemma sum_range_shift (f : ℕ → ℤ) (c : ℕ) (h : f c = f 0) :
    ∑ i ∈ Finset.range c, f (i + 1) = ∑ i ∈ Finset.range c, f i := by
  have h1 := Finset.sum_range_succ f c
  have h2 := Finset.sum_range_succ' f c
  linarith

lemma sum_range_mod_two (f : ℕ → ℤ) (n : ℕ) (h : ∀ i < n, f i % 2 = 1) :
    (∑ i ∈ Finset.range n, f i) % 2 = (n : ℤ) % 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk : f k % 2 = 1 := h k (Nat.lt_succ_self k)
    have ih' : (∑ i ∈ Finset.range k, f i) % 2 = (k : ℤ) % 2 :=
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    push_cast
    omega

lemma mod_add_sub_one (c i : ℕ) (hc : 1 ≤ c) :
    ((i + 1) % c + c - 1) % c = i % c := by
  have hmod : (i + 1) % c = (i % c + 1) % c := by
    simp [Nat.add_mod]
  rw [hmod]
  have hlt : i % c < c := Nat.mod_lt i (by omega)
  by_cases h : i % c + 1 < c
  · rw [Nat.mod_eq_of_lt h]
    have h1 : i % c + 1 + c - 1 = i % c + c := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · have heq : i % c + 1 = c := by omega
    rw [heq, Nat.mod_self]
    have h2 : 0 + c - 1 = i % c := by omega
    rw [h2, Nat.mod_eq_of_lt hlt]

end PEqualNP.Outside.L_lib_27712

theorem PEqualNP.Outside.L_lib_27712 : (
  ∀ (c r : ℕ) (E : List (ℕ × ℕ)),
    c % 2 = 1 → 3 ≤ c → 1 ≤ r →
    (∀ i : ℕ, i < c → (i, (i + 1) % c) ∈ E) →
    (∀ j i : ℕ, j + 1 < r → i < c →
      ((j + 1) * c + i, j * c + (i + c - 1) % c) ∈ E ∧
      ((j + 1) * c + i, j * c + (i + 1) % c) ∈ E) →
    (∀ i : ℕ, i < c → (r * c, (r - 1) * c + i) ∈ E) →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro c r E hodd hc hr h0 hstep hap
  rintro ⟨col, hcol⟩
  have hcpos : 0 < c := by omega
  let v : ℕ → ℕ → Fin 3 := fun j i => col (j * c + i % c)
  let apex : Fin 3 := col (r * c)
  have hv_per : ∀ j i, v j (i + c) = v j i := by
    intro j i
    dsimp [v]
    rw [Nat.add_mod_right]
  have hv0 : ∀ i, v 0 i ≠ v 0 (i + 1) := by
    intro i
    have hmem := h0 (i % c) (Nat.mod_lt i hcpos)
    have hne := hcol _ hmem
    dsimp [v]
    simpa [Nat.add_mod, Nat.mod_mod] using hne
  have hv_up_r : ∀ j i, j + 1 < r → v (j + 1) i ≠ v j (i + 1) := by
    intro j i hj
    have hmem := (hstep j (i % c) hj (Nat.mod_lt i hcpos)).2
    have hne := hcol _ hmem
    dsimp [v]
    simpa [Nat.add_mod, Nat.mod_mod] using hne
  have hv_up_l : ∀ j i, j + 1 < r → v (j + 1) (i + 1) ≠ v j i := by
    intro j i hj
    have hmem := (hstep j ((i + 1) % c) hj (Nat.mod_lt (i + 1) hcpos)).1
    have hne := hcol _ hmem
    have hm := PEqualNP.Outside.L_lib_27712.mod_add_sub_one c i (by omega)
    dsimp [v]
    rwa [hm] at hne
  have hv_apex : ∀ i, apex ≠ v (r - 1) i := by
    intro i
    have hmem := hap (i % c) (Nat.mod_lt i hcpos)
    exact hcol _ hmem
  by_cases hr1 : r = 1
  · subst hr1
    have h2 : ∀ i, v 0 (i + 2) = v 0 i := by
      intro i
      exact (PEqualNP.Outside.L_lib_27712.fin3_ne_eq
        (v 0 i) (v 0 (i + 1)) (v 0 (i + 2)) apex
        (Ne.symm (hv_apex i))
        (Ne.symm (hv_apex (i + 1)))
        (Ne.symm (hv_apex (i + 2)))
        (hv0 i)
        (hv0 (i + 1))).symm
    have heven : ∀ k, v 0 (2 * k) = v 0 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hstep2 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hstep2, h2, ih]
    have hne := hv0 (2 * (c / 2))
    have hc_eq : 2 * (c / 2) + 1 = c := by omega
    rw [heven (c / 2), hc_eq] at hne
    have hvc : v 0 c = v 0 0 := by
      simpa using hv_per 0 0
    exact hne hvc.symm
  · have hr2 : 2 ≤ r := by omega
    let T : ℤ := ∑ i ∈ Finset.range c,
      PEqualNP.Outside.L_lib_27712.s (v 0 i) (v 0 (i + 1))
    let Z : ℕ → ℤ := fun j => ∑ i ∈ Finset.range c,
      (PEqualNP.Outside.L_lib_27712.s (v j i) (v (j + 1) (i + 1)) +
       PEqualNP.Outside.L_lib_27712.s (v (j + 1) (i + 1)) (v j (i + 2)))
    have hT_odd : T % 2 = 1 := by
      have hm := PEqualNP.Outside.L_lib_27712.sum_range_mod_two
        (fun i => PEqualNP.Outside.L_lib_27712.s (v 0 i) (v 0 (i + 1))) c
        (fun i _ => PEqualNP.Outside.L_lib_27712.s_mod_two _ _ (hv0 i))
      have hcmod : (c : ℤ) % 2 = 1 := by omega
      dsimp [T]
      omega
    have hZ0 : Z 0 = 2 * T := by
      have hterm : ∀ i,
          PEqualNP.Outside.L_lib_27712.s (v 0 i) (v 1 (i + 1)) +
          PEqualNP.Outside.L_lib_27712.s (v 1 (i + 1)) (v 0 (i + 2)) =
          PEqualNP.Outside.L_lib_27712.s (v 0 i) (v 0 (i + 1)) +
          PEqualNP.Outside.L_lib_27712.s (v 0 (i + 1)) (v 0 (i + 2)) := by
        intro i
        have hcyc := PEqualNP.Outside.L_lib_27712.s_four_cycle
          (v 0 i) (v 0 (i + 1)) (v 0 (i + 2)) (v 1 (i + 1))
          (hv0 i)
          (hv0 (i + 1))
          (Ne.symm (hv_up_r 0 (i + 1) (by omega)))
          (hv_up_l 0 i (by omega))
        have ha1 := PEqualNP.Outside.L_lib_27712.s_antisymm (v 0 i) (v 1 (i + 1))
        have ha2 := PEqualNP.Outside.L_lib_27712.s_antisymm (v 1 (i + 1)) (v 0 (i + 2))
        linarith
      have hshift :
          ∑ i ∈ Finset.range c, PEqualNP.Outside.L_lib_27712.s (v 0 (i + 1)) (v 0 (i + 2)) = T := by
        have hp : PEqualNP.Outside.L_lib_27712.s (v 0 c) (v 0 (c + 1)) =
            PEqualNP.Outside.L_lib_27712.s (v 0 0) (v 0 1) := by
          have h1 : v 0 c = v 0 0 := by simpa using hv_per 0 0
          have h2 : v 0 (c + 1) = v 0 1 := by simpa [Nat.add_comm] using hv_per 0 1
          rw [h1, h2]
        exact PEqualNP.Outside.L_lib_27712.sum_range_shift
          (fun i => PEqualNP.Outside.L_lib_27712.s (v 0 i) (v 0 (i + 1))) c hp
      dsimp [Z]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [hshift]
      dsimp [T]
      ring
    have hZ_step : ∀ j, j + 2 < r → Z (j + 1) = Z j := by
      intro j hj
      have hterm : ∀ i,
          PEqualNP.Outside.L_lib_27712.s (v (j + 1) i) (v (j + 2) (i + 1)) +
          PEqualNP.Outside.L_lib_27712.s (v (j + 2) (i + 1)) (v (j + 1) (i + 2)) =
          PEqualNP.Outside.L_lib_27712.s (v j (i + 1)) (v (j + 1) (i + 2)) +
          PEqualNP.Outside.L_lib_27712.s (v (j + 1) i) (v j (i + 1)) := by
        intro i
        have hcyc := PEqualNP.Outside.L_lib_27712.s_four_cycle
          (v (j + 1) i) (v (j + 2) (i + 1)) (v (j + 1) (i + 2)) (v j (i + 1))
          (Ne.symm (hv_up_l (j + 1) i (by omega)))
          (hv_up_r (j + 1) (i + 1) (by omega))
          (hv_up_l j (i + 1) (by omega))
          (Ne.symm (hv_up_r j i (by omega)))
        have ha1 := PEqualNP.Outside.L_lib_27712.s_antisymm (v j (i + 1)) (v (j + 1) (i + 2))
        have ha2 := PEqualNP.Outside.L_lib_27712.s_antisymm (v (j + 1) i) (v j (i + 1))
        linarith
      have hshift1 :
          ∑ i ∈ Finset.range c,
            PEqualNP.Outside.L_lib_27712.s (v j (i + 1)) (v (j + 1) (i + 2)) =
          ∑ i ∈ Finset.range c,
            PEqualNP.Outside.L_lib_27712.s (v j i) (v (j + 1) (i + 1)) := by
        have hp : PEqualNP.Outside.L_lib_27712.s (v j c) (v (j + 1) (c + 1)) =
            PEqualNP.Outside.L_lib_27712.s (v j 0) (v (j + 1) 1) := by
          have h1 : v j c = v j 0 := by simpa using hv_per j 0
          have h2 : v (j + 1) (c + 1) = v (j + 1) 1 := by
            simpa [Nat.add_comm] using hv_per (j + 1) 1
          rw [h1, h2]
        exact PEqualNP.Outside.L_lib_27712.sum_range_shift
          (fun i => PEqualNP.Outside.L_lib_27712.s (v j i) (v (j + 1) (i + 1))) c hp
      have hshift2 :
          ∑ i ∈ Finset.range c,
            PEqualNP.Outside.L_lib_27712.s (v (j + 1) (i + 1)) (v j (i + 2)) =
          ∑ i ∈ Finset.range c,
            PEqualNP.Outside.L_lib_27712.s (v (j + 1) i) (v j (i + 1)) := by
        have hp : PEqualNP.Outside.L_lib_27712.s (v (j + 1) c) (v j (c + 1)) =
            PEqualNP.Outside.L_lib_27712.s (v (j + 1) 0) (v j 1) := by
          have h1 : v (j + 1) c = v (j + 1) 0 := by simpa using hv_per (j + 1) 0
          have h2 : v j (c + 1) = v j 1 := by simpa [Nat.add_comm] using hv_per j 1
          rw [h1, h2]
        exact PEqualNP.Outside.L_lib_27712.sum_range_shift
          (fun i => PEqualNP.Outside.L_lib_27712.s (v (j + 1) i) (v j (i + 1))) c hp
      dsimp [Z]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [hshift1, ← hshift2]
    have hZ_eq : ∀ j, j + 1 < r → Z j = Z 0 := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        rw [hZ_step j (by omega), ih (by omega)]
    have hZ_top : Z (r - 2) = 0 := by
      set k := r - 2
      have hk1 : k + 1 = r - 1 := by omega
      have hkr : k + 1 < r := by omega
      have hterm : ∀ i,
          PEqualNP.Outside.L_lib_27712.s (v k (i + 1)) (v (k + 1) (i + 2)) +
          PEqualNP.Outside.L_lib_27712.s (v (k + 1) i) (v k (i + 1)) =
          PEqualNP.Outside.L_lib_27712.s (v (k + 1) i) apex -
          PEqualNP.Outside.L_lib_27712.s (v (k + 1) (i + 2)) apex := by
        intro i
        have hap1 : v (k + 1) i ≠ apex := by
          rw [hk1]; exact Ne.symm (hv_apex i)
        have hap2 : apex ≠ v (k + 1) (i + 2) := by
          rw [hk1]; exact hv_apex (i + 2)
        have hcyc := PEqualNP.Outside.L_lib_27712.s_four_cycle
          (v (k + 1) i) apex (v (k + 1) (i + 2)) (v k (i + 1))
          hap1
          hap2
          (hv_up_l k (i + 1) hkr)
          (Ne.symm (hv_up_r k i hkr))
        have ha1 := PEqualNP.Outside.L_lib_27712.s_antisymm (v k (i + 1)) (v (k + 1) (i + 2))
        have ha2 := PEqualNP.Outside.L_lib_27712.s_antisymm (v (k + 1) i) (v k (i + 1))
        have ha3 := PEqualNP.Outside.L_lib_27712.s_antisymm (v (k + 1) (i + 2)) apex
        linarith
      have hshift1 :
          ∑ i ∈ Finset.range c,
            PEqualNP.Outside.L_lib_27712.s (v k (i + 1)) (v (k + 1) (i + 2)) =
          ∑ i ∈ Finset.range c,
            PEqualNP.Outside.L_lib_27712.s (v k i) (v (k + 1) (i + 1)) := by
        have hp : PEqualNP.Outside.L_lib_27712.s (v k c) (v (k + 1) (c + 1)) =
            PEqualNP.Outside.L_lib_27712.s (v k 0) (v (k + 1) 1) := by
          have h1 : v k c = v k 0 := by simpa using hv_per k 0
          have h2 : v (k + 1) (c + 1) = v (k + 1) 1 := by
            simpa [Nat.add_comm] using hv_per (k + 1) 1
          rw [h1, h2]
        exact PEqualNP.Outside.L_lib_27712.sum_range_shift
          (fun i => PEqualNP.Outside.L_lib_27712.s (v k i) (v (k + 1) (i + 1))) c hp
      have hshift2 :
          ∑ i ∈ Finset.range c,
            PEqualNP.Outside.L_lib_27712.s (v (k + 1) (i + 1)) (v k (i + 2)) =
          ∑ i ∈ Finset.range c,
            PEqualNP.Outside.L_lib_27712.s (v (k + 1) i) (v k (i + 1)) := by
        have hp : PEqualNP.Outside.L_lib_27712.s (v (k + 1) c) (v k (c + 1)) =
            PEqualNP.Outside.L_lib_27712.s (v (k + 1) 0) (v k 1) := by
          have h1 : v (k + 1) c = v (k + 1) 0 := by simpa using hv_per (k + 1) 0
          have h2 : v k (c + 1) = v k 1 := by simpa [Nat.add_comm] using hv_per k 1
          rw [h1, h2]
        exact PEqualNP.Outside.L_lib_27712.sum_range_shift
          (fun i => PEqualNP.Outside.L_lib_27712.s (v (k + 1) i) (v k (i + 1))) c hp
      have hap_shift1 :
          ∑ i ∈ Finset.range c, PEqualNP.Outside.L_lib_27712.s (v (k + 1) (i + 1)) apex =
          ∑ i ∈ Finset.range c, PEqualNP.Outside.L_lib_27712.s (v (k + 1) i) apex := by
        have hp : PEqualNP.Outside.L_lib_27712.s (v (k + 1) c) apex =
            PEqualNP.Outside.L_lib_27712.s (v (k + 1) 0) apex := by
          have h1 : v (k + 1) c = v (k + 1) 0 := by simpa using hv_per (k + 1) 0
          rw [h1]
        exact PEqualNP.Outside.L_lib_27712.sum_range_shift
          (fun i => PEqualNP.Outside.L_lib_27712.s (v (k + 1) i) apex) c hp
      have hap_shift2 :
          ∑ i ∈ Finset.range c, PEqualNP.Outside.L_lib_27712.s (v (k + 1) (i + 2)) apex =
          ∑ i ∈ Finset.range c, PEqualNP.Outside.L_lib_27712.s (v (k + 1) (i + 1)) apex := by
        have hp : PEqualNP.Outside.L_lib_27712.s (v (k + 1) (c + 1)) apex =
            PEqualNP.Outside.L_lib_27712.s (v (k + 1) 1) apex := by
          have h1 : v (k + 1) (c + 1) = v (k + 1) 1 := by
            simpa [Nat.add_comm] using hv_per (k + 1) 1
          rw [h1]
        exact PEqualNP.Outside.L_lib_27712.sum_range_shift
          (fun i => PEqualNP.Outside.L_lib_27712.s (v (k + 1) (i + 1)) apex) c hp
      have hsum :
          ∑ i ∈ Finset.range c,
            (PEqualNP.Outside.L_lib_27712.s (v k (i + 1)) (v (k + 1) (i + 2)) +
             PEqualNP.Outside.L_lib_27712.s (v (k + 1) i) (v k (i + 1))) = 0 := by
        simp_rw [hterm, Finset.sum_sub_distrib]
        rw [hap_shift2, hap_shift1, sub_self]
      rw [Finset.sum_add_distrib, hshift1, ← hshift2, ← Finset.sum_add_distrib] at hsum
      exact hsum
    have hZ_r2 : Z (r - 2) = Z 0 := hZ_eq (r - 2) (by omega)
    omega
