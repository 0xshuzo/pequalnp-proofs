import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25547_aux

private noncomputable abbrev poly4 : Polynomial (ZMod 2) :=
  Polynomial.X ^ 2 + Polynomial.X + 1

private noncomputable abbrev ideal4 : Ideal (Polynomial (ZMod 2)) :=
  Ideal.span {poly4}

private noncomputable abbrev GF4 : Type :=
  Polynomial (ZMod 2) ⧸ ideal4

private noncomputable def w4 : GF4 :=
  Ideal.Quotient.mk ideal4 Polynomial.X

private theorem gf4_char2 : (1 : GF4) + 1 = 0 := by
  have h1 : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
    rw [← Polynomial.C_1, ← map_add]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2, map_zero]
  have h3 := congrArg (Ideal.Quotient.mk ideal4) h1
  simpa using h3

private theorem gf4_add_self (x : GF4) : x + x = 0 := by
  have : x + x = x * (1 + 1) := by ring
  rw [this, gf4_char2, mul_zero]

private theorem w4_sq_add : w4 ^ 2 + w4 + 1 = 0 := by
  have h : Ideal.Quotient.mk ideal4 poly4 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton poly4))
  dsimp only [poly4] at h
  rw [map_add, map_add, map_pow, map_one] at h
  exact h

private theorem w4_sq : w4 ^ 2 = w4 + 1 := by
  have h1 := w4_sq_add
  have h2 := gf4_add_self (w4 + 1)
  linear_combination h1 - h2

private theorem w4_cube : w4 ^ 3 = 1 := by
  calc
    w4 ^ 3 = w4 * w4 ^ 2 := by ring
    _ = w4 * (w4 + 1) := by rw [w4_sq]
    _ = w4 ^ 2 + w4 := by ring
    _ = (w4 + 1) + w4 := by rw [w4_sq]
    _ = 1 + (w4 + w4) := by ring
    _ = 1 := by rw [gf4_add_self, add_zero]

private theorem poly4_coeff2 : poly4.coeff 2 = 1 := by
  simp [poly4, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

private theorem poly4_ne_zero : poly4 ≠ 0 := by
  intro h
  have hc := congrArg (fun q : Polynomial (ZMod 2) => q.coeff 2) h
  rw [poly4_coeff2, Polynomial.coeff_zero] at hc
  revert hc; decide

private theorem poly4_deg : 2 ≤ poly4.natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  rw [poly4_coeff2]
  decide

private theorem gf4_one_ne_zero : (1 : GF4) ≠ 0 := by
  intro h
  have hmem : (1 : Polynomial (ZMod 2)) ∈ ideal4 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa using h
  rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq
    exact one_ne_zero hq
  have hdeg := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_one, Polynomial.natDegree_mul poly4_ne_zero hq0] at hdeg
  have hp := poly4_deg
  omega

private theorem gf4_natCast (m : ℕ) : (m : GF4) = if m % 2 = 1 then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ih]
    by_cases h : m % 2 = 1
    · have h2 : (m + 1) % 2 ≠ 1 := by omega
      simp [h, h2, gf4_char2]
    · have h2 : (m + 1) % 2 = 1 := by omega
      simp [h, h2]

private noncomputable def om : Fin 3 → GF4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => w4
  | ⟨2, _⟩ => w4 ^ 2

private theorem om_zero : om 0 = 1 := rfl

private theorem om_mul (a b : Fin 3) : om a * om b = om (a + b) := by
  fin_cases a <;> fin_cases b <;> simp only [om]
  · simp
  · simp
  · simp
  · simp
  · simp [sq]
  · change w4 * w4 ^ 2 = 1; rw [← pow_succ', w4_cube]
  · simp
  · change w4 ^ 2 * w4 = 1; rw [← pow_succ, w4_cube]
  · change w4 ^ 2 * w4 ^ 2 = w4
    calc w4 ^ 2 * w4 ^ 2 = w4 ^ 3 * w4 := by ring
      _ = 1 * w4 := by rw [w4_cube]
      _ = w4 := one_mul w4

private theorem om_pow (a : Fin 3) (k : ℕ) :
    (om a) ^ k = om (a * ⟨k % 3, Nat.mod_lt k (by decide)⟩) := by
  induction k with
  | zero =>
    rw [pow_zero]
    have h0 : a * (⟨0 % 3, Nat.mod_lt 0 (by decide)⟩ : Fin 3) = 0 := by
      fin_cases a <;> decide
    rw [h0, om_zero]
  | succ k ih =>
    rw [pow_succ, ih, om_mul]
    congr 1
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_mul]
    have h1 : (a.val * (k % 3) + a.val) % 3 = (a.val * ((k + 1) % 3)) % 3 := by
      fin_cases a <;> simp <;> omega
    simpa [Nat.add_mod, Nat.mul_mod] using h1

private theorem om_isUnit (a : Fin 3) : IsUnit (om a) := by
  fin_cases a
  · exact isUnit_one
  · exact isUnit_iff_exists_inv.mpr ⟨w4 ^ 2, by change w4 * w4 ^ 2 = 1; rw [← pow_succ', w4_cube]⟩
  · exact isUnit_iff_exists_inv.mpr ⟨w4, by change w4 ^ 2 * w4 = 1; rw [← pow_succ, w4_cube]⟩

private theorem om_add_eq_om (a b : Fin 3) (hab : a ≠ b) :
    ∃ c : Fin 3, om a + om b = om c := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact ⟨2, by change 1 + w4 = w4 ^ 2; rw [w4_sq]; ring⟩
  · exact ⟨1, by change 1 + w4 ^ 2 = w4; rw [w4_sq]; linear_combination gf4_char2⟩
  · exact ⟨2, by change w4 + 1 = w4 ^ 2; exact w4_sq.symm⟩
  · exact absurd rfl hab
  · exact ⟨0, by change w4 + w4 ^ 2 = 1; rw [w4_sq]; linear_combination gf4_add_self w4⟩
  · exact ⟨1, by change w4 ^ 2 + 1 = w4; rw [w4_sq]; linear_combination gf4_char2⟩
  · exact ⟨0, by change w4 ^ 2 + w4 = 1; rw [w4_sq]; linear_combination gf4_add_self w4⟩
  · exact absurd rfl hab

private theorem om_add_eq_zero_iff (a b : Fin 3) : om a + om b = 0 ↔ a = b := by
  constructor
  · intro h
    by_contra hne
    rcases om_add_eq_om a b hne with ⟨c, hc⟩
    rw [hc] at h
    rcases (om_isUnit c).exists_right_inv with ⟨u, hu⟩
    rw [h, zero_mul] at hu
    exact gf4_one_ne_zero hu.symm
  · intro h; subst h; exact gf4_add_self (om a)

private theorem sum_om_mul (d : Fin 3) :
    (∑ a : Fin 3, om (a * d)) = if d = 0 then 1 else 0 := by
  fin_cases d
  · simp only [Fin.isValue, ite_true, Fin.sum_univ_three]
    change om 0 + om 0 + om 0 = 1
    simp only [om]
    linear_combination gf4_char2
  · simp only [Fin.isValue, show (1 : Fin 3) ≠ 0 by decide, ite_false, Fin.sum_univ_three]
    change om 0 + om 1 + om 2 = 0
    simp only [om]
    linear_combination w4_sq_add
  · simp only [Fin.isValue, show (2 : Fin 3) ≠ 0 by decide, ite_false, Fin.sum_univ_three]
    change om 0 + om 2 + om 1 = 0
    simp only [om]
    linear_combination w4_sq_add

private theorem fin3_neg_add_mul : ∀ a b c : Fin 3, -(a * b) + a * c = a * (c - b) := by
  decide

private theorem prod_ne_zero_of_isUnit {ι : Type*} (s : Finset ι) (f : ι → GF4)
    (h : ∀ x ∈ s, IsUnit (f x)) : ∏ x ∈ s, f x ≠ 0 := by
  classical
  have hu : IsUnit (∏ x ∈ s, f x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
  rcases hu.exists_right_inv with ⟨v, hv⟩
  intro h0
  rw [h0, zero_mul] at hv
  exact gf4_one_ne_zero hv.symm

end PEqualNP.Outside.L_lib_25547_aux

theorem PEqualNP.Outside.L_lib_25547 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  let E : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true
  let N : (Fin n → Fin 3) → ℕ := fun r =>
    (E.powerset.filter (fun F => ∀ v : Fin n, (((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
        (F.filter fun p : Fin n × Fin n => p.2 = v).card) % 3 = (r v).val)).card;
  (∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔ ∃ r : Fin n → Fin 3, N r % 2 = 1 := by
  intro n adj hsym hirr
  dsimp only
  let E : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true
  let deg : Finset (Fin n × Fin n) → Fin n → ℕ := fun F v =>
    ((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
    (F.filter fun p : Fin n × Fin n => p.2 = v).card
  let rOf : Finset (Fin n × Fin n) → Fin n → Fin 3 := fun F v =>
    ⟨deg F v % 3, Nat.mod_lt _ (by decide)⟩
  let N : (Fin n → Fin 3) → ℕ := fun r =>
    (E.powerset.filter (fun F => ∀ v : Fin n, deg F v % 3 = (r v).val)).card
  have hexpand : ∀ c : Fin n → Fin 3,
      (∏ p ∈ E, (PEqualNP.Outside.L_lib_25547_aux.om (c p.1) + PEqualNP.Outside.L_lib_25547_aux.om (c p.2))) =
      ∑ r : Fin n → Fin 3, (N r : PEqualNP.Outside.L_lib_25547_aux.GF4) *
        ∏ v : Fin n, PEqualNP.Outside.L_lib_25547_aux.om (c v * r v) := by
    intro c
    have h1 : (∏ p ∈ E, (PEqualNP.Outside.L_lib_25547_aux.om (c p.1) + PEqualNP.Outside.L_lib_25547_aux.om (c p.2))) =
        ∏ p ∈ E, (PEqualNP.Outside.L_lib_25547_aux.om (c p.2) + PEqualNP.Outside.L_lib_25547_aux.om (c p.1)) := by
      apply Finset.prod_congr rfl; intro p _; exact add_comm _ _
    rw [h1, Finset.prod_add]
    have hterm : ∀ F ∈ E.powerset,
        (∏ p ∈ F, PEqualNP.Outside.L_lib_25547_aux.om (c p.2)) *
        (∏ p ∈ E \ F, PEqualNP.Outside.L_lib_25547_aux.om (c p.1)) =
        ∏ v : Fin n, PEqualNP.Outside.L_lib_25547_aux.om (c v * rOf F v) := by
      intro F _
      have hp1 : (∏ p ∈ F, PEqualNP.Outside.L_lib_25547_aux.om (c p.2)) =
          ∏ v : Fin n, (PEqualNP.Outside.L_lib_25547_aux.om (c v)) ^ (F.filter fun p => p.2 = v).card := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun p : Fin n × Fin n => p.2) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.prod_congr rfl
        intro v _
        rw [← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      have hp2 : (∏ p ∈ E \ F, PEqualNP.Outside.L_lib_25547_aux.om (c p.1)) =
          ∏ v : Fin n, (PEqualNP.Outside.L_lib_25547_aux.om (c v)) ^ ((E \ F).filter fun p => p.1 = v).card := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun p : Fin n × Fin n => p.1) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.prod_congr rfl
        intro v _
        rw [← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      rw [hp1, hp2, mul_comm, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v _
      rw [← pow_add]
      exact PEqualNP.Outside.L_lib_25547_aux.om_pow (c v) (deg F v)
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := rOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro r _
    have hfilt : E.powerset.filter (fun F => rOf F = r) =
        E.powerset.filter (fun F => ∀ v : Fin n, deg F v % 3 = (r v).val) := by
      ext F
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hF, hr⟩
        refine ⟨hF, fun v => ?_⟩
        have hv := congrFun hr v
        exact congrArg Fin.val hv
      · rintro ⟨hF, hr⟩
        refine ⟨hF, ?_⟩
        funext v
        exact Fin.ext (hr v)
    rw [hfilt]
    have hconst : ∀ F ∈ E.powerset.filter (fun F => ∀ v : Fin n, deg F v % 3 = (r v).val),
        (∏ v : Fin n, PEqualNP.Outside.L_lib_25547_aux.om (c v * rOf F v)) =
        ∏ v : Fin n, PEqualNP.Outside.L_lib_25547_aux.om (c v * r v) := by
      intro F hF
      have hr : rOf F = r := by
        funext v; exact Fin.ext ((Finset.mem_filter.mp hF).2 v)
      rw [hr]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  constructor
  · rintro ⟨c, hc⟩
    have hne : (∏ p ∈ E, (PEqualNP.Outside.L_lib_25547_aux.om (c p.1) +
        PEqualNP.Outside.L_lib_25547_aux.om (c p.2))) ≠ 0 := by
      apply PEqualNP.Outside.L_lib_25547_aux.prod_ne_zero_of_isUnit
      intro p hp
      have hadj : adj p.1 p.2 = true := (Finset.mem_filter.mp hp).2.2
      rcases PEqualNP.Outside.L_lib_25547_aux.om_add_eq_om (c p.1) (c p.2) (hc p.1 p.2 hadj) with ⟨k, hk⟩
      rw [hk]
      exact PEqualNP.Outside.L_lib_25547_aux.om_isUnit k
    rw [hexpand c] at hne
    by_contra hall
    push_neg at hall
    have hzero : (∑ r : Fin n → Fin 3, (N r : PEqualNP.Outside.L_lib_25547_aux.GF4) *
        ∏ v : Fin n, PEqualNP.Outside.L_lib_25547_aux.om (c v * r v)) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      rw [PEqualNP.Outside.L_lib_25547_aux.gf4_natCast, if_neg (hall r), zero_mul]
    exact hne hzero
  · rintro ⟨r0, hr0⟩
    have hfourier : (∑ c : Fin n → Fin 3,
        (∏ v : Fin n, PEqualNP.Outside.L_lib_25547_aux.om (-(c v * r0 v))) *
        (∏ p ∈ E, (PEqualNP.Outside.L_lib_25547_aux.om (c p.1) + PEqualNP.Outside.L_lib_25547_aux.om (c p.2)))) =
        (N r0 : PEqualNP.Outside.L_lib_25547_aux.GF4) := by
      calc
        _ = ∑ c : Fin n → Fin 3,
              (∏ v : Fin n, PEqualNP.Outside.L_lib_25547_aux.om (-(c v * r0 v))) *
              ∑ r : Fin n → Fin 3, (N r : PEqualNP.Outside.L_lib_25547_aux.GF4) *
                ∏ v : Fin n, PEqualNP.Outside.L_lib_25547_aux.om (c v * r v) := by
            apply Finset.sum_congr rfl; intro c _; rw [hexpand c]
        _ = ∑ c : Fin n → Fin 3, ∑ r : Fin n → Fin 3,
              (N r : PEqualNP.Outside.L_lib_25547_aux.GF4) *
                ∏ v : Fin n, PEqualNP.Outside.L_lib_25547_aux.om (c v * (r v - r0 v)) := by
            apply Finset.sum_congr rfl; intro c _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r _
            rw [mul_left_comm, ← Finset.prod_mul_distrib]
            congr 1
            apply Finset.prod_congr rfl; intro v _
            rw [PEqualNP.Outside.L_lib_25547_aux.om_mul]
            congr 1
            exact PEqualNP.Outside.L_lib_25547_aux.fin3_neg_add_mul (c v) (r0 v) (r v)
        _ = ∑ r : Fin n → Fin 3, (N r : PEqualNP.Outside.L_lib_25547_aux.GF4) *
              ∑ c : Fin n → Fin 3, ∏ v : Fin n, PEqualNP.Outside.L_lib_25547_aux.om (c v * (r v - r0 v)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.mul_sum]
        _ = ∑ r : Fin n → Fin 3, (N r : PEqualNP.Outside.L_lib_25547_aux.GF4) *
              ∏ v : Fin n, ∑ a : Fin 3, PEqualNP.Outside.L_lib_25547_aux.om (a * (r v - r0 v)) := by
            apply Finset.sum_congr rfl; intro r _
            congr 1
            exact (Fintype.prod_sum (fun v a => PEqualNP.Outside.L_lib_25547_aux.om (a * (r v - r0 v)))).symm
        _ = ∑ r : Fin n → Fin 3, (N r : PEqualNP.Outside.L_lib_25547_aux.GF4) *
              if r = r0 then 1 else 0 := by
            apply Finset.sum_congr rfl; intro r _
            congr 1
            have hprod : (∏ v : Fin n, ∑ a : Fin 3, PEqualNP.Outside.L_lib_25547_aux.om (a * (r v - r0 v))) =
                ∏ v : Fin n, if r v - r0 v = 0 then (1 : PEqualNP.Outside.L_lib_25547_aux.GF4) else 0 := by
              apply Finset.prod_congr rfl; intro v _
              exact PEqualNP.Outside.L_lib_25547_aux.sum_om_mul (r v - r0 v)
            rw [hprod]
            by_cases hrr : r = r0
            · subst hrr
              simp
            · rw [if_neg hrr]
              have hex : ∃ v : Fin n, r v ≠ r0 v := by
                by_contra hall; push_neg at hall; exact hrr (funext hall)
              rcases hex with ⟨v, hv⟩
              apply Finset.prod_eq_zero (Finset.mem_univ v)
              rw [if_neg (sub_ne_zero.mpr hv)]
        _ = (N r0 : PEqualNP.Outside.L_lib_25547_aux.GF4) := by
            simp
    have hsum_ne : (∑ c : Fin n → Fin 3,
        (∏ v : Fin n, PEqualNP.Outside.L_lib_25547_aux.om (-(c v * r0 v))) *
        (∏ p ∈ E, (PEqualNP.Outside.L_lib_25547_aux.om (c p.1) + PEqualNP.Outside.L_lib_25547_aux.om (c p.2)))) ≠ 0 := by
      rw [hfourier, PEqualNP.Outside.L_lib_25547_aux.gf4_natCast, if_pos hr0]
      exact PEqualNP.Outside.L_lib_25547_aux.gf4_one_ne_zero
    have hex_c : ∃ c : Fin n → Fin 3,
        (∏ p ∈ E, (PEqualNP.Outside.L_lib_25547_aux.om (c p.1) +
          PEqualNP.Outside.L_lib_25547_aux.om (c p.2))) ≠ 0 := by
      by_contra hall; push_neg at hall
      apply hsum_ne
      apply Finset.sum_eq_zero
      intro c _; rw [hall c, mul_zero]
    rcases hex_c with ⟨c, hc⟩
    refine ⟨c, fun u v huv => ?_⟩
    have hne_uv : u ≠ v := by
      intro heq; subst heq; rw [hirr u] at huv; cases huv
    rcases lt_or_gt_of_ne hne_uv with hlt | hgt
    · have hp : (u, v) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, huv⟩
      intro heq
      apply hc
      apply Finset.prod_eq_zero hp
      exact (PEqualNP.Outside.L_lib_25547_aux.om_add_eq_zero_iff (c u) (c v)).mpr heq
    · have hp : (v, u) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, by rw [hsym]; exact huv⟩
      intro heq
      apply hc
      apply Finset.prod_eq_zero hp
      exact (PEqualNP.Outside.L_lib_25547_aux.om_add_eq_zero_iff (c v) (c u)).mpr heq.symm
