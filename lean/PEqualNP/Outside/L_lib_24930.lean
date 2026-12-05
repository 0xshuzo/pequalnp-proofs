import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24930_aux

private def wPow (k : ℕ) : ℤ × ℤ :=
  match k % 3 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | _ => (-1, -1)

private def zmul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

private def zconj (x : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 - x.2, -x.2)

private def znorm (x : ℤ × ℤ) : ℤ :=
  x.1 * x.1 - x.1 * x.2 + x.2 * x.2

private def zscale (k : ℤ) (x : ℤ × ℤ) : ℤ × ℤ :=
  (k * x.1, k * x.2)

private lemma zmul_zconj_fst (x : ℤ × ℤ) : (zmul x (zconj x)).1 = znorm x := by
  unfold zmul zconj znorm; ring

private lemma znorm_zmul (x y : ℤ × ℤ) : znorm (zmul x y) = znorm x * znorm y := by
  unfold znorm zmul; ring

private lemma zmul_zero_left (y : ℤ × ℤ) : zmul 0 y = 0 := by
  unfold zmul; ext <;> simp

private lemma zmul_zero_right (x : ℤ × ℤ) : zmul x 0 = 0 := by
  unfold zmul; ext <;> simp

private lemma zmul_add_left (x1 x2 y : ℤ × ℤ) : zmul (x1 + x2) y = zmul x1 y + zmul x2 y := by
  unfold zmul; ext <;> dsimp <;> ring

private lemma zmul_add_right (x y1 y2 : ℤ × ℤ) : zmul x (y1 + y2) = zmul x y1 + zmul x y2 := by
  unfold zmul; ext <;> dsimp <;> ring

private lemma zmul_sub_left (x1 x2 y : ℤ × ℤ) : zmul (x1 - x2) y = zmul x1 y - zmul x2 y := by
  unfold zmul; ext <;> dsimp <;> ring

private lemma zmul_zscale_left (k : ℤ) (x y : ℤ × ℤ) : zmul (zscale k x) y = zscale k (zmul x y) := by
  unfold zmul zscale; ext <;> dsimp <;> ring

private lemma zmul_zscale_right (k : ℤ) (x y : ℤ × ℤ) : zmul x (zscale k y) = zscale k (zmul x y) := by
  unfold zmul zscale; ext <;> dsimp <;> ring

private lemma zconj_zero : zconj 0 = 0 := by
  unfold zconj; ext <;> simp

private lemma zconj_add (x y : ℤ × ℤ) : zconj (x + y) = zconj x + zconj y := by
  unfold zconj; ext <;> dsimp <;> ring

private lemma zconj_zscale (k : ℤ) (x : ℤ × ℤ) : zconj (zscale k x) = zscale k (zconj x) := by
  unfold zconj zscale; ext <;> dsimp <;> ring

private lemma zscale_zero_left (x : ℤ × ℤ) : zscale 0 x = 0 := by
  unfold zscale; ext <;> simp

private lemma zscale_zero_right (k : ℤ) : zscale k 0 = 0 := by
  unfold zscale; ext <;> simp

private lemma zscale_add_left (k1 k2 : ℤ) (x : ℤ × ℤ) : zscale (k1 + k2) x = zscale k1 x + zscale k2 x := by
  unfold zscale; ext <;> dsimp <;> ring

private lemma zscale_add_right (k : ℤ) (x y : ℤ × ℤ) : zscale k (x + y) = zscale k x + zscale k y := by
  unfold zscale; ext <;> dsimp <;> ring

private lemma zscale_mul (k1 k2 : ℤ) (x : ℤ × ℤ) : zscale k1 (zscale k2 x) = zscale (k1 * k2) x := by
  unfold zscale; ext <;> dsimp <;> ring

private lemma zscale_neg_one (x : ℤ × ℤ) : zscale (-1) x = -x := by
  unfold zscale; ext <;> dsimp <;> ring

private lemma zmul_sum_left {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ × ℤ) (y : ℤ × ℤ) :
    zmul (∑ a ∈ s, f a) y = ∑ a ∈ s, zmul (f a) y := by
  induction s using Finset.induction_on with
  | empty => simp [zmul_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, zmul_add_left, ih]

private lemma zmul_sum_right {α : Type*} [DecidableEq α] (s : Finset α) (x : ℤ × ℤ) (f : α → ℤ × ℤ) :
    zmul x (∑ a ∈ s, f a) = ∑ a ∈ s, zmul x (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [zmul_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, zmul_add_right, ih]

private lemma zconj_sum {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ × ℤ) :
    zconj (∑ a ∈ s, f a) = ∑ a ∈ s, zconj (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [zconj_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, zconj_add, ih]

private lemma zscale_sum_left {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) (x : ℤ × ℤ) :
    zscale (∑ a ∈ s, f a) x = ∑ a ∈ s, zscale (f a) x := by
  induction s using Finset.induction_on with
  | empty => simp [zscale_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, zscale_add_left, ih]

private lemma zscale_sum_right {α : Type*} [DecidableEq α] (s : Finset α) (k : ℤ) (f : α → ℤ × ℤ) :
    zscale k (∑ a ∈ s, f a) = ∑ a ∈ s, zscale k (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [zscale_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, zscale_add_right, ih]

private lemma wPow_eq_of_mod_eq {a b : ℕ} (h : a % 3 = b % 3) : wPow a = wPow b := by
  unfold wPow; rw [h]

private lemma wPow_add (a b : ℕ) : wPow (a + b) = zmul (wPow a) (wPow b) := by
  have ha : a % 3 < 3 := Nat.mod_lt _ (by omega)
  have hb : b % 3 < 3 := Nat.mod_lt _ (by omega)
  have hab : (a + b) % 3 = (a % 3 + b % 3) % 3 := Nat.add_mod a b 3
  unfold wPow zmul
  rw [hab]
  interval_cases (a % 3) <;> interval_cases (b % 3) <;> rfl

private lemma zconj_wPow (a : ℕ) : zconj (wPow a) = wPow (2 * a) := by
  have ha : a % 3 < 3 := Nat.mod_lt _ (by omega)
  have h2a : (2 * a) % 3 = (2 * (a % 3)) % 3 := by omega
  unfold zconj wPow
  rw [h2a]
  interval_cases (a % 3) <;> rfl

private lemma znorm_wPow_sub (a b : Fin 3) :
    znorm (wPow a.val - wPow b.val) = if a = b then 0 else 3 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma sum_wPow_fin3 (a b : Fin 3) :
    ∑ x : Fin 3, wPow (a.val * x.val + 2 * (b.val * x.val)) =
      if a = b then (3, 0) else 0 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma sum_wPow_vec :
    ∀ (n : ℕ) (r r' : Fin n → Fin 3),
      ∑ c : Fin n → Fin 3,
          wPow ((∑ v : Fin n, (r v).val * (c v).val) + 2 * (∑ v : Fin n, (r' v).val * (c v).val)) =
        if r = r' then ((3 : ℤ) ^ n, 0) else 0
  | 0, r, r' => by
    have hrr : r = r' := Subsingleton.elim r r'
    simp [hrr, wPow]
  | n + 1, r, r' => by
    let e := (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3)).symm
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3))]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (x : Fin 3) (t : Fin n → Fin 3),
        wPow ((∑ v : Fin (n + 1), (r v).val * (Fin.cons (α := fun _ => Fin 3) x t v).val) +
            2 * (∑ v : Fin (n + 1), (r' v).val * (Fin.cons (α := fun _ => Fin 3) x t v).val)) =
          zmul (wPow ((r 0).val * x.val + 2 * ((r' 0).val * x.val)))
               (wPow ((∑ v : Fin n, (r v.succ).val * (t v).val) +
                   2 * (∑ v : Fin n, (r' v.succ).val * (t v).val))) := by
      intro x t
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← wPow_add]
      congr 1; ring
    simp_rw [Fin.consEquiv_apply, hsplit, ← zmul_sum_right, ← zmul_sum_left]
    rw [sum_wPow_fin3 (r 0) (r' 0), sum_wPow_vec n (fun v => r v.succ) (fun v => r' v.succ)]
    by_cases h0 : r 0 = r' 0
    · by_cases ht : (fun v : Fin n => r v.succ) = (fun v : Fin n => r' v.succ)
      · have hrr : r = r' := by
          funext v
          refine Fin.cases h0 ?_ v
          intro u; exact congrFun ht u
        simp only [h0, ht, hrr, ite_true, zmul, pow_succ]
        ext <;> dsimp <;> ring
      · have hne : r ≠ r' := fun h => ht (by funext u; exact congrFun h u.succ)
        simp [h0, ht, hne, zmul_zero_right]
    · have hne : r ≠ r' := fun h => h0 (congrFun h 0)
      simp [h0, hne, zmul_zero_left]

private def polyP {n : ℕ} (E : Finset (Fin n × Fin n)) (c : Fin n → Fin 3) : ℤ × ℤ :=
  ∑ F ∈ E.powerset,
    zscale ((-1 : ℤ) ^ F.card) (wPow (∑ e ∈ E \ F, (c e.1).val + ∑ e ∈ F, (c e.2).val))

private lemma polyP_insert {n : ℕ} (E : Finset (Fin n × Fin n)) (e : Fin n × Fin n) (he : e ∉ E)
    (c : Fin n → Fin 3) :
    polyP (insert e E) c = zmul (wPow (c e.1).val - wPow (c e.2).val) (polyP E c) := by
  unfold polyP
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · have h1 : ∀ F ∈ E.powerset,
          zscale ((-1 : ℤ) ^ F.card) (wPow (∑ p ∈ insert e E \ F, (c p.1).val + ∑ p ∈ F, (c p.2).val)) =
            zmul (wPow (c e.1).val)
              (zscale ((-1 : ℤ) ^ F.card) (wPow (∑ p ∈ E \ F, (c p.1).val + ∑ p ∈ F, (c p.2).val))) := by
        intro F hF
        have hsub : F ⊆ E := Finset.mem_powerset.mp hF
        have heF : e ∉ F := fun h => he (hsub h)
        have hsdiff : insert e E \ F = insert e (E \ F) := Finset.insert_sdiff_of_notMem E heF
        have heEF : e ∉ E \ F := fun h => he (Finset.mem_sdiff.mp h).1
        rw [hsdiff, Finset.sum_insert heEF, Nat.add_assoc, wPow_add, zmul_zscale_right]
      have h2 : ∀ F ∈ E.powerset,
          zscale ((-1 : ℤ) ^ (insert e F).card)
              (wPow (∑ p ∈ insert e E \ insert e F, (c p.1).val + ∑ p ∈ insert e F, (c p.2).val)) =
            -(zmul (wPow (c e.2).val)
              (zscale ((-1 : ℤ) ^ F.card) (wPow (∑ p ∈ E \ F, (c p.1).val + ∑ p ∈ F, (c p.2).val)))) := by
        intro F hF
        have hsub : F ⊆ E := Finset.mem_powerset.mp hF
        have heF : e ∉ F := fun h => he (hsub h)
        have hsdiff : insert e E \ insert e F = E \ F := by
          ext p; simp only [Finset.mem_sdiff, Finset.mem_insert]
          by_cases hp : p = e
          · subst hp; simp [he]
          · simp [hp]
        rw [hsdiff, Finset.card_insert_of_notMem heF, Finset.sum_insert heF, pow_succ,
            show (∑ p ∈ E \ F, (c p.1).val) + ((c e.2).val + ∑ p ∈ F, (c p.2).val) =
              (c e.2).val + (∑ p ∈ E \ F, (c p.1).val + ∑ p ∈ F, (c p.2).val) by omega,
            wPow_add, mul_comm ((-1 : ℤ) ^ F.card), ← zscale_mul, zscale_neg_one,
            ← zmul_zscale_right]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
          Finset.sum_neg_distrib, ← zmul_sum_right, ← zmul_sum_right,
          ← sub_eq_add_neg, ← zmul_sub_left]
    · intro F1 hF1 F2 hF2 heq
      have h1 : e ∉ F1 := fun h => he (Finset.mem_powerset.mp hF1 h)
      have h2 : e ∉ F2 := fun h => he (Finset.mem_powerset.mp hF2 h)
      have h' := congrArg (fun S => S.erase e) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h'
  · rw [Finset.disjoint_left]
    intro F hF1 hF2
    simp only [Finset.mem_image] at hF2
    rcases hF2 with ⟨G, _, rfl⟩
    exact he (Finset.mem_powerset.mp hF1 (Finset.mem_insert_self e G))

private lemma znorm_polyP {n : ℕ} (E : Finset (Fin n × Fin n)) (c : Fin n → Fin 3) :
    znorm (polyP E c) = if ∀ e ∈ E, c e.1 ≠ c e.2 then (3 : ℤ) ^ E.card else 0 := by
  induction E using Finset.induction_on with
  | empty =>
    simp [polyP, wPow, zscale, znorm]
  | insert e E he ih =>
    rw [polyP_insert E e he c, znorm_zmul, znorm_wPow_sub, ih, Finset.card_insert_of_notMem he]
    by_cases h1 : c e.1 = c e.2
    · have hnot : ¬ ∀ p ∈ insert e E, c p.1 ≠ c p.2 := fun h => h e (Finset.mem_insert_self e E) h1
      rw [if_pos h1, if_neg hnot, zero_mul]
    · by_cases h2 : ∀ p ∈ E, c p.1 ≠ c p.2
      · have hall : ∀ p ∈ insert e E, c p.1 ≠ c p.2 := by
          intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpE
          · exact h1
          · exact h2 p hpE
        rw [if_neg h1, if_pos h2, if_pos hall, pow_succ]; ring
      · have hnot : ¬ ∀ p ∈ insert e E, c p.1 ≠ c p.2 := fun h => h2 (fun p hp => h p (Finset.mem_insert_of_mem hp))
        rw [if_neg h1, if_neg h2, if_neg hnot, mul_zero]

private lemma sum_proj_eq_card {n : ℕ} (A : Finset (Fin n × Fin n)) (proj : Fin n × Fin n → Fin n)
    (c : Fin n → Fin 3) :
    ∑ e ∈ A, (c (proj e)).val = ∑ v : Fin n, (A.filter fun p => proj p = v).card * (c v).val := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.sum_insert ha, ih]
    have hstep : ∀ v : Fin n,
        ((insert a A).filter fun p => proj p = v).card * (c v).val =
          (A.filter fun p => proj p = v).card * (c v).val +
            if proj a = v then (c v).val else 0 := by
      intro v
      rw [Finset.filter_insert]
      by_cases hv : proj a = v
      · have ha' : a ∉ A.filter (fun p => proj p = v) := fun h => ha (Finset.mem_filter.mp h).1
        simp only [hv, ite_true, Finset.card_insert_of_notMem ha']
        ring
      · simp [hv]
    simp_rw [hstep, Finset.sum_add_distrib]
    have hsing : ∑ v : Fin n, (if proj a = v then (c v).val else 0) = (c (proj a)).val := by
      simp
    rw [hsing, Nat.add_comm]

private lemma sum_mod_eq_mod {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ a ∈ s, f a % 3 = g a % 3) :
    (∑ a ∈ s, f a) % 3 = (∑ a ∈ s, g a) % 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, Nat.add_mod (g a),
        h a (Finset.mem_insert_self a s), ih (fun x hx => h x (Finset.mem_insert_of_mem hx))]

private lemma parseval_identity (n : ℕ) (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) :
    let E : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true
    let S : (Fin n → Fin 3) → ℤ := fun r =>
      ∑ F ∈ E.powerset,
        (if ∀ v : Fin n, (((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
              (F.filter fun p : Fin n × Fin n => p.2 = v).card) % 3 = (r v).val
         then (-1 : ℤ) ^ F.card else 0)
    (∑ r : Fin n → Fin 3, S r ^ 2) * 3 ^ n =
      3 ^ E.card * ((Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card : ℤ) := by
  intro E S
  -- Step 1: Express polyP E c as Fourier sum over r
  have hP_eq : ∀ c : Fin n → Fin 3,
      polyP E c = ∑ r : Fin n → Fin 3, zscale (S r) (wPow (∑ v : Fin n, (r v).val * (c v).val)) := by
    intro c
    let rOf : Finset (Fin n × Fin n) → (Fin n → Fin 3) := fun F v =>
      ⟨(((E \ F).filter fun p => p.1 = v).card + (F.filter fun p => p.2 = v).card) % 3, Nat.mod_lt _ (by omega)⟩
    have hS_eq : ∀ r : Fin n → Fin 3,
        S r = ∑ F ∈ E.powerset, if rOf F = r then (-1 : ℤ) ^ F.card else 0 := by
      intro r
      apply Finset.sum_congr rfl
      intro F _
      have hiff : (∀ v : Fin n, (((E \ F).filter fun p => p.1 = v).card +
            (F.filter fun p => p.2 = v).card) % 3 = (r v).val) ↔ rOf F = r := by
        constructor
        · intro hall; funext v; exact Fin.ext (hall v)
        · intro heq v; exact congrArg Fin.val (congrFun heq v)
      simp only [hiff]
    have hexp_eq : ∀ F : Finset (Fin n × Fin n),
        wPow (∑ e ∈ E \ F, (c e.1).val + ∑ e ∈ F, (c e.2).val) =
          wPow (∑ v : Fin n, (rOf F v).val * (c v).val) := by
      intro F
      rw [sum_proj_eq_card (E \ F) Prod.fst c, sum_proj_eq_card F Prod.snd c, ← Finset.sum_add_distrib]
      apply wPow_eq_of_mod_eq
      apply sum_mod_eq_mod
      intro v _
      rw [← Nat.add_mul, Nat.mul_mod, Nat.mul_mod (rOf F v).val]
      simp [rOf, Nat.mod_mod]
    simp_rw [hS_eq, zscale_sum_left]
    rw [Finset.sum_comm]
    unfold polyP
    apply Finset.sum_congr rfl
    intro F _
    have hinner : ∑ r : Fin n → Fin 3,
          zscale (if rOf F = r then (-1 : ℤ) ^ F.card else 0) (wPow (∑ v : Fin n, (r v).val * (c v).val)) =
        zscale ((-1 : ℤ) ^ F.card) (wPow (∑ v : Fin n, (rOf F v).val * (c v).val)) := by
      rw [Finset.sum_eq_single (rOf F)]
      · simp
      · intro r _ hne; simp [Ne.symm hne, zscale_zero_left]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner, hexp_eq F]
  -- Step 2: Sum znorm (polyP E c) over all c in two ways
  have hWay1 : ∑ c : Fin n → Fin 3, znorm (polyP E c) =
      3 ^ E.card * ((Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card : ℤ) := by
    have hcol_iff : ∀ c : Fin n → Fin 3,
        (∀ e ∈ E, c e.1 ≠ c e.2) ↔ (∀ u v : Fin n, adj u v = true → c u ≠ c v) := by
      intro c
      constructor
      · intro hE u v huv
        by_cases hlt : u < v
        · exact hE (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, huv⟩)
        · by_cases heq : u = v
          · subst heq; rw [hirr u] at huv; cases huv
          · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            have hvu : adj v u = true := by rw [hsym]; exact huv
            exact Ne.symm (hE (v, u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hvu⟩))
      · intro hall e he
        exact hall e.1 e.2 (Finset.mem_filter.mp he).2.2
    simp_rw [znorm_polyP, hcol_iff]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hWay2 : ∑ c : Fin n → Fin 3, znorm (polyP E c) = (∑ r : Fin n → Fin 3, S r ^ 2) * 3 ^ n := by
    have hfst : ∑ c : Fin n → Fin 3, znorm (polyP E c) =
        (∑ c : Fin n → Fin 3, zmul (polyP E c) (zconj (polyP E c))).1 := by
      rw [Prod.fst_sum]
      apply Finset.sum_congr rfl
      intro c _; exact (zmul_zconj_fst (polyP E c)).symm
    rw [hfst]
    have hprod : ∑ c : Fin n → Fin 3, zmul (polyP E c) (zconj (polyP E c)) =
        ∑ r : Fin n → Fin 3, ∑ r' : Fin n → Fin 3,
          zscale (S r * S r')
            (∑ c : Fin n → Fin 3,
              wPow ((∑ v : Fin n, (r v).val * (c v).val) + 2 * (∑ v : Fin n, (r' v).val * (c v).val))) := by
      have hterm : ∀ c : Fin n → Fin 3,
          zmul (polyP E c) (zconj (polyP E c)) =
            ∑ r : Fin n → Fin 3, ∑ r' : Fin n → Fin 3,
              zscale (S r * S r')
                (wPow ((∑ v : Fin n, (r v).val * (c v).val) + 2 * (∑ v : Fin n, (r' v).val * (c v).val))) := by
        intro c
        rw [hP_eq c, zconj_sum, zmul_sum_left]
        apply Finset.sum_congr rfl
        intro r _
        rw [zmul_sum_right]
        apply Finset.sum_congr rfl
        intro r' _
        rw [zconj_zscale, zmul_zscale_left, zmul_zscale_right, zscale_mul, zconj_wPow, ← wPow_add]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r' _
      rw [zscale_sum_right]
    rw [hprod]
    simp_rw [sum_wPow_vec]
    have hdiag : ∀ r : Fin n → Fin 3,
        (∑ r' : Fin n → Fin 3, zscale (S r * S r') (if r = r' then ((3 : ℤ) ^ n, 0) else 0)) =
          (S r ^ 2 * 3 ^ n, 0) := by
      intro r
      rw [Finset.sum_eq_single r]
      · simp only [ite_true, zscale, mul_zero, sq]
      · intro r' _ hne; simp [Ne.symm hne, zscale_zero_right]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hdiag, Prod.fst_sum, ← Finset.sum_mul]
  rw [← hWay2, hWay1]

lemma main_proof :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  let E : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true
  let S : (Fin n → Fin 3) → ℤ := fun r =>
    ∑ F ∈ E.powerset,
      (if ∀ v : Fin n, (((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
            (F.filter fun p : Fin n × Fin n => p.2 = v).card) % 3 = (r v).val
       then (-1 : ℤ) ^ F.card else 0)
  (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) → ∀ r : Fin n → Fin 3, S r = 0 := by
  intro n adj hsym hirr E S hno r
  have hid := parseval_identity n adj hsym hirr
  change (∑ r : Fin n → Fin 3, S r ^ 2) * 3 ^ n =
    3 ^ E.card * ((Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card : ℤ) at hid
  have hemp : (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v) = ∅ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hc; exact hno ⟨c, hc⟩
  rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hid
  have hpow : (3 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hsum0 : ∑ r : Fin n → Fin 3, S r ^ 2 = 0 := (mul_eq_zero.mp hid).resolve_right hpow
  have hnonneg : ∀ r' ∈ (Finset.univ : Finset (Fin n → Fin 3)), (0 : ℤ) ≤ S r' ^ 2 := fun r' _ => sq_nonneg _
  have hsq0 : S r ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 r (Finset.mem_univ r)
  exact sq_eq_zero_iff.mp hsq0

end PEqualNP.Outside.L_lib_24930_aux

theorem PEqualNP.Outside.L_lib_24930 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  let E : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true
  let S : (Fin n → Fin 3) → ℤ := fun r =>
    ∑ F ∈ E.powerset,
      (if ∀ v : Fin n, (((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
            (F.filter fun p : Fin n × Fin n => p.2 = v).card) % 3 = (r v).val
       then (-1 : ℤ) ^ F.card else 0)
  (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) → ∀ r : Fin n → Fin 3, S r = 0 :=
  PEqualNP.Outside.L_lib_24930_aux.main_proof
