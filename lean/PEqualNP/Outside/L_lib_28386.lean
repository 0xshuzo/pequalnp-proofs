import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28386_aux

open PEqualNP.TensorRank

theorem hasRankLE_of_fintype {R : Type} [CommSemiring R] {a b c : ℕ} {ι : Type} [Fintype ι]
    (T : Tensor3 R a b c) (u : ι → Fin a → R) (v : ι → Fin b → R) (w : ι → Fin c → R)
    (h : ∀ i j k, T i j k = ∑ t, u t i * v t j * w t k) : HasRankLE T (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  refine ⟨fun t => u (e.symm t), fun t => v (e.symm t), fun t => w (e.symm t), ?_⟩
  funext i j k
  simp only [rankOneSum, h]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

theorem hasRankLE_mono {R : Type} [CommSemiring R] {a b c r s : ℕ} {T : Tensor3 R a b c}
    (h : HasRankLE T r) (hrs : r ≤ s) : HasRankLE T s := by
  obtain ⟨u, v, w, rfl⟩ := h
  have hc : Fintype.card (Fin r ⊕ Fin (s - r)) = s := by simp; omega
  rw [← hc]
  refine hasRankLE_of_fintype _ (Sum.elim u (fun _ _ => 0)) (Sum.elim v (fun _ _ => 0))
    (Sum.elim w (fun _ _ => 0)) ?_
  intro i j k
  simp [rankOneSum, Fintype.sum_sum_type]

theorem restrict {R : Type} [CommSemiring R] {a b c a' b' c' r : ℕ} {T : Tensor3 R a b c}
    (h : HasRankLE T r) (f : Fin a' → Fin a) (g : Fin b' → Fin b) (k : Fin c' → Fin c) :
    HasRankLE (fun i j l => T (f i) (g j) (k l)) r := by
  obtain ⟨u, v, w, rfl⟩ := h
  exact ⟨fun t i => u t (f i), fun t j => v t (g j), fun t l => w t (k l), rfl⟩

theorem add {R : Type} [CommSemiring R] {a b c r s : ℕ} {T T' : Tensor3 R a b c}
    (h : HasRankLE T r) (h' : HasRankLE T' s) : HasRankLE (T + T') (r + s) := by
  obtain ⟨u, v, w, rfl⟩ := h
  obtain ⟨u', v', w', rfl⟩ := h'
  have hc : Fintype.card (Fin r ⊕ Fin s) = r + s := by simp
  rw [← hc]
  refine hasRankLE_of_fintype _ (Sum.elim u u') (Sum.elim v v') (Sum.elim w w') ?_
  intro i j k
  simp [rankOneSum, Fintype.sum_sum_type]

theorem kron {R : Type} [CommSemiring R] {a b c a' b' c' r s : ℕ} {T : Tensor3 R a b c}
    {T' : Tensor3 R a' b' c'} (h : HasRankLE T r) (h' : HasRankLE T' s) :
    HasRankLE (fun (i : Fin (a * a')) (j : Fin (b * b')) (k : Fin (c * c')) =>
      T (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm k).1 *
        T' (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm k).2)
      (r * s) := by
  obtain ⟨u, v, w, rfl⟩ := h
  obtain ⟨u', v', w', rfl⟩ := h'
  have hc : Fintype.card (Fin r × Fin s) = r * s := by simp
  rw [← hc]
  refine hasRankLE_of_fintype _
    (fun t i => u t.1 (finProdFinEquiv.symm i).1 * u' t.2 (finProdFinEquiv.symm i).2)
    (fun t j => v t.1 (finProdFinEquiv.symm j).1 * v' t.2 (finProdFinEquiv.symm j).2)
    (fun t k => w t.1 (finProdFinEquiv.symm k).1 * w' t.2 (finProdFinEquiv.symm k).2) ?_
  intro i j k
  simp only [rankOneSum]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun t1 _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t2 _ => ?_)
  ring

theorem swap12 {R : Type} [CommSemiring R] {a b c r : ℕ} {T : Tensor3 R a b c}
    (h : HasRankLE T r) : HasRankLE (fun (j : Fin b) (i : Fin a) (k : Fin c) => T i j k) r := by
  obtain ⟨u, v, w, rfl⟩ := h
  refine ⟨v, u, w, ?_⟩
  funext j i k
  simp only [rankOneSum]
  exact Finset.sum_congr rfl (fun t _ => by ring)

theorem rot {R : Type} [CommSemiring R] {a b c r : ℕ} {T : Tensor3 R a b c}
    (h : HasRankLE T r) : HasRankLE (fun (k : Fin c) (i : Fin a) (j : Fin b) => T i j k) r := by
  obtain ⟨u, v, w, rfl⟩ := h
  refine ⟨w, u, v, ?_⟩
  funext k i j
  simp only [rankOneSum]
  exact Finset.sum_congr rfl (fun t _ => by ring)

theorem flat_rank_le {K : Type} [CommRing K] [Nontrivial K] {a b c r : ℕ} (T : Tensor3 K a b c)
    (h : HasRankLE T r) :
    (Matrix.of fun (i : Fin a) (jk : Fin b × Fin c) => T i jk.1 jk.2).rank ≤ r := by
  obtain ⟨u, v, w, rfl⟩ := h
  have hfac : (Matrix.of fun (i : Fin a) (jk : Fin b × Fin c) => rankOneSum u v w i jk.1 jk.2) =
      (Matrix.of fun (i : Fin a) (t : Fin r) => u t i) *
        (Matrix.of fun (t : Fin r) (jk : Fin b × Fin c) => v t jk.1 * w t jk.2) := by
    ext i jk
    simp [rankOneSum, Matrix.mul_apply, mul_assoc]
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem le_rank_of_mul_eq_one {K : Type} [CommRing K] [Nontrivial K] {α : Type} [Fintype α]
    {n : ℕ} (M : Matrix (Fin n) α K) (P : Matrix α (Fin n) K) (h : M * P = 1) :
    n ≤ M.rank := by
  have h1 : (M * P).rank ≤ M.rank := Matrix.rank_mul_le_left _ _
  rw [h, Matrix.rank_one, Fintype.card_fin] at h1
  exact h1

def unitT (K : Type) [CommRing K] (n : ℕ) : Tensor3 K n n n :=
  fun i j k => if i = j ∧ j = k then 1 else 0

theorem unit_upper (K : Type) [CommRing K] (n : ℕ) : HasRankLE (unitT K n) n := by
  refine ⟨fun t i => if t = i then 1 else 0, fun t j => if t = j then 1 else 0,
    fun t k => if t = k then 1 else 0, ?_⟩
  funext i j k
  simp only [rankOneSum, unitT]
  rw [Fintype.sum_eq_single i]
  · by_cases hij : i = j <;> by_cases hjk : j = k <;> simp_all
  · intro t ht
    simp [ht]

theorem unit_lower {K : Type} [CommRing K] [Nontrivial K] {n r : ℕ}
    (h : HasRankLE (unitT K n) r) : n ≤ r := by
  refine le_trans ?_ (flat_rank_le _ h)
  refine le_rank_of_mul_eq_one _ (Matrix.of fun (jk : Fin n × Fin n) (i : Fin n) =>
    if jk.1 = i ∧ jk.2 = i then (1 : K) else 0) ?_
  ext i i'
  rw [Matrix.mul_apply, Fintype.sum_eq_single (i', i')]
  · by_cases h : i = i' <;> simp [unitT, Matrix.one_apply, h]
  · intro x hx
    have : ¬ (x.1 = i' ∧ x.2 = i') := fun h => hx (Prod.ext h.1 h.2)
    simp [this]

end PEqualNP.Outside.L_lib_28386_aux

theorem PEqualNP.Outside.L_lib_28386 :
  (∀ (K : Type) [CommRing K] [Nontrivial K] (a b c r : ℕ) (T : PEqualNP.TensorRank.Tensor3 K a b c),
      PEqualNP.TensorRank.HasRankLE T r →
      Matrix.rank (Matrix.of fun (i : Fin a) (p : Fin b × Fin c) => T i p.1 p.2) ≤ r ∧
      Matrix.rank (Matrix.of fun (j : Fin b) (p : Fin a × Fin c) => T p.1 j p.2) ≤ r ∧
      Matrix.rank (Matrix.of fun (k : Fin c) (p : Fin a × Fin b) => T p.1 p.2 k) ≤ r) ∧
  (∀ (K : Type) [CommRing K] [Nontrivial K] (n r : ℕ),
      (PEqualNP.TensorRank.HasRankLE (fun (i j k : Fin n) => if i = j ∧ j = k then (1 : K) else 0) r ↔ n ≤ r)) ∧
  (∀ (R : Type) [CommSemiring R] (a b c a' b' c' r : ℕ) (T : PEqualNP.TensorRank.Tensor3 R a b c)
      (f : Fin a' → Fin a) (g : Fin b' → Fin b) (h : Fin c' → Fin c),
      PEqualNP.TensorRank.HasRankLE T r →
      PEqualNP.TensorRank.HasRankLE (fun (i : Fin a') (j : Fin b') (k : Fin c') => T (f i) (g j) (h k)) r) ∧
  (∀ (R : Type) [CommSemiring R] (a b c r s : ℕ) (T T' : PEqualNP.TensorRank.Tensor3 R a b c),
      PEqualNP.TensorRank.HasRankLE T r → PEqualNP.TensorRank.HasRankLE T' s →
      PEqualNP.TensorRank.HasRankLE (fun (i : Fin a) (j : Fin b) (k : Fin c) => T i j k + T' i j k) (r + s)) ∧
  (∀ (R : Type) [CommSemiring R] (a b c a' b' c' r s : ℕ) (T : PEqualNP.TensorRank.Tensor3 R a b c)
      (T' : PEqualNP.TensorRank.Tensor3 R a' b' c'),
      PEqualNP.TensorRank.HasRankLE T r → PEqualNP.TensorRank.HasRankLE T' s →
      PEqualNP.TensorRank.HasRankLE
        (fun (i : Fin (a * a')) (j : Fin (b * b')) (k : Fin (c * c')) =>
          T (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm k).1 *
          T' (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm k).2) (r * s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ a b c r T h
    have h2 := PEqualNP.Outside.L_lib_28386_aux.flat_rank_le
      (fun (j : Fin b) (i : Fin a) (k : Fin c) => T i j k)
      (PEqualNP.Outside.L_lib_28386_aux.swap12 h)
    have h3 := PEqualNP.Outside.L_lib_28386_aux.flat_rank_le
      (fun (k : Fin c) (i : Fin a) (j : Fin b) => T i j k)
      (PEqualNP.Outside.L_lib_28386_aux.rot h)
    exact ⟨PEqualNP.Outside.L_lib_28386_aux.flat_rank_le T h, h2, h3⟩
  · intro K _ _ n r
    exact ⟨fun h => PEqualNP.Outside.L_lib_28386_aux.unit_lower (K := K) h,
      fun h => PEqualNP.Outside.L_lib_28386_aux.hasRankLE_mono
        (PEqualNP.Outside.L_lib_28386_aux.unit_upper K n) h⟩
  · intro R _ a b c a' b' c' r T f g h hT
    exact PEqualNP.Outside.L_lib_28386_aux.restrict hT f g h
  · intro R _ a b c r s T T' h h'
    exact PEqualNP.Outside.L_lib_28386_aux.add h h'
  · intro R _ a b c a' b' c' r s T T' h h'
    exact PEqualNP.Outside.L_lib_28386_aux.kron h h'
