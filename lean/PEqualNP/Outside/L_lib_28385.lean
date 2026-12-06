import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28385_aux

open PEqualNP.TensorRank

theorem hasRankLE_of_fintype {R : Type} [CommSemiring R] {a b c : ℕ} {ι : Type} [Fintype ι]
    (T : Tensor3 R a b c) (u : ι → Fin a → R) (v : ι → Fin b → R) (w : ι → Fin c → R)
    (h : ∀ i j k, T i j k = ∑ t, u t i * v t j * w t k) : HasRankLE T (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  refine ⟨fun t => u (e.symm t), fun t => v (e.symm t), fun t => w (e.symm t), ?_⟩
  funext i j k
  simp only [rankOneSum, h]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

theorem eq_iff_div_mod {n P Q : ℕ} : P = Q ↔ P / n = Q / n ∧ P % n = Q % n := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [← Nat.div_add_mod P n, ← Nat.div_add_mod Q n, h1, h2]

theorem lt_mul_of {m p q : ℕ} (hp : p < m) (hq : q < m) : p * m + q < m * m := by
  calc p * m + q < p * m + m := by omega
    _ = (p + 1) * m := by ring
    _ ≤ m * m := Nat.mul_le_mul_right m hp

theorem pos_of_fin {m n : ℕ} (x : Fin (m * n * (m * n))) : 0 < m ∧ 0 < n := by
  have hpos : 0 < m * n * (m * n) := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hm : m ≠ 0 := fun h0 => by simp [h0] at hpos
  have hn : n ≠ 0 := fun h0 => by simp [h0] at hpos
  exact ⟨Nat.pos_of_ne_zero hm, Nat.pos_of_ne_zero hn⟩

theorem fst_lt {m n : ℕ} (x : Fin (m * n * (m * n))) : x.val / (m * n) < m * n := by
  have ⟨hm, hn⟩ := pos_of_fin x
  exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hm hn)).2 x.isLt

theorem snd_lt {m n : ℕ} (x : Fin (m * n * (m * n))) : x.val % (m * n) < m * n := by
  have ⟨hm, hn⟩ := pos_of_fin x
  exact Nat.mod_lt _ (Nat.mul_pos hm hn)

theorem div_lt_of {m n a : ℕ} (hn : 0 < n) (h : a < m * n) : a / n < m :=
  (Nat.div_lt_iff_lt_mul hn).2 h

def phi1 {m n : ℕ} (x : Fin (m * n * (m * n))) : Fin (m * m) :=
  ⟨(x.val / (m * n)) / n * m + (x.val % (m * n)) / n,
    lt_mul_of (div_lt_of (pos_of_fin x).2 (fst_lt x)) (div_lt_of (pos_of_fin x).2 (snd_lt x))⟩

def phi2 {m n : ℕ} (x : Fin (m * n * (m * n))) : Fin (n * n) :=
  ⟨(x.val / (m * n)) % n * n + (x.val % (m * n)) % n,
    lt_mul_of (Nat.mod_lt _ (pos_of_fin x).2) (Nat.mod_lt _ (pos_of_fin x).2)⟩

theorem phi1_mod {m n : ℕ} (x : Fin (m * n * (m * n))) :
    (phi1 x).val % m = (x.val % (m * n)) / n := by
  have hm := (pos_of_fin x).1
  simp only [phi1]
  rw [Nat.mul_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (div_lt_of (pos_of_fin x).2 (snd_lt x))

theorem phi1_div {m n : ℕ} (x : Fin (m * n * (m * n))) :
    (phi1 x).val / m = (x.val / (m * n)) / n := by
  have hm := (pos_of_fin x).1
  simp only [phi1]
  rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (div_lt_of (pos_of_fin x).2 (snd_lt x))]
  simp

theorem phi2_mod {m n : ℕ} (x : Fin (m * n * (m * n))) :
    (phi2 x).val % n = (x.val % (m * n)) % n := by
  have hn := (pos_of_fin x).2
  simp only [phi2]
  rw [Nat.mul_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ hn)

theorem phi2_div {m n : ℕ} (x : Fin (m * n * (m * n))) :
    (phi2 x).val / n = (x.val / (m * n)) % n := by
  have hn := (pos_of_fin x).2
  simp only [phi2]
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn)]
  simp

theorem matMul_split {R : Type} [CommSemiring R] {m n : ℕ} (x y z : Fin (m * n * (m * n))) :
    matMulTensor R (m * n) x y z =
      matMulTensor R m (phi1 x) (phi1 y) (phi1 z) * matMulTensor R n (phi2 x) (phi2 y) (phi2 z) := by
  simp only [matMulTensor, phi1_mod, phi1_div, phi2_mod, phi2_div]
  rw [ite_zero_mul_ite_zero, mul_one]
  have e1 := @eq_iff_div_mod n (x.val % (m * n)) (y.val / (m * n))
  have e2 := @eq_iff_div_mod n (y.val % (m * n)) (z.val / (m * n))
  have e3 := @eq_iff_div_mod n (z.val % (m * n)) (x.val / (m * n))
  refine if_congr ⟨fun hA => ⟨⟨(e1.1 hA.1).1, (e2.1 hA.2.1).1, (e3.1 hA.2.2).1⟩,
      ⟨(e1.1 hA.1).2, (e2.1 hA.2.1).2, (e3.1 hA.2.2).2⟩⟩, ?_⟩ rfl rfl
  rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩
  exact ⟨e1.2 ⟨a1, b1⟩, e2.2 ⟨a2, b2⟩, e3.2 ⟨a3, b3⟩⟩

theorem matMul_mul {R : Type} [CommSemiring R] {m n r s : ℕ}
    (hm : HasRankLE (matMulTensor R m) r) (hn : HasRankLE (matMulTensor R n) s) :
    HasRankLE (matMulTensor R (m * n)) (r * s) := by
  obtain ⟨u, v, w, huvw⟩ := hm
  obtain ⟨u', v', w', huvw'⟩ := hn
  have hc : Fintype.card (Fin r × Fin s) = r * s := by simp
  rw [← hc]
  refine hasRankLE_of_fintype _ (fun t x => u t.1 (phi1 x) * u' t.2 (phi2 x))
    (fun t y => v t.1 (phi1 y) * v' t.2 (phi2 y)) (fun t z => w t.1 (phi1 z) * w' t.2 (phi2 z)) ?_
  intro x y z
  rw [matMul_split, ← huvw, ← huvw', Fintype.sum_prod_type]
  simp only [rankOneSum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun t1 _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t2 _ => ?_)
  ring

theorem matMul_one (R : Type) [CommSemiring R] : HasRankLE (matMulTensor R 1) 1 := by
  refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, ?_⟩
  funext x y z
  simp [rankOneSum, matMulTensor]

theorem matMul_pow {R : Type} [CommSemiring R] {n r : ℕ} (h : HasRankLE (matMulTensor R n) r) :
    ∀ k : ℕ, HasRankLE (matMulTensor R (n ^ k)) (r ^ k)
  | 0 => by simpa using matMul_one R
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact matMul_mul (matMul_pow h k) h

def su : Fin 7 → Fin 4 → ℤ :=
  ![![1, 0, 0, 1], ![0, 0, 1, 1], ![1, 0, 0, 0], ![0, 0, 0, 1], ![1, 1, 0, 0], ![-1, 0, 1, 0],
    ![0, 1, 0, -1]]

def sv : Fin 7 → Fin 4 → ℤ :=
  ![![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, -1], ![-1, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 0],
    ![0, 0, 1, 1]]

def sw : Fin 7 → Fin 4 → ℤ :=
  ![![1, 0, 0, 1], ![0, 1, 0, -1], ![0, 0, 1, 1], ![1, 1, 0, 0], ![-1, 0, 1, 0], ![0, 0, 0, 1],
    ![1, 0, 0, 0]]

theorem strassen_int_pt : ∀ x y z : Fin (2 * 2),
    rankOneSum su sv sw x y z = matMulTensor ℤ 2 x y z := by
  decide +kernel

theorem strassen_int : HasRankLE (matMulTensor ℤ 2) 7 :=
  ⟨su, sv, sw, funext fun x => funext fun y => funext fun z => strassen_int_pt x y z⟩

theorem of_int {R : Type} [CommRing R] {n r : ℕ} (h : HasRankLE (matMulTensor ℤ n) r) :
    HasRankLE (matMulTensor R n) r := by
  obtain ⟨u, v, w, huvw⟩ := h
  refine ⟨fun t i => (u t i : R), fun t j => (v t j : R), fun t k => (w t k : R), ?_⟩
  funext x y z
  have hx := congrFun (congrFun (congrFun huvw x) y) z
  simp only [rankOneSum] at hx ⊢
  have hc : (∑ t, (u t x : R) * (v t y : R) * (w t z : R)) =
      ((∑ t, u t x * v t y * w t z : ℤ) : R) := by push_cast; rfl
  rw [hc, hx]
  unfold matMulTensor
  split_ifs <;> simp

end PEqualNP.Outside.L_lib_28385_aux

theorem PEqualNP.Outside.L_lib_28385 :
  (∀ (R : Type) [CommSemiring R] (d e p q : ℕ),
      PEqualNP.TensorRank.HasRankLE (PEqualNP.TensorRank.matMulTensor R d) p →
      PEqualNP.TensorRank.HasRankLE (PEqualNP.TensorRank.matMulTensor R e) q →
      PEqualNP.TensorRank.HasRankLE (PEqualNP.TensorRank.matMulTensor R (d * e)) (p * q)) ∧
  (∀ (R : Type) [CommSemiring R] (d p k : ℕ),
      PEqualNP.TensorRank.HasRankLE (PEqualNP.TensorRank.matMulTensor R d) p →
      PEqualNP.TensorRank.HasRankLE (PEqualNP.TensorRank.matMulTensor R (d ^ k)) (p ^ k)) ∧
  (∀ (R : Type) [CommRing R] (k : ℕ),
      PEqualNP.TensorRank.HasRankLE (PEqualNP.TensorRank.matMulTensor R (2 ^ k)) (7 ^ k)) :=
  ⟨fun _ _ _ _ _ _ hm hn => PEqualNP.Outside.L_lib_28385_aux.matMul_mul hm hn,
   fun _ _ _ _ k h => PEqualNP.Outside.L_lib_28385_aux.matMul_pow h k,
   fun _ _ k => PEqualNP.Outside.L_lib_28385_aux.matMul_pow
     (PEqualNP.Outside.L_lib_28385_aux.of_int PEqualNP.Outside.L_lib_28385_aux.strassen_int) k⟩
