import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24817_aux

open PEqualNP.UniformTemplate

private lemma adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [Nat.min_comm, Nat.max_comm, bne_comm]

private lemma zmod3_tri (a b c : ZMod 3) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) :
    a + b + c = 0 := by
  revert a b c h1 h2 h3
  decide

private lemma zmod3_gadget (cx cy cz ca cb cd ce : ZMod 3)
    (hya : cy ≠ ca) (hza : cz ≠ ca) (hxb : cx ≠ cb) (hzb : cz ≠ cb)
    (hxd : cx ≠ cd) (hyd : cy ≠ cd) (hxe : cx ≠ ce) (hye : cy ≠ ce)
    (hab : ca ≠ cb) (hae : ca ≠ ce) (hbd : cb ≠ cd) :
    cx + cy + cz = 0 := by
  by_cases hxy : cx = cy
  · subst hxy
    have h1 : cx + ca + cb = 0 := zmod3_tri cx ca cb hya hab hxb
    have h2 : cz + ca + cb = 0 := zmod3_tri cz ca cb hza hab hzb
    have hzc : cz = cx := by linear_combination h2 - h1
    rw [hzc]
    exact (by decide : ∀ x : ZMod 3, x + x + x = 0) cx
  · have h1 : cx + cy + cd = 0 := zmod3_tri cx cy cd hxy hyd hxd
    have h2 : cx + cy + ce = 0 := zmod3_tri cx cy ce hxy hye hxe
    have h3 : ca + cy + ce = 0 := zmod3_tri ca cy ce (Ne.symm hya) hye hae
    have h4 : cx + cb + cd = 0 := zmod3_tri cx cb cd hxb hbd hxd
    have hca : ca = cx := by linear_combination h3 - h2
    have hcb : cb = cy := by linear_combination h4 - h1
    rw [hca] at hza
    rw [hcb] at hzb
    exact zmod3_tri cx cy cz hxy (Ne.symm hzb) (Ne.symm hza)

private lemma threeCol_to_zmod3 {n m : ℕ} (h : threeCol n m = true) :
    ∃ f : ℕ → ZMod 3, ∀ u v : ℕ, u < n → v < n → adj m u v = true → f u ≠ f v := by
  unfold threeCol at h
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
  rcases h with ⟨c, _, hc⟩
  refine ⟨fun u => (dig 3 c (u + 1) : ZMod 3), ?_⟩
  intro u v hu hv hadj
  rcases hc u hu v hv with hno | hne
  · rw [hadj] at hno; cases hno
  · intro heq
    have h1 : dig 3 c (u + 1) < 3 := Nat.mod_lt _ (by omega)
    have h2 : dig 3 c (v + 1) < 3 := Nat.mod_lt _ (by omega)
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    exact hne hval

private lemma perm_zmod3 (p0 p1 p2 : ZMod 3) (h01 : p0 ≠ p1) (h12 : p1 ≠ p2) (h02 : p0 ≠ p2)
    (a b : ZMod 3) (hab : a ≠ b) :
    (if a = p0 then (0 : ZMod 3) else if a = p1 then 1 else 2) ≠
    (if b = p0 then (0 : ZMod 3) else if b = p1 then 1 else 2) := by
  revert p0 p1 p2 h01 h12 h02 a b hab
  decide

private lemma zmod3_coeffs_eq (al be ga : ZMod 3)
    (h1 : al * 0 + be * 1 + ga * 2 = 0)
    (h2 : al * 1 + be * 0 + ga * 2 = 0) :
    al = be ∧ be = ga := by
  revert al be ga h1 h2
  decide

lemma main_proof :
∀ (n m k : ℕ) (t1 t2 t3 : Fin k → ℕ) (lam : Fin k → ZMod 3) (a b c : ℕ) (al be ga : ZMod 3),
  (∀ i : Fin k, t1 i < n ∧ t2 i < n ∧ t3 i < n ∧ PEqualNP.UniformTemplate.adj m (t1 i) (t2 i) = true ∧ PEqualNP.UniformTemplate.adj m (t2 i) (t3 i) = true ∧ PEqualNP.UniformTemplate.adj m (t1 i) (t3 i) = true) →
  a < n → b < n → c < n → PEqualNP.UniformTemplate.adj m a b = true → PEqualNP.UniformTemplate.adj m b c = true → PEqualNP.UniformTemplate.adj m a c = true →
  (∀ x : ℕ → ZMod 3, ∑ i : Fin k, lam i * (x (t1 i) + x (t2 i) + x (t3 i)) = al * x a + be * x b + ga * x c) →
  ¬ (al = be ∧ be = ga) →
  PEqualNP.UniformTemplate.threeCol n m = false := by
  intro n m k t1 t2 t3 lam a b c al be ga htri ha hb hc hab hbc hac hsum hne
  by_contra h3
  have h3t : threeCol n m = true := Bool.eq_true_of_not_eq_false h3
  obtain ⟨f, hf⟩ := threeCol_to_zmod3 h3t
  have hfab : f a ≠ f b := hf a b ha hb hab
  have hfbc : f b ≠ f c := hf b c hb hc hbc
  have hfac : f a ≠ f c := hf a c ha hc hac
  let x1 : ℕ → ZMod 3 := fun u => if f u = f a then 0 else if f u = f b then 1 else 2
  have hx1_prop : ∀ u v : ℕ, u < n → v < n → adj m u v = true → x1 u ≠ x1 v :=
    fun u v hu hv hadj => perm_zmod3 (f a) (f b) (f c) hfab hfbc hfac (f u) (f v) (hf u v hu hv hadj)
  have h1 : al * 0 + be * 1 + ga * 2 = 0 := by
    have hs := hsum x1
    have hlhs : ∑ i : Fin k, lam i * (x1 (t1 i) + x1 (t2 i) + x1 (t3 i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨h1i, h2i, h3i, h12i, h23i, h13i⟩ := htri i
      rw [zmod3_tri (x1 (t1 i)) (x1 (t2 i)) (x1 (t3 i))
        (hx1_prop _ _ h1i h2i h12i) (hx1_prop _ _ h2i h3i h23i) (hx1_prop _ _ h1i h3i h13i),
        mul_zero]
    have hxa : x1 a = 0 := by simp [x1]
    have hxb : x1 b = 1 := by simp [x1, Ne.symm hfab]
    have hxc : x1 c = 2 := by simp [x1, Ne.symm hfac, Ne.symm hfbc]
    rw [hlhs, hxa, hxb, hxc] at hs
    exact hs.symm
  let x2 : ℕ → ZMod 3 := fun u => if f u = f b then 0 else if f u = f a then 1 else 2
  have hx2_prop : ∀ u v : ℕ, u < n → v < n → adj m u v = true → x2 u ≠ x2 v :=
    fun u v hu hv hadj => perm_zmod3 (f b) (f a) (f c) (Ne.symm hfab) hfac hfbc (f u) (f v) (hf u v hu hv hadj)
  have h2 : al * 1 + be * 0 + ga * 2 = 0 := by
    have hs := hsum x2
    have hlhs : ∑ i : Fin k, lam i * (x2 (t1 i) + x2 (t2 i) + x2 (t3 i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨h1i, h2i, h3i, h12i, h23i, h13i⟩ := htri i
      rw [zmod3_tri (x2 (t1 i)) (x2 (t2 i)) (x2 (t3 i))
        (hx2_prop _ _ h1i h2i h12i) (hx2_prop _ _ h2i h3i h23i) (hx2_prop _ _ h1i h3i h13i),
        mul_zero]
    have hxa : x2 a = 1 := by simp [x2, hfab]
    have hxb : x2 b = 0 := by simp [x2]
    have hxc : x2 c = 2 := by simp [x2, Ne.symm hfbc, Ne.symm hfac]
    rw [hlhs, hxa, hxb, hxc] at hs
    exact hs.symm
  exact hne (zmod3_coeffs_eq al be ga h1 h2)

end PEqualNP.Outside.L_lib_24817_aux

theorem PEqualNP.Outside.L_lib_24817 :
∀ (n m k : ℕ) (t1 t2 t3 : Fin k → ℕ) (lam : Fin k → ZMod 3) (a b c : ℕ) (al be ga : ZMod 3),
  (∀ i : Fin k, t1 i < n ∧ t2 i < n ∧ t3 i < n ∧ PEqualNP.UniformTemplate.adj m (t1 i) (t2 i) = true ∧ PEqualNP.UniformTemplate.adj m (t2 i) (t3 i) = true ∧ PEqualNP.UniformTemplate.adj m (t1 i) (t3 i) = true) →
  a < n → b < n → c < n → PEqualNP.UniformTemplate.adj m a b = true → PEqualNP.UniformTemplate.adj m b c = true → PEqualNP.UniformTemplate.adj m a c = true →
  (∀ x : ℕ → ZMod 3, ∑ i : Fin k, lam i * (x (t1 i) + x (t2 i) + x (t3 i)) = al * x a + be * x b + ga * x c) →
  ¬ (al = be ∧ be = ga) →
  PEqualNP.UniformTemplate.threeCol n m = false :=
  PEqualNP.Outside.L_lib_24817_aux.main_proof
