import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_115_aux

abbrev Mat4 := Fin 4 × Fin 4 → ℂ
abbrev Row4 := Fin 4 → ℂ

def rowProj (i : Fin 4) : Mat4 →ₗ[ℂ] Row4 :=
  LinearMap.funLeft ℂ ℂ (fun j : Fin 4 => (i, j))

def rowEmbed (i : Fin 4) : Row4 →ₗ[ℂ] Mat4 where
  toFun r p := if p.1 = i then r p.2 else 0
  map_add' r s := by ext ⟨i', j⟩; by_cases h : i' = i <;> simp [h]
  map_smul' c r := by ext ⟨i', j⟩; by_cases h : i' = i <;> simp [h]

def upd (x : Mat4) (i : Fin 4) (r : Row4) : Mat4 :=
  fun p => if p.1 = i then r p.2 else x p

lemma upd_self (x : Mat4) (i : Fin 4) : upd x i (rowProj i x) = x := by
  ext ⟨i', j⟩; by_cases h : i' = i <;> simp [upd, rowProj, h]

lemma upd_upd_same (x : Mat4) (i : Fin 4) (r s : Row4) :
    upd (upd x i r) i s = upd x i s := by
  ext ⟨i', j⟩; by_cases h : i' = i <;> simp [upd, h]

lemma upd_comm (x : Mat4) {a b : Fin 4} (hab : a ≠ b) (ra rb : Row4) :
    upd (upd x a ra) b rb = upd (upd x b rb) a ra := by
  ext ⟨i', j⟩
  by_cases ha : i' = a <;> by_cases hb : i' = b
  · exact absurd (ha.symm.trans hb) hab
  · simp [upd, ha, hab]
  · simp [upd, hb, hab.symm]
  · simp [upd, ha, hb]

lemma eval_permPoly_eq (x : Mat4) :
    MvPolynomial.eval x (PEqualNP.Gct.permPoly ℂ 4) =
      ∑ σ : Equiv.Perm (Fin 4), ∏ j : Fin 4, x (σ j, j) := by
  simp [PEqualNP.Gct.permPoly, Matrix.permanent, Matrix.mvPolynomialX, map_sum, map_prod]

lemma perm_upd_add (x : Mat4) (i : Fin 4) (r s : Row4) :
    MvPolynomial.eval (upd x i (r + s)) (PEqualNP.Gct.permPoly ℂ 4) =
      MvPolynomial.eval (upd x i r) (PEqualNP.Gct.permPoly ℂ 4) +
      MvPolynomial.eval (upd x i s) (PEqualNP.Gct.permPoly ℂ 4) := by
  simp only [eval_permPoly_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hmem : σ.symm i ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have hrest : ∀ (r' : Row4),
      ∏ j ∈ Finset.univ.erase (σ.symm i), upd x i r' (σ j, j) =
      ∏ j ∈ Finset.univ.erase (σ.symm i), x (σ j, j) := by
    intro r'
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : σ j ≠ i := by
      intro heq
      have : j = σ.symm i := by simpa [← heq] using (σ.symm_apply_apply j).symm
      exact (Finset.mem_erase.mp hj).1 this
    simp [upd, hne]
  rw [hrest (r + s), hrest r, hrest s, ← add_mul]
  simp [upd, Pi.add_apply]

lemma perm_upd_smul (x : Mat4) (i : Fin 4) (c : ℂ) (r : Row4) :
    MvPolynomial.eval (upd x i (c • r)) (PEqualNP.Gct.permPoly ℂ 4) =
      c * MvPolynomial.eval (upd x i r) (PEqualNP.Gct.permPoly ℂ 4) := by
  simp only [eval_permPoly_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hmem : σ.symm i ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have hrest : ∀ (r' : Row4),
      ∏ j ∈ Finset.univ.erase (σ.symm i), upd x i r' (σ j, j) =
      ∏ j ∈ Finset.univ.erase (σ.symm i), x (σ j, j) := by
    intro r'
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : σ j ≠ i := by
      intro heq
      have : j = σ.symm i := by simpa [← heq] using (σ.symm_apply_apply j).symm
      exact (Finset.mem_erase.mp hj).1 this
    simp [upd, hne]
  rw [hrest (c • r), hrest r]
  simp [upd, Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma perm_upd_sub (x : Mat4) (i : Fin 4) (r s : Row4) :
    MvPolynomial.eval (upd x i (r - s)) (PEqualNP.Gct.permPoly ℂ 4) =
      MvPolynomial.eval (upd x i r) (PEqualNP.Gct.permPoly ℂ 4) -
      MvPolynomial.eval (upd x i s) (PEqualNP.Gct.permPoly ℂ 4) := by
  have h : r - s = r + (-1 : ℂ) • s := by ext j; simp [sub_eq_add_neg]
  rw [h, perm_upd_add, perm_upd_smul]
  ring

lemma main_proof
    (W : Submodule ℂ Mat4)
    (hW0 : ∀ w ∈ W, MvPolynomial.eval w (PEqualNP.Gct.permPoly ℂ 4) = 0)
    (hrank : (∑ i : Fin 4, Module.finrank ℂ (W.map (rowProj i))) ≤ Module.finrank ℂ W + 1)
    (x : Mat4)
    (hx : ∀ i : Fin 4, rowProj i x ∈ W.map (rowProj i)) :
    MvPolynomial.eval x (PEqualNP.Gct.permPoly ℂ 4) = 0 := by
  let R : Fin 4 → Submodule ℂ Row4 := fun i => W.map (rowProj i)
  let P : Submodule ℂ Mat4 := ⨅ i : Fin 4, (R i).comap (rowProj i)
  have hmemP : ∀ y : Mat4, y ∈ P ↔ ∀ i : Fin 4, rowProj i y ∈ R i := by
    intro y; simp [P, Submodule.mem_iInf]
  have hWleP : W ≤ P := by
    intro w hw
    rw [hmemP]
    intro i
    exact Submodule.mem_map_of_mem hw
  have hxP : x ∈ P := (hmemP x).mpr hx
  -- Build LinearEquiv P ≃ₗ[ℂ] ((i : Fin 4) → R i)
  let eP : P ≃ₗ[ℂ] ((i : Fin 4) → R i) :=
    { toFun := fun y i => ⟨rowProj i y.1, (hmemP y.1).mp y.2 i⟩
      map_add' := fun y z => by ext i j; rfl
      map_smul' := fun c y => by ext i j; rfl
      invFun := fun f => ⟨fun p => (f p.1).1 p.2, (hmemP _).mpr fun i => by
        have : rowProj i (fun p => (f p.1).1 p.2) = (f i).1 := by ext j; rfl
        rw [this]; exact (f i).2⟩
      left_inv := fun y => by ext ⟨i, j⟩; rfl
      right_inv := fun f => by ext i j; rfl }
  have hfinP : Module.finrank ℂ P = ∑ i : Fin 4, Module.finrank ℂ (R i) := by
    rw [eP.finrank_eq, Module.finrank_pi_fintype]
  let W' : Submodule ℂ P := W.comap P.subtype
  have eW : W' ≃ₗ[ℂ] W :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨⟨y.1, hWleP y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfinW' : Module.finrank ℂ W' = Module.finrank ℂ W := eW.finrank_eq
  have hq : Module.finrank ℂ (P ⧸ W') + Module.finrank ℂ W' = Module.finrank ℂ P :=
    Submodule.finrank_quotient_add_finrank W'
  have hfinP' : Module.finrank ℂ P = ∑ i : Fin 4, Module.finrank ℂ (W.map (rowProj i)) := hfinP
  have hq_le : Module.finrank ℂ (P ⧸ W') ≤ 1 := by omega
  by_cases hq0 : Module.finrank ℂ (P ⧸ W') = 0
  · have : Subsingleton (P ⧸ W') := Module.finrank_zero_iff.mp hq0
    have h0 : W'.mkQ ⟨x, hxP⟩ = 0 := Subsingleton.elim _ _
    have hxW : x ∈ W := (Submodule.Quotient.mk_eq_zero W').mp h0
    exact hW0 x hxW
  · have hq1 : Module.finrank ℂ (P ⧸ W') = 1 := by omega
    let b : Module.Basis (Fin 1) ℂ (P ⧸ W') := Module.finBasisOfFinrankEq ℂ (P ⧸ W') hq1
    let φ : P →ₗ[ℂ] ℂ := (b.coord 0).comp W'.mkQ
    have hker : ∀ y : P, φ y = 0 ↔ y.1 ∈ W := by
      intro y
      constructor
      · intro h0
        have hmk : W'.mkQ y = 0 := by
          apply b.ext_elem
          intro k
          have hk : k = 0 := Fin.eq_zero k
          subst hk
          simpa [φ] using h0
        exact (Submodule.Quotient.mk_eq_zero W').mp hmk
      · intro hyW
        have hmk : W'.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero W').mpr hyW
        simp [φ, hmk]
    -- Row embedding into P
    let emb : (i : Fin 4) → R i →ₗ[ℂ] P := fun i =>
      { toFun := fun r => ⟨rowEmbed i r.1, (hmemP _).mpr fun i' => by
          by_cases h : i' = i
          · subst h
            have : rowProj i' (rowEmbed i' r.1) = r.1 := by ext j; simp [rowProj, rowEmbed]
            rw [this]; exact r.2
          · have : rowProj i' (rowEmbed i r.1) = 0 := by ext j; simp [rowProj, rowEmbed, h]
            rw [this]; exact (R i').zero_mem⟩
        map_add' := fun r s => by ext ⟨i', j⟩; by_cases h : i' = i <;> simp [rowEmbed, h]
        map_smul' := fun c r => by ext ⟨i', j⟩; by_cases h : i' = i <;> simp [rowEmbed, h] }
    let φi : (i : Fin 4) → R i →ₗ[ℂ] ℂ := fun i => φ.comp (emb i)
    have hdecomp : ∀ y : P, y = ∑ i : Fin 4, emb i ⟨rowProj i y.1, (hmemP y.1).mp y.2 i⟩ := by
      intro y
      ext ⟨i', j⟩
      simp only [Submodule.coe_sum, Finset.sum_apply, emb, LinearMap.coe_mk, AddHom.coe_mk, rowEmbed]
      rw [Finset.sum_eq_single i']
      · simp [rowProj]
      · intro i _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ i') h
    have hφ_sum : ∀ y : P, φ y = ∑ i : Fin 4, φi i ⟨rowProj i y.1, (hmemP y.1).mp y.2 i⟩ := by
      intro y
      conv_lhs => rw [hdecomp y]
      rw [map_sum]
      rfl
    have hφ_ne : φ ≠ 0 := by
      intro h0
      rcases Submodule.Quotient.mk_surjective W' (b 0) with ⟨y, hy⟩
      have h1 : φ y = 1 := by simp [φ, hy]
      have h2 : φ y = 0 := by simp [h0]
      exact one_ne_zero (h1.symm.trans h2)
    have hex_a : ∃ a : Fin 4, φi a ≠ 0 := by
      by_contra hall
      apply hφ_ne
      ext y
      rw [hφ_sum y]
      have hzero : ∀ i : Fin 4, φi i = 0 := fun i => by by_contra h; exact hall ⟨i, h⟩
      simp [hzero]
    rcases hex_a with ⟨a, ha_ne⟩
    have hex_b : ∃ b : Fin 4, b ≠ a ∧ φi b ≠ 0 := by
      by_contra hall
      have hother : ∀ i : Fin 4, i ≠ a → φi i = 0 := fun i hi => by
        by_contra h; exact hall ⟨i, hi, h⟩
      apply ha_ne
      ext r
      rcases r.2 with ⟨w, hwW, hwr⟩
      have h0 : φ ⟨w, hWleP hwW⟩ = 0 := (hker ⟨w, hWleP hwW⟩).mpr hwW
      rw [hφ_sum ⟨w, hWleP hwW⟩, Finset.sum_eq_single a] at h0
      · have hsub : (⟨rowProj a w, (hmemP w).mp (hWleP hwW) a⟩ : R a) = r := Subtype.ext hwr
        simpa [hsub] using h0
      · intro i _ hne; simp [hother i hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    rcases hex_b with ⟨b', hba, hb_ne⟩
    have hab : a ≠ b' := hba.symm
    have hpick : ∀ i : Fin 4, φi i ≠ 0 → ∃ u : R i, φi i u = 1 := by
      intro i hi
      have hex : ∃ v : R i, φi i v ≠ 0 := by
        by_contra hall; apply hi; ext v; by_contra hv; exact hall ⟨v, hv⟩
      rcases hex with ⟨v, hv⟩
      refine ⟨(φi i v)⁻¹ • v, ?_⟩
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
    rcases hpick a ha_ne with ⟨ua, hua⟩
    rcases hpick b' hb_ne with ⟨ub, hub⟩
    have hupdP : ∀ (y : Mat4) (i : Fin 4) (r : Row4), y ∈ P → r ∈ R i → upd y i r ∈ P := by
      intro y i r hy hr
      rw [hmemP]
      intro i'
      by_cases h : i' = i
      · subst h
        have : rowProj i' (upd y i' r) = r := by ext j; simp [rowProj, upd]
        rw [this]; exact hr
      · have : rowProj i' (upd y i r) = rowProj i' y := by ext j; simp [rowProj, upd, h]
        rw [this]; exact (hmemP y).mp hy i'
    have hφ_upd : ∀ (y : Mat4) (hy : y ∈ P) (i : Fin 4) (r : R i),
        φ ⟨upd y i r.1, hupdP y i r.1 hy r.2⟩ =
        φ ⟨y, hy⟩ - φi i ⟨rowProj i y, (hmemP y).mp hy i⟩ + φi i r := by
      intro y hy i r
      rw [hφ_sum ⟨upd y i r.1, _⟩, hφ_sum ⟨y, hy⟩]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hsame : ∑ k ∈ Finset.univ.erase i, φi k ⟨rowProj k (upd y i r.1), (hmemP _).mp (hupdP y i r.1 hy r.2) k⟩ =
          ∑ k ∈ Finset.univ.erase i, φi k ⟨rowProj k y, (hmemP y).mp hy k⟩ := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k ≠ i := (Finset.mem_erase.mp hk).1
        congr 1; apply Subtype.ext; ext j; simp [rowProj, upd, hne]
      have hki : (⟨rowProj i (upd y i r.1), (hmemP _).mp (hupdP y i r.1 hy r.2) i⟩ : R i) = r := by
        apply Subtype.ext; ext j; simp [rowProj, upd]
      rw [hsame, hki]; ring
    let ra : R a := ⟨rowProj a x, hx a⟩
    let rb : R b' := ⟨rowProj b' x, hx b'⟩
    let c0 : ℂ := φ ⟨x, hxP⟩
    -- Key step 1: for ANY va ∈ R a with φi a va = 1, perm(upd (upd x a va) b' ub) = 0
    have hkill : ∀ va : R a, φi a va = 1 →
        MvPolynomial.eval (upd (upd x a va.1) b' ub.1) (PEqualNP.Gct.permPoly ℂ 4) = 0 := by
      intro va hva
      have hw_zero : ∀ t : ℂ,
          MvPolynomial.eval (upd (upd x a (ra.1 + t • va.1)) b' (rb.1 - (c0 + t) • ub.1)) (PEqualNP.Gct.permPoly ℂ 4) = 0 := by
        intro t
        let ra_t : R a := ra + t • va
        let rb_t : R b' := rb - (c0 + t) • ub
        have hy1P : upd x a ra_t.1 ∈ P := hupdP x a ra_t.1 hxP ra_t.2
        have hy2P : upd (upd x a ra_t.1) b' rb_t.1 ∈ P := hupdP _ b' rb_t.1 hy1P rb_t.2
        have hφ1 : φ ⟨upd x a ra_t.1, hy1P⟩ = c0 + t := by
          rw [hφ_upd x hxP a ra_t]
          have : φi a ra_t = φi a ra + t * φi a va := by simp [ra_t, map_add, map_smul, smul_eq_mul]
          rw [this, hva]; dsimp only [c0, ra]; ring
        have hφ2 : φ ⟨upd (upd x a ra_t.1) b' rb_t.1, hy2P⟩ = 0 := by
          rw [hφ_upd (upd x a ra_t.1) hy1P b' rb_t, hφ1]
          have hrb_eq : (⟨rowProj b' (upd x a ra_t.1), (hmemP _).mp hy1P b'⟩ : R b') = rb := by
            apply Subtype.ext; ext j; simp [rowProj, upd, hba, rb]
          have hφrb : φi b' rb_t = φi b' rb - (c0 + t) * φi b' ub := by
            simp [rb_t, map_sub, map_smul, smul_eq_mul]
          rw [hrb_eq, hφrb, hub]; ring
        have hwW : upd (upd x a ra_t.1) b' rb_t.1 ∈ W := (hker ⟨_, hy2P⟩).mp hφ2
        exact hW0 _ hwW
      have hexp : ∀ t : ℂ,
          MvPolynomial.eval (upd (upd x a (ra.1 + t • va.1)) b' (rb.1 - (c0 + t) • ub.1)) (PEqualNP.Gct.permPoly ℂ 4) =
          (MvPolynomial.eval (upd (upd x a ra.1) b' rb.1) (PEqualNP.Gct.permPoly ℂ 4) -
            c0 * MvPolynomial.eval (upd (upd x a ra.1) b' ub.1) (PEqualNP.Gct.permPoly ℂ 4)) +
          t * (MvPolynomial.eval (upd (upd x a va.1) b' rb.1) (PEqualNP.Gct.permPoly ℂ 4) -
            MvPolynomial.eval (upd (upd x a ra.1) b' ub.1) (PEqualNP.Gct.permPoly ℂ 4) -
            c0 * MvPolynomial.eval (upd (upd x a va.1) b' ub.1) (PEqualNP.Gct.permPoly ℂ 4)) -
          t * t * MvPolynomial.eval (upd (upd x a va.1) b' ub.1) (PEqualNP.Gct.permPoly ℂ 4) := by
        intro t
        rw [perm_upd_sub, perm_upd_smul]
        rw [upd_comm _ hab, perm_upd_add, perm_upd_smul]
        rw [upd_comm x hab, perm_upd_add, perm_upd_smul]
        rw [upd_comm x hba, upd_comm x hba, upd_comm x hba, upd_comm x hba]
        ring
      have h0 := hw_zero 0; rw [hexp 0] at h0
      have h1 := hw_zero 1; rw [hexp 1] at h1
      have hm1 := hw_zero (-1); rw [hexp (-1)] at hm1
      have h2 : (-2 : ℂ) * MvPolynomial.eval (upd (upd x a va.1) b' ub.1) (PEqualNP.Gct.permPoly ℂ 4) = 0 := by
        linear_combination h1 + hm1 - 2 * h0
      rcases mul_eq_zero.mp h2 with hneg | hres
      · norm_num at hneg
      · exact hres
    -- Step 2: perm(upd x b' ub) = 0
    have hkill_ra : MvPolynomial.eval (upd x b' ub.1) (PEqualNP.Gct.permPoly ℂ 4) = 0 := by
      have h1 := hkill ua hua
      let va2 : R a := ua + (ra - (φi a ra) • ua)
      have hva2 : φi a va2 = 1 := by
        simp [va2, map_add, map_sub, map_smul, smul_eq_mul, hua]
      have h2 := hkill va2 hva2
      have hsplit_ra : ra.1 = (φi a ra) • ua.1 + (va2.1 - ua.1) := by
        ext j; simp [va2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      have hreq : upd x b' ub.1 = upd (upd x a ra.1) b' ub.1 := by
        rw [show upd x a ra.1 = x from upd_self x a]
      rw [hreq, hsplit_ra, upd_comm x hab, perm_upd_add, perm_upd_smul, perm_upd_sub]
      rw [upd_comm x hba, upd_comm x hba, h1, h2]; ring
    -- Step 3: evaluate w(0) directly!
    let rb0 : R b' := rb - c0 • ub
    have hy0P : upd x b' rb0.1 ∈ P := hupdP x b' rb0.1 hxP rb0.2
    have hφ0 : φ ⟨upd x b' rb0.1, hy0P⟩ = 0 := by
      rw [hφ_upd x hxP b' rb0]
      have : φi b' rb0 = φi b' rb - c0 * φi b' ub := by simp [rb0, map_sub, map_smul, smul_eq_mul]
      rw [this, hub]; dsimp only [c0, rb]; ring
    have h0 : MvPolynomial.eval (upd x b' rb0.1) (PEqualNP.Gct.permPoly ℂ 4) = 0 := hW0 _ ((hker ⟨_, hy0P⟩).mp hφ0)
    have hrb0_val : rb0.1 = rb.1 - c0 • ub.1 := rfl
    rw [hrb0_val, perm_upd_sub, perm_upd_smul, show upd x b' rb.1 = x from upd_self x b', hkill_ra] at h0
    simpa using h0

end PEqualNP.Outside.L_gct_115_aux

theorem PEqualNP.Outside.L_gct_115 : ∀ W : Submodule ℂ (Fin 4 × Fin 4 → ℂ), (∀ w ∈ W, MvPolynomial.eval w (PEqualNP.Gct.permPoly ℂ 4) = 0) → (∑ i : Fin 4, Module.finrank ℂ (W.map (LinearMap.funLeft ℂ ℂ (fun j : Fin 4 => (i, j))))) ≤ Module.finrank ℂ W + 1 → ∀ x : Fin 4 × Fin 4 → ℂ, (∀ i : Fin 4, (fun j : Fin 4 => x (i, j)) ∈ W.map (LinearMap.funLeft ℂ ℂ (fun j : Fin 4 => (i, j)))) → MvPolynomial.eval x (PEqualNP.Gct.permPoly ℂ 4) = 0 :=
  PEqualNP.Outside.L_gct_115_aux.main_proof
