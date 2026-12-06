import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25520

theorem two_ne : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide

theorem two_add : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide

theorem cnt (D R : ℕ) (h : R ≤ D) : ((Finset.Icc 1 D).filter (fun t => t ≤ R)).card = R := by
  have e : (Finset.Icc 1 D).filter (fun t => t ≤ R) = Finset.Icc 1 R := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [e]
  simp

theorem rank_facts (d : ℕ) (A1 : Set ((Fin d → ZMod 2) × ZMod 2)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Prod.fst '' A1)) ≤
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) A1) ∧
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) A1) ≤
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Prod.fst '' A1)) + 1 ∧
      (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) A1) =
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Prod.fst '' A1)) + 1 ↔
        ((0 : Fin d → ZMod 2), (1 : ZMod 2)) ∈ Submodule.span (ZMod 2) A1) := by
  have hrange : LinearMap.range ((LinearMap.fst (ZMod 2) (Fin d → ZMod 2) (ZMod 2)).domRestrict
      (Submodule.span (ZMod 2) A1)) = Submodule.span (ZMod 2) (Prod.fst '' A1) := by
    rw [LinearMap.range_domRestrict, Submodule.map_span]
    rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((LinearMap.fst (ZMod 2) (Fin d → ZMod 2) (ZMod 2)).domRestrict (Submodule.span (ZMod 2) A1))
  rw [hrange] at hrn
  have hk1 : ∀ w : Submodule.span (ZMod 2) A1,
      w ∈ LinearMap.ker ((LinearMap.fst (ZMod 2) (Fin d → ZMod 2) (ZMod 2)).domRestrict
        (Submodule.span (ZMod 2) A1)) → (w : (Fin d → ZMod 2) × ZMod 2).1 = 0 := by
    intro w hw
    exact LinearMap.mem_ker.1 hw
  have hinj : Function.Injective
      (((LinearMap.snd (ZMod 2) (Fin d → ZMod 2) (ZMod 2)).comp
        (Submodule.span (ZMod 2) A1).subtype).comp
        (LinearMap.ker ((LinearMap.fst (ZMod 2) (Fin d → ZMod 2) (ZMod 2)).domRestrict
          (Submodule.span (ZMod 2) A1))).subtype) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 := hk1 w.1 w.2
    have h2 : ((w.1 : Submodule.span (ZMod 2) A1) : (Fin d → ZMod 2) × ZMod 2).2 = 0 := hw
    exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
  have hker := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at hker
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro h
    have hne : LinearMap.ker ((LinearMap.fst (ZMod 2) (Fin d → ZMod 2) (ZMod 2)).domRestrict
        (Submodule.span (ZMod 2) A1)) ≠ ⊥ := by
      intro hbot
      have h0 := Submodule.finrank_eq_zero.2 hbot
      omega
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have h1 := hk1 w hw
    have h2 : (w : (Fin d → ZMod 2) × ZMod 2).2 ≠ 0 := by
      intro h2
      exact hw0 (Subtype.ext (Prod.ext h1 h2))
    have e : (w : (Fin d → ZMod 2) × ZMod 2) = ((0 : Fin d → ZMod 2), (1 : ZMod 2)) :=
      Prod.ext h1 (two_ne _ h2)
    rw [← e]
    exact w.2
  · intro h
    have hne : LinearMap.ker ((LinearMap.fst (ZMod 2) (Fin d → ZMod 2) (ZMod 2)).domRestrict
        (Submodule.span (ZMod 2) A1)) ≠ ⊥ := by
      intro hbot
      have hmem : (⟨((0 : Fin d → ZMod 2), (1 : ZMod 2)), h⟩ : Submodule.span (ZMod 2) A1) ∈
          LinearMap.ker ((LinearMap.fst (ZMod 2) (Fin d → ZMod 2) (ZMod 2)).domRestrict
            (Submodule.span (ZMod 2) A1)) := LinearMap.mem_ker.2 rfl
      rw [hbot, Submodule.mem_bot] at hmem
      have h3 := congrArg (fun w : Submodule.span (ZMod 2) A1 =>
        (w : (Fin d → ZMod 2) × ZMod 2).2) hmem
      exact one_ne_zero h3
    have h0 : Module.finrank (ZMod 2) (LinearMap.ker
        ((LinearMap.fst (ZMod 2) (Fin d → ZMod 2) (ZMod 2)).domRestrict
          (Submodule.span (ZMod 2) A1))) ≠ 0 := fun h0 => hne (Submodule.finrank_eq_zero.1 h0)
    omega

theorem solv (r d : ℕ) (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2) (x : Fin r → Bool) :
    (∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j) ↔
      ((0 : Fin d → ZMod 2), (1 : ZMod 2)) ∉
        Submodule.span (ZMod 2) (Set.image (fun j => (a j, b j)) {j | x j = true}) := by
  constructor
  · rintro ⟨y, hy⟩ hmem
    let φ : ((Fin d → ZMod 2) × ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun p => ∑ i : Fin d, p.1 i * y i - p.2
        map_add' := by
          intro p q
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          ring
        map_smul' := by
          intro c p
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            mul_sub, Finset.mul_sum, mul_assoc] }
    have hle : Submodule.span (ZMod 2) (Set.image (fun j => (a j, b j)) {j | x j = true}) ≤
        LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro p ⟨j, hj, rfl⟩
      show ∑ i : Fin d, a j i * y i - b j = 0
      rw [hy j hj, sub_self]
    have h0 : φ ((0 : Fin d → ZMod 2), (1 : ZMod 2)) = 0 := LinearMap.mem_ker.1 (hle hmem)
    have h1 : ∑ i : Fin d, (0 : Fin d → ZMod 2) i * y i - (1 : ZMod 2) = 0 := h0
    simp at h1
  · intro hnot
    obtain ⟨ψ, hψ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hs1 : ψ ((0 : Fin d → ZMod 2), (1 : ZMod 2)) = 1 := two_ne _ hψ
    have hzero : ∀ p ∈ Submodule.span (ZMod 2) (Set.image (fun j => (a j, b j)) {j | x j = true}),
        ψ p = 0 := by
      intro p hp
      have h := Submodule.mem_map_of_mem (f := ψ) hp
      rw [hmap] at h
      exact (Submodule.mem_bot (ZMod 2)).1 h
    refine ⟨fun i => ψ ((fun k => if i = k then 1 else 0), 0), ?_⟩
    intro j hj
    have h0 := hzero (a j, b j) (Submodule.subset_span ⟨j, hj, rfl⟩)
    have e : ((a j, b j) : (Fin d → ZMod 2) × ZMod 2) =
        (a j, 0) + b j • ((0 : Fin d → ZMod 2), (1 : ZMod 2)) := by
      ext <;> simp
    have hpi := LinearMap.pi_apply_eq_sum_univ
      (ψ.comp (LinearMap.inl (ZMod 2) (Fin d → ZMod 2) (ZMod 2))) (a j)
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, smul_eq_mul] at hpi
    rw [e, map_add, map_smul, hs1, hpi, smul_eq_mul, mul_one] at h0
    exact two_add _ _ h0

theorem mono (r d : ℕ) (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2) (x z : Fin r → Bool)
    (h : ∀ j, x j = true → z j = true) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image a {j | x j = true})) ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image a {j | z j = true})) ∧ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image (fun j => (a j, b j)) {j | x j = true})) ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image (fun j => (a j, b j)) {j | z j = true})) :=
  ⟨Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (fun j hj => h j hj))),
    Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (fun j hj => h j hj)))⟩

theorem point (r d : ℕ) (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2) (x : Fin r → Bool) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image a {j | x j = true})) ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image (fun j => (a j, b j)) {j | x j = true})) ∧ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image (fun j => (a j, b j)) {j | x j = true})) ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image a {j | x j = true})) + 1 ∧
    ((¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j) ↔ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image (fun j => (a j, b j)) {j | x j = true})) = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image a {j | x j = true})) + 1) ∧
    ((¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j) ↔
      Odd (((Finset.Icc 1 (d + 1)).filter (fun t => t ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image (fun j => (a j, b j)) {j | x j = true})))).card +
        ((Finset.Icc 1 d).filter (fun t => t ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image a {j | x j = true})))).card)) := by
  have himg : Prod.fst '' (Set.image (fun j => (a j, b j)) {j | x j = true}) =
      Set.image a {j | x j = true} := by
    rw [Set.image_image]
  obtain ⟨f1, f2, f3⟩ := rank_facts d (Set.image (fun j => (a j, b j)) {j | x j = true})
  rw [himg] at f1 f2 f3
  have hs := solv r d a b x
  have hno : (¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j) ↔ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image (fun j => (a j, b j)) {j | x j = true})) = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image a {j | x j = true})) + 1 := by
    rw [f3, hs, not_not]
  have b1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image (fun j => (a j, b j)) {j | x j = true})) ≤ d + 1 := by
    have h := Submodule.finrank_le
      (Submodule.span (ZMod 2) (Set.image (fun j => (a j, b j)) {j | x j = true}))
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at h
    exact h
  have b0 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image a {j | x j = true})) ≤ d := by
    have h := Submodule.finrank_le (Submodule.span (ZMod 2) (Set.image a {j | x j = true}))
    rw [Module.finrank_fin_fun] at h
    exact h
  refine ⟨f1, f2, hno, ?_⟩
  rw [cnt (d + 1) _ b1, cnt d _ b0, hno, Nat.odd_iff]
  omega

end PEqualNP.Outside.L_lib_25520

open PEqualNP.Outside.L_lib_25520 in
theorem PEqualNP.Outside.L_lib_25520 : ∀ (r d : ℕ) (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2),
  let R0 : (Fin r → Bool) → ℕ := fun x =>
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image a {j | x j = true}))
  let R1 : (Fin r → Bool) → ℕ := fun x =>
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.image (fun j => (a j, b j)) {j | x j = true}))
  (∀ x z : Fin r → Bool, (∀ j, x j = true → z j = true) → R0 x ≤ R0 z ∧ R1 x ≤ R1 z) ∧
  ∀ x : Fin r → Bool,
    R0 x ≤ R1 x ∧ R1 x ≤ R0 x + 1 ∧
    ((¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j) ↔
      R1 x = R0 x + 1) ∧
    ((¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j) ↔
      Odd (((Finset.Icc 1 (d + 1)).filter (fun t => t ≤ R1 x)).card +
        ((Finset.Icc 1 d).filter (fun t => t ≤ R0 x)).card)) := by
  intro r d a b
  exact ⟨fun x z h => mono r d a b x z h, fun x => point r d a b x⟩
