import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768
namespace Probe60323.Inter
open Module
abbrev F := ZMod 2
theorem paired {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    {N : Type} [AddCommGroup N] [Module F N] [Module.Finite F N]
    (ι : N →ₗ[F] K) (hι : Function.Injective ι)
    (xne : ∃ x : N, x≠0) (hdim : 2 * finrank F N < finrank F K) :
    ∃ (t : K) (g : K →ₗ[F] N × N), t ≠ 0 ∧ t ≠ 1 ∧
      ∀ x y, g (ι x + ι y*t)=(x,y) := by
  have : Finite K := Module.finite_of_finite F
  have : Finite N := Module.finite_of_finite F
  have hcard : Nat.card (N × N) < Nat.card K := by
    rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := F) (V := N),
      Module.natCard_eq_pow_finrank (K := F) (V := K), ← pow_add, Nat.card_zmod]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t : K, ∀ x y : N, ι x * (ι y)⁻¹ ≠ t := by
    by_contra hcon
    push_neg at hcon
    have hsurj : Function.Surjective (fun p : N × N => ι p.1 * (ι p.2)⁻¹) := fun t => by
      obtain ⟨x, y, h⟩ := hcon t
      exact ⟨(x, y), h⟩
    exact absurd (Nat.card_le_card_of_surjective _ hsurj) (not_le.mpr hcard)
  let T : N × N →ₗ[F] K := ι.coprod ((LinearMap.mulRight F t) ∘ₗ ι)
  have hT : ∀ x y, T (x, y) = ι x + ι y * t := fun x y => by
    simp [T, LinearMap.coprod_apply]
  have hTker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ h
    rw [hT] at h
    by_cases hy : ι y = 0
    · rw [hy, zero_mul, add_zero] at h
      rw [hι (h.trans (map_zero ι).symm), hι (hy.trans (map_zero ι).symm)]
      rfl
    · exfalso
      apply ht (-x) y
      rw [map_neg, eq_comm]
      field_simp
      linear_combination h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective T hTker
  have hg' : ∀ p, g (T p) = p := fun p => LinearMap.congr_fun hg p

  have tz : t≠0 := by
    intro eq
    exact ht 0 0 (by simp [eq])
  have to : t≠1 := by
    obtain ⟨x,hx⟩ := xne
    have nz : ι x ≠ 0 := fun h => hx (hι (h.trans ι.map_zero.symm))
    intro eq
    exact ht x x (by simp [eq,nz])
  exact ⟨t,g,tz,to,fun x y => by rw [←hT]; exact hg' _⟩

def rot {K : Type} [Field K] [Algebra F K] (f : K →ₗ[F] F) (a : K) : K →ₗ[F] F :=
  f.comp (LinearMap.mulRight F a)

theorem radd {K : Type} [Field K] [Algebra F K] (f : K →ₗ[F] F) (a b : K) :
    rot f (a+b) = rot f a + rot f b := by ext x; simp [rot,mul_add]

theorem rmul {K : Type} [Field K] [Algebra F K] (f : K →ₗ[F] F) (a b : K) :
    rot (rot f a) b = rot f (a*b) := by ext x; simp [rot,mul_assoc,mul_comm a b]

theorem rone {K : Type} [Field K] [Algebra F K] (f : K →ₗ[F] F) : rot f 1=f := by ext x; simp [rot]

theorem rot_inj {K : Type} [Field K] [Algebra F K] (f : K →ₗ[F] F) (nf : f≠0) :
    Function.Injective (rot f) := by
  intro a b h
  by_contra ne
  have z : ∀ x : K, f (x*(a-b))=0 := by
    intro x
    simpa [mul_sub,map_sub,sub_eq_zero,rot] using DFunLike.congr_fun h x
  apply nf
  ext y
  simpa [ne,sub_ne_zero.mpr ne] using z (y/(a-b))

theorem pick_forms {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    (V : Submodule F K) (φ : V →ₗ[F] F) (w : V) (hw : φ w=1)
    (room : 2*finrank F V+3 ≤ finrank F K) :
    ∃ (a : K) (f g : K →ₗ[F] F), a≠0 ∧ a≠1 ∧
      (∀ x : V, f x=φ x ∧ rot f a x=0 ∧ g x=0 ∧ rot g a x=0) ∧
      g≠0 ∧ rot f a≠g ∧ rot f a≠rot g a ∧ rot f a≠g+rot g a := by
  classical
  haveI : Finite K := Module.finite_of_finite F
  haveI := Fintype.ofFinite K
  have wn : w ≠ 0 := by rintro rfl; simpa using hw
  obtain ⟨a,proj,an,ao,h⟩ := paired V.subtype Subtype.val_injective ⟨w,wn⟩ (by omega)
  let T := V.subtype.coprod ((LinearMap.mulRight F a).comp V.subtype)
  let W := LinearMap.range T
  let f := (φ.comp (LinearMap.fst F V V)).comp proj
  have fst₀ (x : V) : f x = φ x := by
    have eq := h x 0
    simp at eq
    change φ (proj (x:K)).1=φ x
    rw [eq]
  have fst₁ (x : V) : rot f a x=0 := by
    have eq := h 0 x
    simp at eq
    change φ (proj ((x:K)*a)).1=0
    simp [eq]
  have dw := T.finrank_range_le
  change finrank F W ≤ finrank F (V×V) at dw
  rw [Module.finrank_prod] at dw
  have dh := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  let D := W.dualAnnihilator
  have dim : 3 ≤ finrank F D := by dsimp [D]; omega
  letI : Fintype D := Fintype.ofFinite D
  have ct : 8 ≤ Fintype.card D := by
    rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]
    exact Nat.pow_le_pow_right (by decide) dim
  let B : Finset (K →ₗ[F] F) := {0,rot f a,f,rot f (a/(1+a))}
  have cb : B.card ≤ 4 := by
    dsimp [B]
    have h₁ := Finset.card_insert_le (0:K →ₗ[F] F) ({rot f a,f,rot f (a/(1+a))}:Finset _)
    have h₂ := Finset.card_insert_le (rot f a) ({f,rot f (a/(1+a))}:Finset _)
    have h₃ := Finset.card_insert_le f ({rot f (a/(1+a))}:Finset _)
    simp only [Finset.card_singleton] at h₃
    omega
  obtain ⟨g,ng⟩ : ∃ g : D, g.val ∉ B := by
    by_contra! all
    have sub : Finset.univ.image (fun g:D => g.val) ⊆ B := by
      intro x hx
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hx
      exact all g
    have c := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ] at c
    omega
  have van (x y : V) : g.val (T (x,y))=0 := g.property _ ⟨_,rfl⟩
  have non : (1+a : K) ≠ 0 := by
    haveI : CharP K 2 := (Algebra.charP_iff F K 2).mp inferInstance
    intro aa
    exact ao (by rw [add_comm] at aa; simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left aa)
  have clean : g.val≠0 ∧ g.val≠rot f a ∧ g.val≠f ∧ g.val≠rot f (a/(1+a)) := by
    simpa [B] using ng
  refine ⟨a,f,g.val,an,ao,fun x => ⟨fst₀ x,fst₁ x,?_,?_⟩,clean.1,Ne.symm clean.2.1,?_,?_⟩
  · simpa [T,LinearMap.coprod_apply] using van x 0
  · simpa [T,rot,LinearMap.coprod_apply] using van 0 x
  · intro hh
    have eq := congrArg (fun l => rot l a⁻¹) hh
    rw [rmul,rmul,mul_inv_cancel₀ an,rone,rone] at eq
    exact clean.2.2.1 eq.symm
  · intro hh
    have rep : g.val+rot g.val a=rot g.val (1+a) := by rw [radd,rone]
    rw [rep] at hh
    have eq := congrArg (fun l => rot l (1+a)⁻¹) hh
    rw [rmul,rmul,mul_inv_cancel₀ non,rone] at eq
    exact clean.2.2.2 (by simpa [div_eq_mul_inv] using eq.symm)
end Probe60323.Inter
