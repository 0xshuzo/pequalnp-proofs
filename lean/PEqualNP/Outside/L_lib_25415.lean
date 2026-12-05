import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.QuotientGroup.Finite

open scoped BigOperators

namespace PEqualNP.Outside.L_lib_25415_aux

variable {k : ℕ} [NeZero k]

noncomputable def e (y : ZMod k) : ℂ := ((AddChar.zmod k y (1 : ZMod k) : Circle) : ℂ)

lemma e_add (y z : ZMod k) : e (y + z) = e y * e z := by
  simp [e, AddChar.zmod_add]

lemma e_zero : e (0 : ZMod k) = 1 := by simp [e]

lemma e_eq_one {y : ZMod k} (h : e y = 1) : y = 0 := by
  set ψ := AddChar.zmod k y
  have h1 : ψ 1 = 1 := by ext1; simpa [e] using h
  have hall : ∀ z : ZMod k, ψ z = 1 := by
    intro z
    have hz : z = (z.val : ℕ) • (1 : ZMod k) := by simp
    rw [hz, AddChar.map_nsmul_eq_pow, h1, one_pow]
  have h2 : ψ = AddChar.zmod k 0 := by
    ext1 z; rw [hall z, AddChar.zmod_zero]; rfl
  exact AddChar.zmod_injective h2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def charOf (a : ι → ZMod k) : AddChar (ι → ZMod k) ℂ where
  toFun v := e (∑ o, a o * v o)
  map_zero_eq_one' := by simp [e_zero]
  map_add_eq_mul' v w := by simp [mul_add, Finset.sum_add_distrib, e_add]

lemma charOf_injective : Function.Injective (charOf (k := k) (ι := ι)) := by
  intro a b hab
  funext o
  have h := DFunLike.congr_fun hab (Pi.single o 1)
  simp only [charOf, AddChar.coe_mk, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  have : e (a o - b o) = 1 := by
    have h2 : e (a o - b o) * e (b o) = e (b o) := by rw [← e_add, sub_add_cancel, h]
    have hb : e (b o) ≠ 0 := by
      intro h0; have := e_add (b o) (-(b o)); rw [add_neg_cancel, e_zero, h0, zero_mul] at this
      exact one_ne_zero this
    exact (mul_eq_right₀ hb).mp h2
  exact sub_eq_zero.mp (e_eq_one this)

lemma charOf_surjective : Function.Surjective (charOf (k := k) (ι := ι)) := by
  have hc : Fintype.card (ι → ZMod k) = Fintype.card (AddChar (ι → ZMod k) ℂ) := by
    rw [AddChar.card_eq]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨charOf_injective, hc⟩).2

lemma separate (M : AddSubgroup (ι → ZMod k)) (t : ι → ZMod k) (ht : t ∉ M) :
    ∃ a : ι → ZMod k, (∀ v ∈ M, ∑ o, a o * v o = 0) ∧ ∑ o, a o * t o ≠ 0 := by
  have hq : (QuotientAddGroup.mk' M t) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (α := (ι → ZMod k) ⧸ M)).mpr hq
  obtain ⟨a, ha⟩ := charOf_surjective (ψ.compAddMonoidHom (QuotientAddGroup.mk' M))
  refine ⟨a, fun v hv => e_eq_one ?_, fun h0 => hψ ?_⟩
  · have := DFunLike.congr_fun ha v
    simp only [charOf, AddChar.coe_mk, AddChar.compAddMonoidHom_apply] at this
    rw [this, QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff v).mpr hv, AddChar.map_zero_eq_one]
  · have := DFunLike.congr_fun ha t
    simp only [charOf, AddChar.coe_mk, AddChar.compAddMonoidHom_apply] at this
    rw [← this, h0, e_zero]

def bit (k : ℕ) (v : Bool) : ZMod k := if v then 1 else 0

theorem inHull_iff (n : ℕ) (R : Finset (Fin n → Bool)) (x : Fin n → Bool) :
    (∃ c : (Fin n → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)) ↔
    ∀ (l : Fin n → ZMod k) (m : ZMod k),
      (∀ p ∈ R, (∑ i, l i * bit k (p i)) = m) → (∑ i, l i * bit k (x i)) = m := by
  classical
  constructor
  · rintro ⟨c, h1, h2⟩ l m hR
    calc (∑ i, l i * bit k (x i)) = ∑ i, l i * ∑ p ∈ R, c p * bit k (p i) := by simp only [h2]
      _ = ∑ p ∈ R, c p * ∑ i, l i * bit k (p i) := by
          simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun i _ => by ring))
      _ = ∑ p ∈ R, c p * m := Finset.sum_congr rfl (fun p hp => by rw [hR p hp])
      _ = m := by rw [← Finset.sum_mul, h1, one_mul]
  · intro H
    by_contra hno
    let vec : (Fin n → Bool) → Option (Fin n) → ZMod k := fun p o => o.elim 1 (fun i => bit k (p i))
    let L : ((Fin n → Bool) → ZMod k) →+ (Option (Fin n) → ZMod k) :=
      { toFun := fun c => ∑ p ∈ R, c p • vec p
        map_zero' := by simp
        map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib] }
    have ht : vec x ∉ L.range := by
      rintro ⟨c, hc⟩
      apply hno
      refine ⟨c, ?_, fun i => ?_⟩
      · have := congr_fun hc none
        simpa [L, vec, Finset.sum_apply] using this
      · have := congr_fun hc (some i)
        simpa [L, vec, Finset.sum_apply] using this
    obtain ⟨a, haM, hat⟩ := separate L.range (vec x) ht
    have hdot : ∀ p, (∑ o, a o * vec p o) = a none + ∑ i, a (some i) * bit k (p i) := by
      intro p; rw [Fintype.sum_option]; simp [vec]
    apply hat
    have hR : ∀ p ∈ R, (∑ i, a (some i) * bit k (p i)) = -a none := by
      intro p hp
      have hmem : vec p ∈ L.range := ⟨Pi.single p 1, by
        simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Finset.sum_eq_single p (fun q _ hq => by simp [Pi.single_apply, hq]) (fun h => absurd hp h)]
        simp⟩
      have := haM _ hmem
      rw [hdot p] at this
      exact eq_neg_of_add_eq_zero_right this
    have := H (fun i => a (some i)) (-a none) hR
    rw [hdot x, this, add_neg_cancel]

end PEqualNP.Outside.L_lib_25415_aux

theorem PEqualNP.Outside.L_lib_25415 :
    ∀ (n k : ℕ), k ≠ 0 → ∀ R : Finset (Fin n → Bool),
  let b : Bool → ZMod k := fun v => if v then 1 else 0
  let inAff : (Fin n → Bool) → Prop := fun x =>
    ∃ w : (Fin n → Bool) → ZMod k,
      (∑ p ∈ R, w p) = 1 ∧ ∀ i : Fin n, (∑ p ∈ R, w p * b (p i)) = b (x i)
  ((∀ x : Fin n → Bool, inAff x → x ∈ R) ↔
    ∀ x : Fin n → Bool, x ∉ R →
      ∃ (a : Fin n → ZMod k) (t : ZMod k),
        (∀ p ∈ R, (∑ i : Fin n, a i * b (p i)) = t) ∧ (∑ i : Fin n, a i * b (x i)) ≠ t) := by
  intro n k hk R
  haveI : NeZero k := ⟨hk⟩
  classical
  intro b inAff
  have key : ∀ x, inAff x ↔ ∀ (l : Fin n → ZMod k) (m : ZMod k),
      (∀ p ∈ R, (∑ i, l i * b (p i)) = m) → (∑ i, l i * b (x i)) = m :=
    fun x => PEqualNP.Outside.L_lib_25415_aux.inHull_iff (k := k) n R x
  constructor
  · intro h x hx
    have hn : ¬ inAff x := fun hin => hx (h x hin)
    rw [key] at hn
    push_neg at hn
    exact hn
  · intro h x hin
    by_contra hx
    obtain ⟨a, t, hR, hne⟩ := h x hx
    exact hne ((key x).mp hin a t hR)
