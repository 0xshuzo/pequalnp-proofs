import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768
namespace Probe60323.Fiber
theorem uniform_count {E D : Type} [AddCommGroup E] [AddCommGroup D]
    [Module (ZMod 2) E] [Module (ZMod 2) D] [Fintype E] [Fintype D] [DecidableEq D]
    (q : E →ₗ[ZMod 2] D) (hq : Function.Surjective q) (S : Finset D) :
    (Finset.univ.filter (fun x => q x ∈ S)).card * Fintype.card D = Fintype.card E * S.card := by
  classical
  let c := (Finset.univ.filter (fun x => q x = 0)).card
  have he (y : D) : (Finset.univ.filter (fun x => q x = y)).card = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range q (hq y) (hq 0)
  have hc (T : Finset D) : (Finset.univ.filter (fun x => q x ∈ T)).card = T.card * c := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    simp [he]
  have ht := hc Finset.univ
  simp at ht
  rw [hc, ht]
  ring


abbrev F := ZMod 2
abbrev V (d : Nat) := Fin d → F

theorem multiple {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K] [Fintype K]
    (k d : Nat) (dim : Module.finrank F K = k) (p : K →ₗ[F] V d)
    (value : V d → Bool) : 2^(k-d) ∣ (Finset.univ.filter (fun x => value (p x) = true)).card := by
  classical
  let W := LinearMap.range p
  letI : Fintype W := Fintype.ofFinite W
  let r := Module.finrank F W
  let T := Finset.univ.filter (fun y : W => value y.val=true)
  have hr : r ≤ d := by simpa [r,W,V] using (LinearMap.range p).finrank_le
  have rk : r ≤ k := by simpa [r,W,dim] using p.finrank_range_le
  have powR : Fintype.card W = 2^r := by rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]
  have powK : Fintype.card K = 2^k := by rw [Module.card_eq_pow_finrank (K:=F),ZMod.card,dim]
  let p' : K →ₗ[F] W := p.codRestrict W (fun x => ⟨x,rfl⟩)
  have onto : Function.Surjective p' := by
    rintro ⟨y, x, h⟩
    exact ⟨x,Subtype.ext h⟩
  have q := uniform_count p' onto T
  rw [powR,powK] at q
  simp only [T,Finset.mem_filter,Finset.mem_univ,true_and] at q
  change (Finset.univ.filter (fun x => value (p x)=true)).card * 2^r = 2^k * T.card at q
  have pow : 2^k = 2^(k-r)*2^r := by rw [←pow_add]; congr 1; omega
  rw [pow] at q
  let a := (Finset.univ.filter (fun x => value (p x)=true)).card
  have eq : a = 2^(k-r)*T.card := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos r)
    simpa [a,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using q
  have any : 2^(k-r) ∣ a := ⟨_, eq⟩
  exact (pow_dvd_pow 2 (show k-d ≤ k-r by omega)).trans any

theorem gap (k t w : Nat) (hk : 2*t+5 ≤ k) (bound : 2^(k-4) ≤ w) (mult : 2^(k-8) ∣ w) :
    w = 2^(k-4) ∨ 2^(k-4)+t ≤ w := by
  have step : t ≤ 2^(k-8) := by
    by_cases big : 11 ≤ k
    · have hh := Nat.lt_two_pow_self (n:=k-8)
      omega
    · interval_cases k <;> norm_num at * <;> omega
  have dv : 2^(k-8) ∣ 2^(k-4) := pow_dvd_pow 2 (by omega)
  by_cases eq : w = 2^(k-4)
  · exact Or.inl eq
  · apply Or.inr
    obtain ⟨a,ha⟩ := mult
    obtain ⟨b,hb⟩ := dv
    have pos := Nat.two_pow_pos (k-8)
    have lt : b<a := by
      by_contra! h
      have hh := Nat.mul_le_mul_left (2^(k-8)) h
      omega
    have a1 := Nat.mul_le_mul_left (2^(k-8)) (show b+1 ≤ a by omega)
    rw [Nat.mul_add,Nat.mul_one] at a1
    omega
end Probe60323.Fiber
