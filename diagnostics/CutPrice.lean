import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_26063_aux

theorem xor_recover {a b c d : Bool} (h : xor a b = xor c d) :
    xor a c = xor b d := by cases a <;> cases b <;> cases c <;> cases d <;> simp_all [xor]

theorem binaryCost {V E : Type} [Fintype V] [Fintype E] (lo hi : E → V) (root : V)
    (rigid : ∀ A : V → Bool, (∀ e, A (lo e) = A (hi e)) → ∀ v, A v = A root) :
    Fintype.card V ≤ Fintype.card E + 1 := by
  classical
  let code (A : V → Bool) : (E → Bool) × Bool := (fun e => xor (A (lo e)) (A (hi e)), A root)
  have inj : Function.Injective code := by
    intro a b eq
    have h : ∀ e, xor (a (lo e)) (b (lo e)) = xor (a (hi e)) (b (hi e)) := fun e =>
      xor_recover (congrArg (fun z : (E → Bool) × Bool => z.1 e) eq)
    have z : a root=b root := congrArg Prod.snd eq
    funext v
    have hv := rigid (fun x => xor (a x) (b x)) h v
    rw [z] at hv
    cases h1 : a v <;> cases h2 : b v <;> cases h3 : b root <;> simp_all [xor]
  have h := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_prod] at h
  by_contra! gt
  have bad : (2:Nat)^(Fintype.card E+1) < 2^Fintype.card V :=
    Nat.pow_lt_pow_right (by decide) gt
  rw [pow_succ] at bad
  omega

theorem privatePrice {m : ℕ} (R P : Finset ℕ) (hr : R ⊆ Finset.range m)
    (hp : P ⊆ Finset.range m)
    (strict : (Finset.range m \ R).card + m < (Finset.range m \ P).card + m) :
    P.card + 1 ≤ R.card := by
  have a := Finset.card_sdiff_add_card_eq_card hr
  have b := Finset.card_sdiff_add_card_eq_card hp
  rw [Finset.card_range] at a b
  omega

theorem priceSum {I J : Type} [Fintype I] [Fintype J]
    (mc ec : I → ℕ) (mv ev deg : J → ℕ) (m n : ℕ)
    (hc : ∀ i, ec i + 1 ≤ mc i) (hv : ∀ j, ev j + deg j ≤ mv j + 1)
    (rows : m = (∑ i, mc i) + ∑ j, mv j)
    (cols : n = (∑ i, ec i) + (∑ j, ev j) + ∑ j, deg j)
    (gap : Fintype.card J < Fintype.card I) : n < m := by
  classical
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hc i)
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hv j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at a b
  omega

end PEqualNP.Outside.L_lib_26063_aux
