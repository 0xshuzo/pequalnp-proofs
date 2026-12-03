import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_32577.Ratios
theorem product_near_one (xs : List ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (small : 2*(xs.length:ℝ)*δ ≤ 1)
    (bound : ∀ x ∈ xs, 1-δ ≤ x ∧ x ≤ 1+δ) :
    1-(xs.length:ℝ)*δ ≤ xs.prod ∧ xs.prod ≤ 1 + 2*(xs.length:ℝ)*δ := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hs : 2*((xs.length:ℝ)+1)*δ ≤ 1 := by simpa using small
    have hs' : 2*(xs.length:ℝ)*δ ≤ 1 := by nlinarith
    have hb := bound x (by simp)
    have htail := ih hs' (fun y hy => bound y (by simp [hy]))
    have hlen : 0 ≤ (xs.length:ℝ)*δ := mul_nonneg (by positivity) hd
    have hδ : 0 ≤ 1-δ := by nlinarith
    have hprod : 0 ≤ xs.prod := by nlinarith [htail.1]
    have hlow := mul_le_mul hb.1 htail.1 (by nlinarith) (by linarith)
    have hhigh := mul_le_mul hb.2 htail.2 hprod (by linarith)
    have ht := mul_nonneg (by linarith : 0 ≤ 1-2*(xs.length:ℝ)*δ) hd
    have hz := mul_nonneg hlen hd
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.prod_cons]
    constructor <;> nlinarith

theorem scaled_enclosure (b Z : Nat) (hb : 2 ≤ b) (factors : List ℝ) (δ : ℝ)
    (hd : 0 ≤ δ) (totalError : 4*(b:ℝ)*(factors.length:ℝ)*δ ≤ 1)
    (localError : ∀ x ∈ factors, 1-δ ≤ x ∧ x ≤ 1+δ) :
    let q := (4*(b:ℝ)*(Z:ℝ))*factors.prod
    ((4*b-4)*Z : Nat) ≤ ⌊q⌋₊ ∧ ⌊q⌋₊ ≤ (4*b+4)*Z := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hlen : 0 ≤ (factors.length:ℝ)*δ := mul_nonneg (by positivity) hd
  have small : 2*(factors.length:ℝ)*δ ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 4*(b:ℝ)-2) hlen]
  have h := product_near_one factors δ hd small localError
  have hZ : 0 ≤ (Z:ℝ) := by positivity
  have hscale : 0 ≤ 4*(b:ℝ)*(Z:ℝ) := by positivity
  have lo := mul_le_mul_of_nonneg_left h.1 hscale
  have hi := mul_le_mul_of_nonneg_left h.2 hscale
  have budget := mul_le_mul_of_nonneg_right totalError hZ
  have hm : 4 ≤ 4*b := by omega
  dsimp only
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_sub hm,Nat.cast_mul]
    push_cast
    nlinarith
  · apply Nat.floor_le_of_le
    push_cast
    nlinarith

end PEqualNP.Outside.L_meta_32577.Ratios
namespace PEqualNP.Outside.L_meta_32577.Ratios
open scoped BigOperators

theorem clip (p mixed sample d : ℝ) (hp : 1/2≤p) (hd : 0≤d) (ht : d≤1/8)
    (hw : |mixed-p|≤d) (hs : |sample-mixed|≤d) :
    1-8*d ≤ p/(max (1/4) sample) ∧ p/(max (1/4) sample) ≤ 1+8*d := by
  rw [abs_le] at hw hs
  have bound : 1/4≤sample := by linarith
  rw [max_eq_right bound]
  have pos : 0<sample := by linarith
  have mul := mul_le_mul_of_nonneg_right bound hd
  constructor
  · apply (le_div_iff₀ pos).mpr
    nlinarith
  · apply (div_le_iff₀ pos).mpr
    nlinarith

theorem simultaneous {A : Type} [Fintype A] [DecidableEq A] (m : Nat) (B : Fin m → Finset A)
    (per : ∀ i, 8*m*(B i).card ≤ Fintype.card A) :
    8*(Finset.univ.biUnion B).card ≤ Fintype.card A := by
  classical
  by_cases hm : m=0
  · subst m
    simp
  have summ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per i)
  rw [← Finset.mul_sum] at summ
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at summ
  have cancel : 8*(∑ i, (B i).card) ≤ Fintype.card A := by
    have scaled : m*(8*(∑ i, (B i).card)) ≤ m*Fintype.card A := by
      calc m*(8*(∑ i, (B i).card)) = (8*m)*(∑ i, (B i).card) := by ring
           _ ≤ _ := summ
    exact Nat.le_of_mul_le_mul_left scaled (by omega)
  exact (Nat.mul_le_mul_left 8 Finset.card_biUnion_le).trans cancel

end PEqualNP.Outside.L_meta_32577.Ratios

namespace PEqualNP.Outside.L_meta_32577.Ratios

theorem deletion_round (b Z m : Nat) (hb : 2≤b) (d : ℝ)
    (p mixed sample : Fin m → ℝ) (hd : 0≤d) (ht : d≤1/8)
    (denom : 64*(b:ℝ)*((m:ℝ)+1)*d ≤ 1)
    (hdel : ∀ i, 1/2≤p i) (hwalk : ∀ i, |mixed i-p i|≤d)
    (hs : ∀ i, |sample i-mixed i|≤d) :
    let ratios := List.ofFn fun i => p i / max (1/4) (sample i)
    let report := ⌊(4*(b:ℝ)*(Z:ℝ))*ratios.prod⌋₊
    (4*b-4)*Z ≤ report ∧ report≤(4*b+4)*Z := by
  dsimp only
  apply scaled_enclosure b Z hb _ (8*d) (by positivity)
  · simp only [List.length_ofFn]
    have aux : 0≤(b:ℝ)*m*d := by positivity
    have aux' : 0≤(b:ℝ)*d := by positivity
    nlinarith
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact clip _ _ _ _ (hdel i) hd ht (hwalk i) (hs i)

end PEqualNP.Outside.L_meta_32577.Ratios


namespace PEqualNP.Outside.L_meta_32577.Ratios

theorem repetitions (B N r H m : ℝ) (hr : 0<r) (hh : 0<H) (hb : 0≤B)
    (budget : 2*m*H^2 ≤ r) (chebyshev : B*(4*(r/H)^2) ≤ r*N) :
    8*m*B ≤ N := by
  have sq : 0<H^2 := sq_pos_of_pos hh
  have raw : (B*(4*r^2))/H^2 ≤ r*N := by
    simpa only [div_pow,mul_div_assoc] using chebyshev
  have cleared := (div_le_iff₀ sq).mp raw
  have one : (B*(4*r))*r ≤ (N*H^2)*r := by nlinarith
  have smaller := le_of_mul_le_mul_right one hr
  have two := mul_le_mul_of_nonneg_right budget (show 0≤4*B by positivity)
  have last : (8*m*B)*H^2 ≤ N*H^2 := by nlinarith
  exact le_of_mul_le_mul_right last sq

end PEqualNP.Outside.L_meta_32577.Ratios
namespace PEqualNP.Outside.Mantissa32577
theorem rounded_factor (a c δ : ℝ) (hd : 0≤δ) (hc : 1-δ≤c) (hu : c≤1)
    (cp : 0≤c) (al : 1-8*δ ≤ a) (ah : a ≤ 1+8*δ) (ap : 0≤a) :
    1-9*δ≤a*c ∧ a*c≤1+9*δ := by
  constructor
  · have bound := mul_le_mul_of_nonneg_right al cp
    have refund := mul_le_mul_of_nonneg_left hu (show 0 ≤ 8*δ by positivity)
    nlinarith
  · have bound := mul_le_mul_of_nonneg_left hu ap
    linarith

end PEqualNP.Outside.Mantissa32577
namespace PEqualNP.Outside.BoundedCount32577
open PEqualNP.Outside.L_meta_32577.Ratios
open PEqualNP.Outside.Mantissa32577

theorem transition (N Nnext M Mnext denom empirical mixed p δ : ℝ)
    (n : 0<N) (m : 0<M) (x : 0<denom) (pos : 0≤Mnext)
    (hd : 0≤δ) (hs : δ≤1/8) (pmin : 1/2≤p)
    (mix : |mixed-p|≤δ) (sample : |empirical-mixed|≤δ)
    (prob : Nnext=N*p) (scale : denom=max (1/4) empirical)
    (rounded : 1-δ≤Mnext*denom/M ∧ Mnext*denom/M ≤ 1) :
    1-9*δ ≤ (Nnext*Mnext)/(N*M) ∧ (Nnext*Mnext)/(N*M) ≤ 1+9*δ := by
  have h := clip p mixed empirical δ pmin hd hs mix sample
  rw [←scale] at h
  have a : 0≤p/denom := div_nonneg (by linarith) x.le
  have c : 0≤Mnext*denom/M := by positivity
  have bound := rounded_factor _ _ _ hd rounded.1 rounded.2 c h.1 h.2 a
  have eq : (Nnext*Mnext)/(N*M)=(p/denom)*(Mnext*denom/M) := by
    rw [prob]; field_simp; ring
  simpa only [eq] using bound

theorem telescope (X : Nat → ℝ) (pos : ∀ i,0<X i) (m : Nat) :
    X 0*((List.range m).map (fun i => X (i+1)/X i)).prod=X m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,mul_one]
    rw [←mul_assoc,ih]
    field_simp [(pos m).ne']

theorem aggregate (m b Z : Nat) (X : Nat → ℝ) (δ : ℝ) (pos : ∀i,0<X i)
    (init : X 0=Z) (hb : 2≤b) (hd : 0≤δ)
    (budget : 36*(b:ℝ)*m*δ ≤ 1)
    (step : ∀i<m, 1-9*δ ≤ X (i+1)/X i ∧ X (i+1)/X i ≤ 1+9*δ) :
    (4*b-4)*Z ≤ ⌊4*(b:ℝ)*X m⌋₊ ∧ ⌊4*(b:ℝ)*X m⌋₊ ≤ (4*b+4)*Z := by
  let gains := (List.range m).map (fun i => X (i+1)/X i)
  have localBound : ∀z∈gains,1-9*δ≤z ∧ z≤1+9*δ := by
    rintro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact step i (List.mem_range.mp hi)
  have small : 4*(b:ℝ)*gains.length*(9*δ)≤1 := by
    dsimp [gains]; simpa only [List.length_map,List.length_range] using (show 4*(b:ℝ)*m*(9*δ)≤1 by linarith only [budget])
  have bound := scaled_enclosure b Z hb gains (9*δ) (by positivity) small localBound
  have eq : 4*(b:ℝ)*Z*gains.prod=4*(b:ℝ)*X m := by
    rw [mul_assoc,←init]
    exact congrArg (fun z => 4*(b:ℝ)*z) (telescope X pos m)
  simpa only [eq] using bound
end PEqualNP.Outside.BoundedCount32577
