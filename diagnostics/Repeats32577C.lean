import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_32577.Sample
open scoped BigOperators

theorem product_mean {A B : Type} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ)
    (hf : ∑ x, f x = 0) (hg : ∑ y, g y = 0) :
    ∑ xy : A × B, (f xy.1 + g xy.2) = 0 := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hg,add_zero]
  rw [← Finset.mul_sum,hf,mul_zero]

theorem product_variance {A B : Type} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ)
    (hg : ∑ y, g y = 0) :
    ∑ xy : A × B, (f xy.1 + g xy.2)^2 =
       (Fintype.card B : ℝ)*(∑ x, f x^2) + (Fintype.card A : ℝ)*(∑ y, g y^2) := by
  classical
  have row (x : A) : (∑ y, (f x + g y)^2) =
      (Fintype.card B : ℝ)*f x^2 + ∑ y, g y^2 := by
    have ex (y : B) : (f x+g y)^2 = (f x)^2 + (g y)^2 + (2*f x)*g y := by ring
    simp_rw [ex]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,← Finset.mul_sum,hg]
    simp [nsmul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [row]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  simp [nsmul_eq_mul]

theorem bernoulli {A : Type} [Fintype A] [Nonempty A] (Y : A → ℝ)
    (bin : ∀ t, Y t = 0 ∨ Y t = 1) (p : ℝ) (hp : (Fintype.card A : ℝ)*p = ∑ t, Y t) :
    (∑ t, (Y t-p))=0 ∧ 4*(∑ t, (Y t-p)^2) ≤ (Fintype.card A : ℝ) := by
  classical
  have n0 : 0 ≤ (Fintype.card A : ℝ) := by positivity
  have sumEq (t : A) : (Y t-p)^2 = (1-2*p)*Y t+p^2 := by rcases bin t with h|h <;> rw [h] <;> ring
  constructor
  · rw [Finset.sum_sub_distrib,← hp]; simp [nsmul_eq_mul]
  · simp_rw [sumEq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hp]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    nlinarith [mul_nonneg n0 (sq_nonneg (2*p-1))]

def Rolls (A : Type) : Nat → Type
  | 0 => Unit
  | r+1 => A × Rolls A r

instance rollsFintype (A : Type) [Fintype A] : (r : Nat) → Fintype (Rolls A r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r+1 => by
    letI := rollsFintype A r
    exact inferInstanceAs (Fintype (A × Rolls A r))

noncomputable def centeredSum {A : Type} (f : A → ℝ) : (r : Nat) → Rolls A r → ℝ
  | 0 => fun _ => 0
  | r+1 => fun s => f s.1 + centeredSum f r s.2

theorem moments {A : Type} [Fintype A] (f : A → ℝ)
    (hf : ∑ x, f x = 0) (hV : 4*(∑ x, f x^2) ≤ (Fintype.card A : ℝ)) :
    ∀ r, (∑ s : Rolls A r, centeredSum f r s) = 0 ∧
        4*(∑ s : Rolls A r, (centeredSum f r s)^2) ≤ (r:ℝ)*Fintype.card (Rolls A r) := by
  intro r
  induction r with
  | zero => simp [centeredSum]
  | succ r ih =>
    let g := centeredSum f r
    change (∑ s : A × Rolls A r, (f s.1 + g s.2)) = 0 ∧
      4*(∑ s : A × Rolls A r, (f s.1 + g s.2)^2) ≤
        ((r+1 : Nat):ℝ)*Fintype.card (A × Rolls A r)
    constructor
    · exact product_mean f g hf ih.1
    · rw [product_variance f g ih.1,Fintype.card_prod]
      push_cast
      have h1 := mul_le_mul_of_nonneg_left hV (by positivity : 0≤(Fintype.card (Rolls A r) : ℝ))
      have h2 := mul_le_mul_of_nonneg_left ih.2 (by positivity : 0≤(Fintype.card A : ℝ))
      dsimp only [g]
      nlinarith

theorem counting_chebyshev {S : Type} [Fintype S] (f : S → ℝ) (R c : ℝ)
    (energy : 4*(∑ s, (f s)^2) ≤ R * (Fintype.card S : ℝ)) :
    ((Nat.card {s : S // c^2 ≤ (f s)^2} : Nat):ℝ) * (4*c^2) ≤ R * Fintype.card S := by
  classical
  let B := Finset.univ.filter (fun s => c^2 ≤ (f s)^2)
  have lower : (∑ _s ∈ B, c^2) ≤ ∑ s ∈ B, (f s)^2 :=
    Finset.sum_le_sum (fun s hs => (Finset.mem_filter.mp hs).2)
  have upper : (∑ s ∈ B, (f s)^2) ≤ ∑ s : S, (f s)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => sq_nonneg _)
  have eq : Nat.card {s : S // c^2 ≤ (f s)^2} = B.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [eq]
  simp only [Finset.sum_const,nsmul_eq_mul] at lower
  linarith

end PEqualNP.Outside.L_meta_32577.Sample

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
namespace PEqualNP.Outside.Repeats32577
open PEqualNP.Outside.L_meta_32577.Sample PEqualNP.Outside.L_meta_32577.Ratios

def hits {A : Type} (keep : A → Bool) : (r : Nat) → Rolls A r → Nat
  | 0, _ => 0
  | r+1, s => (keep s.1).toNat + hits keep r s.2

theorem centered {A : Type} (keep : A → Bool) (p : ℝ) (r : Nat) (s : Rolls A r) :
    centeredSum (fun q => ((keep q).toNat:ℝ)-p) r s = hits keep r s - (r:ℝ)*p := by
  induction r with
  | zero => simp [hits,centeredSum]
  | succ r ih =>
    change _ + centeredSum _ r s.2 = (((keep s.1).toNat + hits keep r s.2:Nat):ℝ) - ((r+1:Nat):ℝ)*p
    rw [ih]; push_cast; ring

noncomputable def mean {A : Type} [Fintype A] (keep : A→Bool) : ℝ :=
  (∑ q, ((keep q).toNat:ℝ)) / (Fintype.card A:ℝ)

theorem sampleBad {A : Type} [Fintype A] [Nonempty A] (keep : A → Bool)
    (m H r : Nat) (hh : 0<H) (hr : 0<r) (budget : 2*m*H^2 ≤ r) :
    8*m*Nat.card {s : Rolls A r // (r:ℝ)^2/(H:ℝ)^2 ≤
      ((hits keep r s:ℝ) - (r:ℝ)*mean keep)^2} ≤ Fintype.card (Rolls A r) := by
  let Y := fun q => ((keep q).toNat:ℝ)
  have a : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have id : (Fintype.card A:ℝ) * mean keep = ∑q,Y q := by unfold mean; field_simp; rfl
  have bn : ∀q,Y q=0 ∨ Y q=1 := by intro q; cases h : keep q <;> simp [Y,h]
  obtain ⟨z,v⟩ := bernoulli Y bn (mean keep) id
  have et := (moments (fun q => Y q - mean keep) z v r).2
  have result := counting_chebyshev _ _ ((r:ℝ)/H) et
  have simpY : ∀s : Rolls A r, centeredSum (fun q => Y q-mean keep) r s =
      (hits keep r s:ℝ)-(r:ℝ)*mean keep := centered keep (mean keep) r
  simp only [simpY,div_pow] at result
  let bad := Nat.card {s : Rolls A r // (r:ℝ)^2/(H:ℝ)^2 ≤
      ((hits keep r s:ℝ) - (r:ℝ)*mean keep)^2}
  change 8*m*bad ≤ Fintype.card (Rolls A r)
  exact_mod_cast repetitions (bad:ℝ) (Fintype.card (Rolls A r)) (r:ℝ) H m (by exact_mod_cast hr) (by exact_mod_cast hh) (by positivity)
    (by exact_mod_cast budget) (by simpa only [div_pow] using result)

end PEqualNP.Outside.Repeats32577
