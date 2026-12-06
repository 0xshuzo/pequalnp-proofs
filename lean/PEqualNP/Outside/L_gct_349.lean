import Mathlib

namespace PEqualNP.Outside.L_gct_349.D35Reduction

open Finset

def rs (t : Fin 3 × Fin 5 → ℂ) (i : Fin 3) : ℂ := ∑ j, t (i, j)

def dot (t : Fin 3 × Fin 5 → ℂ) (i k : Fin 3) : ℂ := ∑ j, t (i, j) * t (k, j)

def tau (t : Fin 3 × Fin 5 → ℂ) : ℂ := ∑ j, t (0, j) * t (1, j) * t (2, j)

def e1 (t : Fin 3 × Fin 5 → ℂ) : ℂ := rs t 0 + rs t 1 + rs t 2

def e2 (t : Fin 3 × Fin 5 → ℂ) : ℂ :=
  rs t 0 * rs t 1 + rs t 0 * rs t 2 + rs t 1 * rs t 2 - (dot t 0 1 + dot t 0 2 + dot t 1 2)

def e3 (t : Fin 3 × Fin 5 → ℂ) : ℂ :=
  rs t 0 * rs t 1 * rs t 2 - rs t 0 * dot t 1 2 - rs t 1 * dot t 0 2 - rs t 2 * dot t 0 1
    + 2 * tau t

theorem inj3 : ∀ a b c : Fin 5,
    Function.Injective ![a, b, c] ↔ (a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
  decide

def tripleEquiv : (Fin 5 × Fin 5 × Fin 5) ≃ (Fin 3 → Fin 5) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv p := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

theorem sum_emb (G : Fin 5 → Fin 5 → Fin 5 → ℂ) :
    (∑ f : Fin 3 ↪ Fin 5, G (f 0) (f 1) (f 2)) =
      ∑ a, ∑ b, ∑ c, if (a ≠ b ∧ a ≠ c ∧ b ≠ c) then G a b c else 0 := by
  rw [← Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding (Fin 3) (Fin 5))
    (fun f => G (f.1 0) (f.1 1) (f.1 2)) _ (fun _ => rfl)]
  rw [← Finset.sum_subtype (s := Finset.univ.filter (fun f : Fin 3 → Fin 5 => Function.Injective f))
    (p := fun f : Fin 3 → Fin 5 => Function.Injective f) (by simp)
    (fun f => G (f 0) (f 1) (f 2))]
  rw [Finset.sum_filter]
  rw [← Fintype.sum_equiv tripleEquiv
    (fun p => if (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) then G p.1 p.2.1 p.2.2 else 0) _
    (fun p => by
      have hp : tripleEquiv p = ![p.1, p.2.1, p.2.2] := rfl
      simp [hp, inj3])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_prod_type]

theorem sum_eq (t : Fin 3 × Fin 5 → ℂ) :
    (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60 + 12 * e1 t + 3 * e2 t + e3 t := by
  have hp : ∀ f : Fin 3 ↪ Fin 5, (∏ i, (1 + t (i, f i))) =
      (1 + t (0, f 0)) * (1 + t (1, f 1)) * (1 + t (2, f 2)) := fun f => Fin.prod_univ_three _
  rw [Finset.sum_congr rfl (fun f _ => hp f)]
  rw [sum_emb (fun a b c => (1 + t (0, a)) * (1 + t (1, b)) * (1 + t (2, c)))]
  simp only [Fin.sum_univ_five, e1, e2, e3, rs, dot, tau]
  simp (config := { decide := true }) only [ne_eq, not_false_eq_true, and_self, and_true,
    true_and, and_false, false_and, ite_true, ite_false, not_true_eq_false]
  ring

theorem rs_smul (c : ℂ) (t : Fin 3 × Fin 5 → ℂ) (i : Fin 3) : rs (c • t) i = c * rs t i := by
  simp only [rs, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem dot_smul (c : ℂ) (t : Fin 3 × Fin 5 → ℂ) (i k : Fin 3) :
    dot (c • t) i k = c ^ 2 * dot t i k := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem tau_smul (c : ℂ) (t : Fin 3 × Fin 5 → ℂ) : tau (c • t) = c ^ 3 * tau t := by
  simp only [tau, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem e1_smul (c : ℂ) (t : Fin 3 × Fin 5 → ℂ) : e1 (c • t) = c * e1 t := by
  simp only [e1, rs_smul]; ring

theorem e2_smul (c : ℂ) (t : Fin 3 × Fin 5 → ℂ) : e2 (c • t) = c ^ 2 * e2 t := by
  simp only [e2, rs_smul, dot_smul]; ring

theorem e3_smul (c : ℂ) (t : Fin 3 × Fin 5 → ℂ) : e3 (c • t) = c ^ 3 * e3 t := by
  simp only [e3, rs_smul, dot_smul, tau_smul]; ring

theorem hyp_iff (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) :
    (∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60) ↔
      ∀ t ∈ L, e1 t = 0 ∧ e2 t = 0 ∧ e3 t = 0 := by
  constructor
  · intro h t ht
    have E1 := h t ht
    have E2 := h ((-1 : ℂ) • t) (L.smul_mem _ ht)
    have E3 := h ((2 : ℂ) • t) (L.smul_mem _ ht)
    rw [sum_eq] at E1 E2 E3
    rw [e1_smul, e2_smul, e3_smul] at E2 E3
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (6 * E1 - 2 * E2 - E3) / 72
    · linear_combination (E1 + E2) / 6
    · linear_combination (E3 - 3 * E1 - E2) / 6
  · intro h t ht
    obtain ⟨h1, h2, h3⟩ := h t ht
    rw [sum_eq, h1, h2, h3]
    norm_num

theorem d35_of_no_dim6
    (H : ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ), Module.finrank ℂ L = 6 →
      (∀ t ∈ L, e1 t = 0 ∧ e2 t = 0 ∧ e3 t = 0) → False) :
    ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ),
      (∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60) →
      Module.finrank ℂ L ≤ 5 := by
  intro L hL
  by_contra hlt
  push_neg at hlt
  obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := L) (n := 6) (by omega)
  have hg' : LinearIndependent ℂ (L.subtype ∘ g) :=
    hg.map' L.subtype (Submodule.ker_subtype L)
  set L' := Submodule.span ℂ (Set.range (L.subtype ∘ g)) with hL'
  have hle : L' ≤ L := by
    rw [hL', Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (g i).2
  have hdim : Module.finrank ℂ L' = 6 := by
    rw [hL', finrank_span_eq_card hg']
    simp
  have he := (hyp_iff L).1 hL
  exact H L' hdim (fun t ht => he t (hle ht))

theorem no_row_one (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ))
    (hL : ∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60)
    (t : Fin 3 × Fin 5 → ℂ) (ht : t ∈ L) (i : Fin 3) : ¬ ∀ j, t (i, j) = 1 := by
  intro hrow
  have h := hL (-t) (L.neg_mem ht)
  have h0 : (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + (-t) (i, f i))) = 0 := by
    refine Finset.sum_eq_zero (fun f _ => ?_)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hrow]
  rw [h0] at h
  norm_num at h

end PEqualNP.Outside.L_gct_349.D35Reduction

namespace PEqualNP.Outside.L_gct_349.D35K444

theorem k444_chart (x3 x4 x5 y3 y4 y5 : ℂ)
    (g1 : y3 + y4 + y5 + 1 = 0)
    (g2 : y3^2 + y4^2 + y5^2 + 1 = 0)
    (g3 : y3^3 + y4^3 + y5^3 + 1 = 0)
    (g4 : x3 + x4 + x5 + 1 = 0)
    (g5 : x3*y3 + x4*y4 + x5*y5 = 0)
    (g6 : x3*y3^2 + x4*y4^2 + x5*y5^2 = 0)
    (g7 : x3^2 + x4^2 + x5^2 + 1 = 0)
    (g8 : x3^2*y3 + x4^2*y4 + x5^2*y5 = 0)
    (g9 : x3^3 + x4^3 + x5^3 + 1 = 0) : False := by
  have h : (1 : ℂ) = 0 := by
    linear_combination
      (68/175*x3^2*x5^2+68/175*x3*x5^3+68/525*x4^2*x5*y3+68/525*x4*x5^2*y3+17/525*x5^3*y3+17/50*x5^2*y3^2-68/525*x3*x4*x5*y4-68/525*x4^2*x5*y4-34/525*x3*x5^2*y4-68/525*x4*x5^2*y4-17/525*x5^3*y4-17/50*x5^2*y3*y4+17/50*x5^2*y4^2-92/175*x3^2*x5*y5-34/525*x3*x4*x5*y5-68/525*x4^2*x5*y5-242/525*x3*x5^2*y5-68/525*x4*x5^2*y5-17/525*x5^3*y5-92/525*x4^2*y3*y5-17/50*x3*x5*y3*y5-92/525*x4*x5*y3*y5-23/525*x5^2*y3*y5+307/1050*x5*y3^2*y5+92/525*x3*x4*y4*y5+92/525*x4^2*y4*y5+449/1050*x3*x5*y4*y5+92/525*x4*x5*y4*y5+403/1050*x5^2*y4*y5-307/1050*x5*y3*y4*y5+307/1050*x5*y4^2*y5+46/525*x3*x4*y5^2+92/525*x4^2*y5^2-46/525*x3*x5*y5^2+92/525*x4*x5*y5^2+23/525*x5^2*y5^2-307/1050*x3*y3*y5^2+307/1050*x3*y4*y5^2+307/1050*x5*y4*y5^2+29/525*x3^2*x5-34/525*x3*x4*x5-68/525*x4^2*x5+233/525*x3*x5^2-68/525*x4*x5^2-17/525*x5^3+71/75*x4^2*y3-17/150*x3*x5*y3+113/105*x4*x5*y3+871/2100*x5^2*y3+718/1575*x5*y3^2-71/75*x3*x4*y4-71/75*x4^2*y4-223/525*x3*x5*y4-113/105*x4*x5*y4-157/2100*x5^2*y4-718/1575*x5*y3*y4+718/1575*x5*y4^2-92/525*x3^2*y5-27/70*x3*x4*y5-27/35*x4^2*y5-239/1050*x3*x5*y5-473/525*x4*x5*y5-779/2100*x5^2*y5-11/25*x3*y3*y5-92/525*x4*y3*y5-163/1575*x5*y3*y5+307/3150*y3^2*y5+277/525*x3*y4*y5+92/525*x4*y4*y5+2683/3150*x5*y4*y5-307/3150*y3*y4*y5+307/3150*y4^2*y5+92/525*x4*y5^2+163/1575*x5*y5^2-307/3150*y3*y5^2+307/1575*y4*y5^2+307/3150*y5^3-13/525*x3^2-71/150*x3*x4-71/75*x4^2+16/525*x3*x5-113/105*x4*x5-871/2100*x5^2-193/525*x3*y3+71/75*x4*y3+3107/6300*x5*y3+139/1575*y3^2-37/350*x3*y4-71/75*x4*y4-47/1260*x5*y4-139/1575*y3*y4+139/1575*y4^2-92/525*x3*y5-27/35*x4*y5-491/1260*x5*y5-359/2100*y3*y5+107/300*y4*y5+1691/6300*y5^2-13/525*x3-71/75*x4-3107/6300*x5+611/6300*y3-11/1260*y4+233/3150*y5-611/6300) * g1
      + (-68/525*x4^2*x5-68/525*x4*x5^2-17/525*x5^3+92/525*x4^2*y5+92/525*x4*x5*y5-311/1050*x5^2*y5-307/1050*x5*y5^2-71/75*x4^2-113/105*x4*x5-317/420*x5^2+92/525*x4*y5-677/1050*x5*y5-71/75*x4-1993/2100*x5-31/2100*y5-389/2100) * g2
      + (-17/50*x5^2-307/1050*x5*y5-718/1575*x5-307/3150*y5-139/1575) * g3
      + (-68/175*x3*x5^2*y4+68/175*x4*x5^2*y4+68/525*x4*x5*y4^2+34/525*x5^2*y4^2-68/175*x3^2*x5*y5+68/175*x3*x4*x5*y5-68/175*x4^2*x5*y5-68/175*x3*x5^2*y5+92/175*x3*x5*y4*y5-58/175*x4*x5*y4*y5-92/525*x4*y4^2*y5-449/1050*x5*y4^2*y5+92/175*x3^2*y5^2-92/175*x3*x4*y5^2+92/175*x4^2*y5^2+3/7*x3*x5*y5^2+17/105*x4*x5*y5^2+17/525*x5^2*y5^2-46/175*x4*y4*y5^2-17/50*x5*y4*y5^2-307/1050*y4^2*y5^2+23/175*x3*y5^3-23/105*x4*y5^3-23/525*x5*y5^3-307/1050*y4*y5^3-68/525*x3^2*x5+68/525*x3*x4*x5-68/525*x4^2*x5-136/525*x3*x5^2+68/525*x4*x5^2-68/525*x5^3-29/525*x3*x5*y4+131/525*x4*x5*y4+34/525*x5^2*y4+71/75*x4*y4^2+223/525*x5*y4^2+131/525*x3^2*y5-131/525*x3*x4*y5+131/525*x4^2*y5+53/525*x3*x5*y5-58/525*x4*x5*y5+32/105*x5^2*y5+92/525*x3*y4*y5+1031/1050*x4*y4*y5-10/21*x5*y4*y5-277/525*y4^2*y5-571/2100*x3*y5^2+767/700*x4*y5^2+111/700*x5*y5^2-41/50*y4*y5^2-23/175*y5^3+13/525*x3^2-13/525*x3*x4+13/525*x4^2-31/175*x3*x5+24/175*x4*x5-4/525*x5^2+13/525*x3*y4+293/210*x4*y4+223/525*x5*y4+37/350*y4^2-41/350*x3*y5+429/350*x4*y5+16/75*x5*y5-443/1050*y4*y5+313/700*y5^2-1439/2100*x3+71/60*x4+1747/2100*x5+37/350*y4+111/350*y5+71/100) * g4
      + (-68/175*x5^3+68/525*x4*x5*y4+34/525*x5^2*y4+34/525*x4*x5*y5+242/525*x5^2*y5-92/525*x4*y4*y5-46/525*x5*y4*y5-46/525*x4*y5^2+449/1050*x5*y5^2+307/1050*y5^3+34/525*x4*x5-233/525*x5^2+71/75*x4*y4+113/210*x5*y4+27/70*x4*y5+143/210*x5*y5-46/525*y4*y5+769/1050*y5^2+71/150*x4+29/350*x5+71/150*y4+172/175*y5+206/525) * g5
      + (17/50*x5*y5+307/1050*y5^2+17/150*x5+11/25*y5+193/525) * g6
      + (68/175*x5^2*y5-3/7*x5*y5^2-23/175*y5^3+89/175*x5*y5-11/140*y5^2+17/75*x5+71/1050*y5+1439/2100) * g7
      + (-68/175*x5^2+92/175*x5*y5-29/525*x5+92/525*y5+13/525) * g8
      + (68/175*x5*y5-92/175*y5^2+68/525*x5-131/525*y5-13/525) * g9
  exact one_ne_zero h

def P (v : Fin 5 → ℂ) : Prop := ∑ l, v l = 0 ∧ ∑ l, v l ^ 2 = 0 ∧ ∑ l, v l ^ 3 = 0

theorem chart_vec (x y : Fin 5 → ℂ) (hx0 : x 0 = 1) (hx1 : x 1 = 0) (hy0 : y 0 = 0)
    (hy1 : y 1 = 1) (h1 : P x) (h2 : P y) (h3 : P (x + y)) (h4 : P (x - y)) : False := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  obtain ⟨c1, c2, c3⟩ := h3
  obtain ⟨d1, d2, d3⟩ := h4
  simp only [P, Fin.sum_univ_five, Pi.add_apply, Pi.sub_apply, hx0, hx1, hy0, hy1] at *
  apply k444_chart (x 2) (x 3) (x 4) (y 2) (y 3) (y 4)
  · linear_combination b1
  · linear_combination b2
  · linear_combination b3
  · linear_combination a1
  · linear_combination (c2 - a2 - b2) / 2
  · linear_combination (c3 + d3 - 2 * a3) / 6
  · linear_combination a2
  · linear_combination (c3 - d3 - 2 * b3) / 6
  · linear_combination a3

theorem P_comp (v : Fin 5 → ℂ) (σ : Equiv.Perm (Fin 5)) : P (v ∘ σ) ↔ P v := by
  simp only [P, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun l => v l), Equiv.sum_comp σ (fun l => v l ^ 2),
    Equiv.sum_comp σ (fun l => v l ^ 3)]

theorem perm01 (i j : Fin 5) (h : i ≠ j) : ∃ σ : Equiv.Perm (Fin 5), σ 0 = i ∧ σ 1 = j :=
  ⟨(Equiv.swap 0 i).trans (Equiv.swap (Equiv.swap 0 i 1) j), by revert i j; decide⟩

theorem exists_minor (x y : Fin 5 → ℂ) (hli : LinearIndependent ℂ ![x, y]) :
    ∃ i j, x i * y j - x j * y i ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  rw [Fintype.linearIndependent_iff] at hli
  have hx : x ≠ 0 := by
    intro hx
    have := hli ![1, 0] (by simp [Fin.sum_univ_two, hx])
    simpa using this 0
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push_neg at h; exact hx (funext h)
  have := hli ![y i / x i, -1] (by
    rw [Fin.sum_univ_two]
    funext j
    have hm := hcon i j
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_fin_one, Matrix.head_cons]
    field_simp
    linear_combination -hm)
  have h1 := this 1
  simp at h1

theorem prop33 : ∀ S : Submodule ℂ (Fin 5 → ℂ),
    (∀ v ∈ S, ∑ l, v l = 0 ∧ ∑ l, v l ^ 2 = 0 ∧ ∑ l, v l ^ 3 = 0) →
    Module.finrank ℂ S ≤ 1 := by
  intro S hS
  by_contra hlt
  push_neg at hlt
  obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := S) (n := 2) (by omega)
  have hg' : LinearIndependent ℂ (S.subtype ∘ g) := hg.map' S.subtype (Submodule.ker_subtype S)
  set x : Fin 5 → ℂ := (g 0 : Fin 5 → ℂ)
  set y : Fin 5 → ℂ := (g 1 : Fin 5 → ℂ)
  have hxS : x ∈ S := (g 0).2
  have hyS : y ∈ S := (g 1).2
  have hpair : LinearIndependent ℂ ![x, y] := by
    convert hg' using 1
    funext k; fin_cases k <;> rfl
  obtain ⟨i, j, hd⟩ := exists_minor x y hpair
  have hij : i ≠ j := by rintro rfl; apply hd; ring
  obtain ⟨σ, hσ0, hσ1⟩ := perm01 i j hij
  set d := x i * y j - x j * y i
  set x' : Fin 5 → ℂ := d⁻¹ • (y j • x - x j • y)
  set y' : Fin 5 → ℂ := d⁻¹ • (x i • y - y i • x)
  have hx'S : x' ∈ S := S.smul_mem _ (S.sub_mem (S.smul_mem _ hxS) (S.smul_mem _ hyS))
  have hy'S : y' ∈ S := S.smul_mem _ (S.sub_mem (S.smul_mem _ hyS) (S.smul_mem _ hxS))
  have hP : ∀ v ∈ S, P (v ∘ σ) := fun v hv => (P_comp v σ).2 (hS v hv)
  apply chart_vec (x' ∘ σ) (y' ∘ σ)
  · simp only [Function.comp_apply, hσ0, x', Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp; ring
  · simp only [Function.comp_apply, hσ1, x', Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · simp only [Function.comp_apply, hσ0, y', Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · simp only [Function.comp_apply, hσ1, y', Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp; ring
  · exact hP x' hx'S
  · exact hP y' hy'S
  · exact hP (x' + y') (S.add_mem hx'S hy'S)
  · exact hP (x' - y') (S.sub_mem hx'S hy'S)

end PEqualNP.Outside.L_gct_349.D35K444

namespace PEqualNP.Outside.L_gct_349.D35Case444

open PEqualNP.Outside.L_gct_349.D35Reduction PEqualNP.Outside.L_gct_349.D35K444 Module

def mk (a b c : Fin 5 → ℂ) : Fin 3 × Fin 5 → ℂ := fun p => ![a, b, c] p.1 p.2

def single (i : Fin 3) (z : Fin 5 → ℂ) : Fin 3 × Fin 5 → ℂ := fun p => if p.1 = i then z p.2 else 0

theorem mk_eq (a b c : Fin 5 → ℂ) : mk a b c = single 0 a + single 1 b + single 2 c := by
  funext ⟨p, l⟩
  fin_cases p <;> simp [mk, single]

theorem exists_pair (A : Submodule ℂ (Fin 5 → ℂ)) (h : 2 ≤ finrank ℂ A) :
    ∃ x y, x ∈ A ∧ y ∈ A ∧ LinearIndependent ℂ ![x, y] := by
  obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := A) (n := 2) h
  have hg' : LinearIndependent ℂ (A.subtype ∘ g) := hg.map' A.subtype (Submodule.ker_subtype A)
  refine ⟨(g 0 : Fin 5 → ℂ), (g 1 : Fin 5 → ℂ), (g 0).2, (g 1).2, ?_⟩
  convert hg' using 1
  funext k; fin_cases k <;> rfl

theorem exists_sub (A : Submodule ℂ (Fin 5 → ℂ)) (n : ℕ) (h : n ≤ finrank ℂ A) :
    ∃ T ≤ A, finrank ℂ T = n := by
  obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := A) (n := n) h
  have hg' : LinearIndependent ℂ (A.subtype ∘ g) := hg.map' A.subtype (Submodule.ker_subtype A)
  refine ⟨Submodule.span ℂ (Set.range (A.subtype ∘ g)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (g i).2
  · rw [finrank_span_eq_card hg']
    simp

theorem perp_unique (A T T' : Submodule ℂ (Fin 5 → ℂ)) (hA : finrank ℂ A = 2)
    (hT : finrank ℂ T = 2) (hT' : finrank ℂ T' = 2)
    (sA : ∀ x ∈ A, ∑ l, x l = 0) (sT : ∀ y ∈ T, ∑ l, y l = 0) (sT' : ∀ y ∈ T', ∑ l, y l = 0)
    (oT : ∀ x ∈ A, ∀ y ∈ T, ∑ l, x l * y l = 0) (oT' : ∀ x ∈ A, ∀ y ∈ T', ∑ l, x l * y l = 0) :
    T = T' := by
  obtain ⟨x, x', hx, hx', hli⟩ := exists_pair A (by omega)
  let M : Matrix (Fin 3) (Fin 5) ℂ := Matrix.of ![fun _ => 1, x, x']
  have hrow : LinearIndependent ℂ M.row := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    have hsum : ∑ l, (∑ i, g i • M.row i) l = 0 := by rw [hg]; simp
    have hsx := sA x hx
    have hsx' := sA x' hx'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hsum
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at hsum
    simp only [M, Matrix.row, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hsum
    rw [hsx, hsx'] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hg0 : g 0 = 0 := by
      have : g 0 * 5 = 0 := by linear_combination hsum
      simpa using this
    have h12 := hli ![g 1, g 2] (by
      have hM1 : M.row 1 = x := rfl
      have hM2 : M.row 2 = x' := rfl
      rw [Fin.sum_univ_three, hg0, zero_smul, zero_add, hM1, hM2] at hg
      simpa [Fin.sum_univ_two] using hg)
    intro i
    fin_cases i
    · exact hg0
    · simpa using h12 0
    · simpa using h12 1
  have hrank : M.rank = 3 := by rw [hrow.rank_matrix]; simp
  have hker : finrank ℂ (LinearMap.ker M.mulVecLin) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [← Matrix.rank, hrank] at h
    simp at h
    omega
  have hle : ∀ U : Submodule ℂ (Fin 5 → ℂ), (∀ y ∈ U, ∑ l, y l = 0) →
      (∀ x ∈ A, ∀ y ∈ U, ∑ l, x l * y l = 0) → U ≤ LinearMap.ker M.mulVecLin := by
    intro U sU oU y hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    fin_cases i
    · simpa [M, Matrix.mulVec, dotProduct] using sU y hy
    · simpa [M, Matrix.mulVec, dotProduct] using oU x hx y hy
    · simpa [M, Matrix.mulVec, dotProduct] using oU x' hx' y hy
  have e1' := Submodule.eq_of_le_of_finrank_eq (hle T sT oT) (hT.trans hker.symm)
  have e2' := Submodule.eq_of_le_of_finrank_eq (hle T' sT' oT') (hT'.trans hker.symm)
  rw [e1', e2']

theorem case_s222 (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ))
    (hL : ∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60)
    (S : Fin 3 → Submodule ℂ (Fin 5 → ℂ)) (hS : ∀ i, 2 ≤ Module.finrank ℂ (S i))
    (hsing : ∀ i, ∀ z ∈ S i, (fun p : Fin 3 × Fin 5 => if p.1 = i then z p.2 else 0) ∈ L) :
    False := by
  have he := (hyp_iff L).1 hL
  choose T hTS hT using fun i => exists_sub (S i) 2 (hS i)
  have hmem : ∀ a ∈ T 0, ∀ b ∈ T 1, ∀ c ∈ T 2, mk a b c ∈ L := by
    intro a ha b hb c hc
    rw [mk_eq]
    exact L.add_mem (L.add_mem (hsing 0 a (hTS 0 ha)) (hsing 1 b (hTS 1 hb)))
      (hsing 2 c (hTS 2 hc))
  have key : ∀ a ∈ T 0, ∀ b ∈ T 1, ∀ c ∈ T 2,
      (∑ l, a l) + (∑ l, b l) + (∑ l, c l) = 0 ∧
      (∑ l, a l) * (∑ l, b l) + (∑ l, a l) * (∑ l, c l) + (∑ l, b l) * (∑ l, c l)
        - ((∑ l, a l * b l) + (∑ l, a l * c l) + (∑ l, b l * c l)) = 0 ∧
      (∑ l, a l) * (∑ l, b l) * (∑ l, c l) - (∑ l, a l) * (∑ l, b l * c l)
        - (∑ l, b l) * (∑ l, a l * c l) - (∑ l, c l) * (∑ l, a l * b l)
        + 2 * (∑ l, a l * b l * c l) = 0 := by
    intro a ha b hb c hc
    obtain ⟨h1, h2, h3⟩ := he _ (hmem a ha b hb c hc)
    exact ⟨h1, h2, h3⟩
  have z0 := (T 0).zero_mem
  have z1 := (T 1).zero_mem
  have z2 := (T 2).zero_mem
  have s0 : ∀ a ∈ T 0, ∑ l, a l = 0 := fun a ha => by simpa using (key a ha 0 z1 0 z2).1
  have s1 : ∀ b ∈ T 1, ∑ l, b l = 0 := fun b hb => by simpa using (key 0 z0 b hb 0 z2).1
  have s2 : ∀ c ∈ T 2, ∑ l, c l = 0 := fun c hc => by simpa using (key 0 z0 0 z1 c hc).1
  have o01 : ∀ a ∈ T 0, ∀ b ∈ T 1, ∑ l, a l * b l = 0 := fun a ha b hb => by
    have := (key a ha b hb 0 z2).2.1
    simpa [s0 a ha, s1 b hb] using this
  have o02 : ∀ a ∈ T 0, ∀ c ∈ T 2, ∑ l, a l * c l = 0 := fun a ha c hc => by
    have := (key a ha 0 z1 c hc).2.1
    simpa [s0 a ha, s2 c hc] using this
  have o12 : ∀ b ∈ T 1, ∀ c ∈ T 2, ∑ l, b l * c l = 0 := fun b hb c hc => by
    have := (key 0 z0 b hb c hc).2.1
    simpa [s1 b hb, s2 c hc] using this
  have tau0 : ∀ a ∈ T 0, ∀ b ∈ T 1, ∀ c ∈ T 2, ∑ l, a l * b l * c l = 0 := by
    intro a ha b hb c hc
    have := (key a ha b hb c hc).2.2
    rw [s0 a ha, s1 b hb, s2 c hc] at this
    linear_combination this / 2
  have comm : ∀ x y : Fin 5 → ℂ, ∑ l, x l * y l = ∑ l, y l * x l := fun x y =>
    Finset.sum_congr rfl (fun l _ => mul_comm _ _)

  have h12 : T 1 = T 2 := perp_unique (T 0) (T 1) (T 2) (hT 0) (hT 1) (hT 2) s0 s1 s2 o01 o02

  have h01 : T 0 = T 1 := perp_unique (T 2) (T 0) (T 1) (hT 2) (hT 0) (hT 1) s2 s0 s1
    (fun c hc a ha => by rw [comm]; exact o02 a ha c hc)
    (fun c hc b hb => by rw [comm]; exact o12 b hb c hc)
  have hP : ∀ v ∈ T 0, ∑ l, v l = 0 ∧ ∑ l, v l ^ 2 = 0 ∧ ∑ l, v l ^ 3 = 0 := by
    intro v hv
    have hv1 : v ∈ T 1 := h01 ▸ hv
    have hv2 : v ∈ T 2 := h12 ▸ hv1
    refine ⟨s0 v hv, ?_, ?_⟩
    · rw [← o01 v hv v hv1]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    · rw [← tau0 v hv v hv1 v hv2]
      exact Finset.sum_congr rfl (fun l _ => by ring)
  have := prop33 (T 0) hP
  rw [hT 0] at this
  omega

def rowMap (i : Fin 3) : (Fin 3 × Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) where
  toFun t := fun j => t (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem singles_of (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) (hdim : finrank ℂ L ≤ 6)
    (i j k : Fin 3) (hj : 4 ≤ finrank ℂ ↥(L ⊓ LinearMap.ker (rowMap j)))
    (hk : 4 ≤ finrank ℂ ↥(L ⊓ LinearMap.ker (rowMap k)))
    (hcov : ∀ p : Fin 3, p ≠ i → p = j ∨ p = k) :
    ∃ S : Submodule ℂ (Fin 5 → ℂ), 2 ≤ finrank ℂ S ∧ ∀ z ∈ S, single i z ∈ L := by
  set s := L ⊓ LinearMap.ker (rowMap j)
  set t := L ⊓ LinearMap.ker (rowMap k)
  have hst : finrank ℂ ↥(s ⊔ t) ≤ 6 :=
    (Submodule.finrank_mono (sup_le inf_le_left inf_le_left)).trans hdim
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq s t
  have hinf : 2 ≤ finrank ℂ ↥(s ⊓ t) := by omega
  let f := rowMap i ∘ₗ (s ⊓ t).subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    apply Subtype.ext
    have hus : (u : Fin 3 × Fin 5 → ℂ) ∈ s := u.2.1
    have hut : (u : Fin 3 × Fin 5 → ℂ) ∈ t := u.2.2
    have hj0 := congrFun (LinearMap.mem_ker.1 hus.2)
    have hk0 := congrFun (LinearMap.mem_ker.1 hut.2)
    have hi0 := congrFun hu
    funext ⟨p, l⟩
    simp only [Submodule.coe_zero, Pi.zero_apply]
    by_cases hp : p = i
    · subst hp; exact hi0 l
    · rcases hcov p hp with rfl | rfl
      · exact hj0 l
      · exact hk0 l
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj]; exact hinf
  · rintro z ⟨u, rfl⟩
    have hus : (u : Fin 3 × Fin 5 → ℂ) ∈ s := u.2.1
    have hut : (u : Fin 3 × Fin 5 → ℂ) ∈ t := u.2.2
    have hj0 := congrFun (LinearMap.mem_ker.1 hus.2)
    have hk0 := congrFun (LinearMap.mem_ker.1 hut.2)
    have : single i (f u) = (u : Fin 3 × Fin 5 → ℂ) := by
      funext ⟨p, l⟩
      by_cases hp : p = i
      · subst hp; simp [single, f, rowMap]
      · simp only [single, hp, ite_false]
        rcases hcov p hp with rfl | rfl
        · exact (hj0 l).symm
        · exact (hk0 l).symm
    rw [this]
    exact hus.1

theorem case_k444 (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ))
    (hL : ∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60)
    (hdim : Module.finrank ℂ L = 6)
    (hk : ∀ i : Fin 3, 4 ≤ Module.finrank ℂ
      ↥(L ⊓ LinearMap.ker (LinearMap.pi (fun j : Fin 5 => LinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 3 × Fin 5 => ℂ) (i, j))))) :
    False := by
  have hk' : ∀ i : Fin 3, 4 ≤ finrank ℂ ↥(L ⊓ LinearMap.ker (rowMap i)) := fun i => hk i
  obtain ⟨S0, hS0, h0⟩ := singles_of L hdim.le 0 1 2 (hk' 1) (hk' 2) (by decide)
  obtain ⟨S1, hS1, h1⟩ := singles_of L hdim.le 1 0 2 (hk' 0) (hk' 2) (by decide)
  obtain ⟨S2, hS2, h2⟩ := singles_of L hdim.le 2 0 1 (hk' 0) (hk' 1) (by decide)
  refine case_s222 L hL ![S0, S1, S2] (fun i => by fin_cases i <;> assumption) ?_
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end PEqualNP.Outside.L_gct_349.D35Case444

namespace PEqualNP.Outside.L_gct_349.D35Main

open PEqualNP.Outside.L_gct_349.D35Reduction PEqualNP.Outside.L_gct_349.D35Case444 Module

theorem k_ge (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ))
    (hL : ∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60) (i : Fin 3) :
    finrank ℂ L ≤ finrank ℂ ↥(L ⊓ LinearMap.ker (rowMap i)) + 4 := by
  let f := rowMap i ∘ₗ L.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have h1 : (fun _ : Fin 5 => (1 : ℂ)) ∈ LinearMap.range f := htop ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := h1
    exact no_row_one L hL u u.2 i (fun j => congrFun hu j)
  have hr4 : finrank ℂ ↥(LinearMap.range f) ≤ 4 := by
    have := Submodule.finrank_lt hrange.ne
    simp at this
    omega
  have hker : finrank ℂ ↥(LinearMap.ker f) ≤ finrank ℂ ↥(L ⊓ LinearMap.ker (rowMap i)) := by
    have heq := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective L.subtype L.injective_subtype (LinearMap.ker f))
    rw [heq]
    apply Submodule.finrank_mono
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u.2, hu⟩
  omega

theorem d35_of_remaining
    (H : ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ),
      (∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60) →
      Module.finrank ℂ L = 6 →
      (∃ i : Fin 3, Module.finrank ℂ
        ↥(L ⊓ LinearMap.ker (LinearMap.pi (fun j : Fin 5 => LinearMap.proj (R := ℂ)
          (φ := fun _ : Fin 3 × Fin 5 => ℂ) (i, j)))) ≤ 3) → False) :
    ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ),
      (∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60) →
      Module.finrank ℂ L ≤ 5 := by
  apply d35_of_no_dim6
  intro L hdim he
  have hL := (hyp_iff L).2 he
  by_cases hk : ∀ i : Fin 3, 4 ≤ Module.finrank ℂ
      ↥(L ⊓ LinearMap.ker (LinearMap.pi (fun j : Fin 5 => LinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 3 × Fin 5 => ℂ) (i, j))))
  · exact case_k444 L hL hdim hk
  · push_neg at hk
    obtain ⟨i, hi⟩ := hk
    exact H L hL hdim ⟨i, by omega⟩

end PEqualNP.Outside.L_gct_349.D35Main

theorem PEqualNP.Outside.L_gct_349 :
    ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ),
      (∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60) →
      Module.finrank ℂ L = 6 →
      ∃ i : Fin 3, Module.finrank ℂ
        (L ⊓ ⨅ j : Fin 5, LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 × Fin 5 => ℂ) (i, j)) :
          Submodule ℂ (Fin 3 × Fin 5 → ℂ)) ≤ 3 := by
  intro L hL hdim
  by_contra hcon
  push_neg at hcon
  apply PEqualNP.Outside.L_gct_349.D35Case444.case_k444 L hL hdim
  intro i
  have h := hcon i
  rw [LinearMap.ker_pi]
  omega
