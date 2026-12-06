import Mathlib

namespace PEqualNP.Outside.L_gct_350.D35Reduction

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

end PEqualNP.Outside.L_gct_350.D35Reduction

namespace PEqualNP.Outside.L_gct_350.D35K444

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

end PEqualNP.Outside.L_gct_350.D35K444

namespace PEqualNP.Outside.L_gct_350.D35Case444

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35K444 Module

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

end PEqualNP.Outside.L_gct_350.D35Case444

namespace PEqualNP.Outside.L_gct_350.D35Main

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444 Module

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

end PEqualNP.Outside.L_gct_350.D35Main

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444 Finset Module

def Qf (a b : Fin 5 → ℂ) (l : Fin 5) : ℂ :=
  ((∑ m, a m) - a l) * ((∑ m, b m) - b l) - ((∑ m, a m * b m) - a l * b l)

theorem single_same (i : Fin 3) (z : Fin 5 → ℂ) (l : Fin 5) : single i z (i, l) = z l := by
  simp [single]

theorem single_ne {i p : Fin 3} (h : p ≠ i) (z : Fin 5 → ℂ) (l : Fin 5) : single i z (p, l) = 0 := by
  simp [single, h]

theorem cases3 {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 2) ∨
    (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
  revert i j k; decide

theorem e1_row {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : Fin 3 × Fin 5 → ℂ) :
    e1 t = rs t i + rs t j + rs t k := by
  rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (unfold e1; ring)

theorem e2_row {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : Fin 3 × Fin 5 → ℂ) :
    e2 t = rs t i * (rs t j + rs t k) - (dot t i j + dot t i k) + (rs t j * rs t k - dot t j k) := by
  rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (simp only [e2, dot, Fin.sum_univ_five]; ring)

theorem e3_row {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : Fin 3 × Fin 5 → ℂ) :
    e3 t = ∑ l, t (i, l) * Qf (fun m => t (j, m)) (fun m => t (k, m)) l := by
  rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (simp only [e3, rs, dot, tau, Qf, Fin.sum_univ_five]; ring)

theorem Qf_pm (a b a' b' : Fin 5 → ℂ) (l : Fin 5) :
    Qf (fun m => a m + a' m) (fun m => b m + b' m) l + Qf (fun m => a m - a' m) (fun m => b m - b' m) l
      = 2 * Qf a b l + 2 * Qf a' b' l := by
  simp only [Qf, Fin.sum_univ_five]; ring

theorem sum_Qf (a b : Fin 5 → ℂ) :
    ∑ l, Qf a b l = 3 * ((∑ m, a m) * (∑ m, b m) - ∑ m, a m * b m) := by
  simp only [Qf, Fin.sum_univ_five]; ring

def Sol (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) : Prop := ∀ t ∈ L, e1 t = 0 ∧ e2 t = 0 ∧ e3 t = 0

theorem T5 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Fin 3 × Fin 5 → ℂ} (hx : x ∈ L)
    (hx0 : ∀ l, x (i, l) = 0) {v : Fin 3 × Fin 5 → ℂ} (hv : v ∈ L) :
    ∑ l, v (i, l) * Qf (fun m => x (j, m)) (fun m => x (k, m)) l = 0 := by
  have h1 := (he _ (L.add_mem hv hx)).2.2
  have h2 := (he _ (L.sub_mem hv hx)).2.2
  have h3 := (he v hv).2.2
  rw [e3_row hij hik hjk] at h1 h2 h3
  simp only [Pi.add_apply, Pi.sub_apply, hx0, add_zero, sub_zero] at h1 h2
  have hsum : (∑ l, v (i, l) * Qf (fun m => v (j, m) + x (j, m)) (fun m => v (k, m) + x (k, m)) l)
      + (∑ l, v (i, l) * Qf (fun m => v (j, m) - x (j, m)) (fun m => v (k, m) - x (k, m)) l)
      = 2 * (∑ l, v (i, l) * Qf (fun m => v (j, m)) (fun m => v (k, m)) l)
        + 2 * (∑ l, v (i, l) * Qf (fun m => x (j, m)) (fun m => x (k, m)) l) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have := Qf_pm (fun m => v (j, m)) (fun m => v (k, m)) (fun m => x (j, m)) (fun m => x (k, m)) l
    linear_combination v (i, l) * this
  linear_combination (h1 + h2 - 2 * h3 - hsum) / 2

theorem T5_one {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Fin 3 × Fin 5 → ℂ} (hx : x ∈ L)
    (hx0 : ∀ l, x (i, l) = 0) :
    ∑ l, Qf (fun m => x (j, m)) (fun m => x (k, m)) l = 0 := by
  have h2 := (he x hx).2.1
  rw [e2_row hij hik hjk] at h2
  simp only [rs, dot, hx0, zero_mul, Finset.sum_const_zero, zero_add, sub_zero] at h2
  rw [sum_Qf]
  linear_combination 3 * h2

theorem SR {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {r p q : Fin 3}
    (hrp : r ≠ p) (hrq : r ≠ q) (hpq : p ≠ q) {z : Fin 5 → ℂ} (hz : single r z ∈ L)
    {v : Fin 3 × Fin 5 → ℂ} (hv : v ∈ L) :
    ∑ l, z l = 0 ∧ ∑ l, z l * (v (p, l) + v (q, l)) = 0 ∧
      ∑ l, z l * Qf (fun m => v (p, m)) (fun m => v (q, m)) l = 0 := by
  have hr : ∀ l, single r z (r, l) = z l := single_same r z
  have hp : ∀ l, single r z (p, l) = 0 := single_ne (Ne.symm hrp) z
  have hq : ∀ l, single r z (q, l) = 0 := single_ne (Ne.symm hrq) z
  have hz1 := (he _ hz).1
  rw [e1_row hrp hrq hpq] at hz1
  simp only [rs, hr, hp, hq, Finset.sum_const_zero, add_zero] at hz1
  have a2 := (he _ (L.add_mem hv hz)).2.1
  have b2 := (he v hv).2.1
  have a3 := (he _ (L.add_mem hv hz)).2.2
  have b3 := (he v hv).2.2
  rw [e2_row hrp hrq hpq] at a2 b2
  rw [e3_row hrp hrq hpq] at a3 b3
  simp only [rs, dot, Pi.add_apply, hr, hp, hq, add_zero] at a2 a3 b2
  refine ⟨hz1, ?_, ?_⟩
  · simp only [Fin.sum_univ_five] at a2 b2 hz1 ⊢
    linear_combination b2 - a2 + (v (p, 0) + v (p, 1) + v (p, 2) + v (p, 3) + v (p, 4)
      + v (q, 0) + v (q, 1) + v (q, 2) + v (q, 3) + v (q, 4)) * hz1
  · have : ∑ l, (v (r, l) + z l) * Qf (fun m => v (p, m)) (fun m => v (q, m)) l
        = (∑ l, v (r, l) * Qf (fun m => v (p, m)) (fun m => v (q, m)) l)
          + ∑ l, z l * Qf (fun m => v (p, m)) (fun m => v (q, m)) l := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    linear_combination a3 - b3 - this

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444 Finset Module

abbrev Kr (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) (i : Fin 3) : Submodule ℂ (Fin 3 × Fin 5 → ℂ) :=
  L ⊓ LinearMap.ker (rowMap i)

theorem mem_Kr {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i : Fin 3} {x : Fin 3 × Fin 5 → ℂ} :
    x ∈ Kr L i ↔ x ∈ L ∧ ∀ l, x (i, l) = 0 := by
  simp only [Kr, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun l => congrFun h2 l⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, funext h2⟩

theorem Qf_eq (t : Fin 3 × Fin 5 → ℂ) (j k : Fin 3) (l : Fin 5) :
    Qf (fun m => t (j, m)) (fun m => t (k, m)) l
      = (rs t j - t (j, l)) * (rs t k - t (k, l)) - (dot t j k - t (j, l) * t (k, l)) := rfl

theorem e12_K {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Fin 3 × Fin 5 → ℂ} (hx : x ∈ L)
    (hx0 : ∀ l, x (i, l) = 0) :
    rs x j + rs x k = 0 ∧ rs x j * rs x k - dot x j k = 0 := by
  obtain ⟨h1, h2, -⟩ := he x hx
  rw [e1_row hij hik hjk] at h1
  rw [e2_row hij hik hjk] at h2
  have hr : rs x i = 0 := by simp [rs, hx0]
  have hd1 : dot x i j = 0 := by simp [dot, hx0]
  have hd2 : dot x i k = 0 := by simp [dot, hx0]
  rw [hr, hd1, hd2] at h2
  rw [hr] at h1
  constructor
  · linear_combination h1
  · linear_combination h2

def beta2 : LinearMap.BilinForm ℂ ((Fin 5 → ℂ) × (Fin 5 → ℂ)) :=
  LinearMap.mk₂ ℂ (fun x y => (∑ l, x.1 l) * (∑ l, y.2 l) + (∑ l, y.1 l) * (∑ l, x.2 l)
      - ∑ l, x.1 l * y.2 l - ∑ l, y.1 l * x.2 l)
    (by intros; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Fin.sum_univ_five]; ring)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_five]; ring)
    (by intros; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Fin.sum_univ_five]; ring)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_five]; ring)

theorem beta2_apply (x y : (Fin 5 → ℂ) × (Fin 5 → ℂ)) :
    beta2 x y = (∑ l, x.1 l) * (∑ l, y.2 l) + (∑ l, y.1 l) * (∑ l, x.2 l)
      - ∑ l, x.1 l * y.2 l - ∑ l, y.1 l * x.2 l := rfl

theorem eq_sum_zero (w : Fin 5 → ℂ) (h : ∀ l, w l = ∑ m, w m) : w = 0 := by
  have hs : ∑ m, w m = 0 := by
    have := h 0
    have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    simp only [Fin.sum_univ_five] at this h1 h2 h3 h4 ⊢
    linear_combination (-(1:ℂ)/4) * (this + h1 + h2 + h3 + h4)
  funext l
  rw [h l, hs]; rfl

theorem beta2_ker : LinearMap.ker beta2 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have h := fun y => LinearMap.congr_fun hx y
  simp only [LinearMap.zero_apply, beta2_apply] at h
  have h2 : ∀ l, x.2 l = ∑ m, x.2 m := by
    intro l
    have := h ((fun m => if m = l then 1 else 0), 0)
    simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, zero_add, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_zero] at this
    linear_combination -this
  have h1 : ∀ l, x.1 l = ∑ m, x.1 m := by
    intro l
    have := h (0, (fun m => if m = l then 1 else 0))
    simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, zero_mul, add_zero, mul_ite,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_zero] at this
    linear_combination -this
  have hx1 := eq_sum_zero _ h1
  have hx2 := eq_sum_zero _ h2
  rw [Submodule.mem_bot]
  exact Prod.ext hx1 hx2

theorem iso_bound (W : Submodule ℂ ((Fin 5 → ℂ) × (Fin 5 → ℂ)))
    (hiso : ∀ x ∈ W, ∀ y ∈ W, beta2 x y = 0)
    (hJ : ∀ x ∈ W, ∑ l, x.1 l + ∑ l, x.2 l = 0)
    (hJW : ((fun _ => (1 : ℂ)), (fun _ => (1 : ℂ))) ∉ W) : finrank ℂ W ≤ 4 := by
  set J : (Fin 5 → ℂ) × (Fin 5 → ℂ) := ((fun _ => (1 : ℂ)), (fun _ => (1 : ℂ))) with hJdef
  have hJ0 : J ≠ 0 := by
    intro h
    have := congrArg (fun p => p.1 0) h
    simp [hJdef] at this
  have hle : W ⊔ Submodule.span ℂ {J} ≤ beta2.orthogonal W := by
    apply sup_le
    · intro y hy
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro x hx
      exact hiso x hx y hy
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.BilinForm.mem_orthogonal_iff]
      intro x hx
      show beta2 x J = 0
      have := hJ x hx
      rw [beta2_apply]
      simp only [hJdef, mul_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      linear_combination 4 * this
  have hdisj : W ⊓ Submodule.span ℂ {J} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hJ0).2 hJW)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℂ {J})
  rw [hdisj, finrank_bot, finrank_span_singleton hJ0] at hsum
  have horth := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := beta2) W
  rw [beta2_ker, inf_bot_eq, finrank_bot] at horth
  have hmono := Submodule.finrank_mono hle
  have h10 : finrank ℂ ((Fin 5 → ℂ) × (Fin 5 → ℂ)) = 10 := by simp
  omega

theorem k_le4 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : finrank ℂ (Kr L i) ≤ 4 := by
  let f : Kr L i →ₗ[ℂ] (Fin 5 → ℂ) × (Fin 5 → ℂ) :=
    (LinearMap.prod (rowMap j) (rowMap k)) ∘ₗ (Kr L i).subtype
  have hf : ∀ u : Kr L i, f u = ((fun l => (u : Fin 3 × Fin 5 → ℂ) (j, l)),
      (fun l => (u : Fin 3 × Fin 5 → ℂ) (k, l))) := fun u => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [hf] at hu
    have hu1 := congrArg Prod.fst hu
    have hu2 := congrArg Prod.snd hu
    have hu0 := (mem_Kr.1 u.2).2
    apply Subtype.ext
    funext ⟨p, l⟩
    simp only [Submodule.coe_zero, Pi.zero_apply]
    rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    fin_cases p <;> first | exact hu0 l | exact congrFun hu1 l | exact congrFun hu2 l
  rw [← LinearMap.finrank_range_of_inj hinj]
  have key : ∀ u : Kr L i, rs (u : Fin 3 × Fin 5 → ℂ) j + rs (u : Fin 3 × Fin 5 → ℂ) k = 0 ∧
      rs (u : Fin 3 × Fin 5 → ℂ) j * rs (u : Fin 3 × Fin 5 → ℂ) k
        - dot (u : Fin 3 × Fin 5 → ℂ) j k = 0 :=
    fun u => e12_K he hij hik hjk (mem_Kr.1 u.2).1 (mem_Kr.1 u.2).2
  apply iso_bound
  · rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩
    rw [hf, hf, beta2_apply]
    have h1 := key u
    have h2 := key w
    have h3 := key (u + w)
    simp only [Submodule.coe_add, rs, dot, Pi.add_apply, Fin.sum_univ_five] at h1 h2 h3 ⊢
    linear_combination h3.2 - h1.2 - h2.2
  · rintro _ ⟨u, rfl⟩
    rw [hf]
    exact (key u).1
  · rintro ⟨u, hu⟩
    rw [hf] at hu
    have h1 := (key u).1
    have ha := congrArg Prod.fst hu
    have hb := congrArg Prod.snd hu
    simp only [rs] at h1
    rw [show (∑ l, (u : Fin 3 × Fin 5 → ℂ) (j, l)) = ∑ l : Fin 5, (1 : ℂ) from
        Finset.sum_congr rfl (fun l _ => congrFun ha l),
      show (∑ l, (u : Fin 3 × Fin 5 → ℂ) (k, l)) = ∑ l : Fin 5, (1 : ℂ) from
        Finset.sum_congr rfl (fun l _ => congrFun hb l)] at h1
    norm_num at h1

theorem col_zero (A0 B0 D0 a0 b0 A1 B1 D1 a1 b1 D2 : ℂ) (hA0 : A0 ≠ 0)
    (h01 : A0 + B0 = 0) (h02 : A0 * B0 - D0 = 0) (hq0 : (A0 - a0) * (B0 - b0) - (D0 - a0 * b0) = 0)
    (hA1 : A1 = 0) (h11 : A1 + B1 = 0) (h12 : A1 * B1 - D1 = 0)
    (hq1 : (A1 - a1) * (B1 - b1) - (D1 - a1 * b1) = 0)
    (h22 : (A0 + A1) * (B0 + B1) - D2 = 0)
    (hq2 : ((A0 + A1) - (a0 + a1)) * ((B0 + B1) - (b0 + b1)) - (D2 - (a0 + a1) * (b0 + b1)) = 0) :
    a1 = 0 ∧ b1 = 0 := by
  have hB1 : B1 = 0 := by linear_combination h11 - hA1
  have hD1 : D1 = 0 := by linear_combination -h12 + B1 * hA1
  have hB0 : B0 = -A0 := by linear_combination h01
  have hab : a1 * b1 = 0 := by
    have := hq1
    rw [hA1, hB1, hD1] at this
    linear_combination this / 2
  have hP : (2 * a0 - A0) * (2 * b0 + A0) = -A0 ^ 2 := by
    rw [hB0] at hq0 h02
    linear_combination 2 * hq0 - 2 * h02
  have hbil : a1 * (A0 + 2 * b0) + b1 * (2 * a0 - A0) = 0 := by
    rw [hA1, hB1, hB0] at hq2 h22
    rw [hB0] at hq0 h02
    linear_combination hq2 - hq0 - h22 + h02 - 2 * hab
  have hA2 : A0 ^ 2 ≠ 0 := pow_ne_zero 2 hA0
  have hn1 : 2 * a0 - A0 ≠ 0 := by
    intro h; rw [h, zero_mul] at hP; exact hA2 (by linear_combination hP)
  have hn2 : A0 + 2 * b0 ≠ 0 := by
    intro h; apply hA2; linear_combination hP - (2 * a0 - A0) * h
  rcases mul_eq_zero.1 hab with h | h
  · refine ⟨h, ?_⟩
    rw [h, zero_mul, zero_add] at hbil
    exact (mul_eq_zero.1 hbil).resolve_right hn1
  · refine ⟨?_, h⟩
    rw [h, zero_mul, add_zero] at hbil
    exact (mul_eq_zero.1 hbil).resolve_right hn2

theorem rs_add (x y : Fin 3 × Fin 5 → ℂ) (j : Fin 3) : rs (x + y) j = rs x j + rs y j := by
  simp [rs, Finset.sum_add_distrib]

theorem rs_sub (x y : Fin 3 × Fin 5 → ℂ) (j : Fin 3) : rs (x - y) j = rs x j - rs y j := by
  simp [rs, Finset.sum_sub_distrib]

theorem rs_smul' (c : ℂ) (x : Fin 3 × Fin 5 → ℂ) (j : Fin 3) : rs (c • x) j = c * rs x j := by
  simp [rs, Finset.mul_sum]

theorem lemma2n_A {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {K : Submodule ℂ (Fin 3 × Fin 5 → ℂ)}
    (hK : K ≤ Kr L i) (hQ : ∀ x ∈ K, ∀ l, Qf (fun m => x (j, m)) (fun m => x (k, m)) l = 0)
    (h2 : 2 ≤ finrank ℂ K) : ∀ x ∈ K, rs x j = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨x0, hx0, hA0⟩ := hcon
  have hx0ne : x0 ≠ 0 := by rintro rfl; exact hA0 (by simp [rs])
  have hspan : K ≤ Submodule.span ℂ {x0} := by
    intro x hx
    set x' := x - (rs x j / rs x0 j) • x0 with hx'
    have hx'K : x' ∈ K := K.sub_mem hx (K.smul_mem _ hx0)
    have hA1 : rs x' j = 0 := by
      rw [hx', rs_sub, rs_smul', div_mul_cancel₀ _ hA0, sub_self]
    have hsK : x0 + x' ∈ K := K.add_mem hx0 hx'K
    have hzero : x' = 0 := by
      funext ⟨p, l⟩
      have m0 := mem_Kr.1 (hK hx0)
      have m1 := mem_Kr.1 (hK hx'K)
      have m2 := mem_Kr.1 (hK hsK)
      obtain ⟨e01, e02⟩ := e12_K he hij hik hjk m0.1 m0.2
      obtain ⟨e11, e12⟩ := e12_K he hij hik hjk m1.1 m1.2
      obtain ⟨e21, e22⟩ := e12_K he hij hik hjk m2.1 m2.2
      have q0 := hQ x0 hx0 l
      have q1 := hQ x' hx'K l
      have q2 := hQ _ hsK l
      rw [Qf_eq] at q0 q1 q2
      rw [rs_add, rs_add] at e21 e22 q2
      simp only [Pi.add_apply] at q2
      obtain ⟨ha, hb⟩ := col_zero _ _ _ _ _ _ _ _ _ _ _ hA0 e01 e02 q0 hA1 e11 e12 q1 e22 q2
      simp only [Pi.zero_apply]
      rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      fin_cases p <;> first | exact m1.2 l | exact ha | exact hb
    rw [Submodule.mem_span_singleton]
    refine ⟨rs x j / rs x0 j, ?_⟩
    have : x = (rs x j / rs x0 j) • x0 + x' := by rw [hx']; abel
    rw [hzero, add_zero] at this
    exact this.symm
  have := Submodule.finrank_mono hspan
  rw [finrank_span_singleton hx0ne] at this
  omega

theorem lemma2n {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {K : Submodule ℂ (Fin 3 × Fin 5 → ℂ)}
    (hK : K ≤ Kr L i) (hQ : ∀ x ∈ K, ∀ l, Qf (fun m => x (j, m)) (fun m => x (k, m)) l = 0)
    (h2 : 2 ≤ finrank ℂ K) :
    (∀ x ∈ K, rs x j = 0 ∧ rs x k = 0) ∧ (∀ x ∈ K, ∀ l, x (j, l) * x (k, l) = 0) ∧
      ∀ l, (∀ x ∈ K, x (j, l) = 0) ∨ (∀ x ∈ K, x (k, l) = 0) := by
  have hA := lemma2n_A he hij hik hjk hK hQ h2
  have hAB : ∀ x ∈ K, rs x j = 0 ∧ rs x k = 0 := by
    intro x hx
    have m := mem_Kr.1 (hK hx)
    obtain ⟨e1', -⟩ := e12_K he hij hik hjk m.1 m.2
    have := hA x hx
    exact ⟨this, by linear_combination e1' - this⟩
  have hprod : ∀ x ∈ K, ∀ l, x (j, l) * x (k, l) = 0 := by
    intro x hx l
    have m := mem_Kr.1 (hK hx)
    obtain ⟨-, e2'⟩ := e12_K he hij hik hjk m.1 m.2
    have q := hQ x hx l
    rw [Qf_eq, (hAB x hx).1, (hAB x hx).2] at q
    rw [(hAB x hx).1, (hAB x hx).2] at e2'
    linear_combination q / 2 - e2' / 2
  refine ⟨hAB, hprod, ?_⟩
  intro l
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨x, hx, hxj⟩, ⟨y, hy, hyk⟩⟩ := hcon
  have p1 := hprod x hx l
  have p2 := hprod y hy l
  have p3 := hprod (x + y) (K.add_mem hx hy) l
  simp only [Pi.add_apply] at p3
  have hxk : x (k, l) = 0 := (mul_eq_zero.1 p1).resolve_left hxj
  have hyj : y (j, l) = 0 := (mul_eq_zero.1 p2).resolve_right hyk
  rw [hxk, hyj, zero_add, add_zero] at p3
  exact mul_ne_zero hxj hyk p3

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444 Finset Module

abbrev Ur (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) (i : Fin 3) : Submodule ℂ (Fin 5 → ℂ) :=
  L.map (rowMap i)

theorem rho_add_k (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) (i : Fin 3) :
    finrank ℂ (Ur L i) + finrank ℂ (Kr L i) = finrank ℂ L := by
  let f := rowMap i ∘ₗ L.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hr : LinearMap.range f = Ur L i := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hk : finrank ℂ (LinearMap.ker f) = finrank ℂ (Kr L i) := by
    have heq := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective L.subtype L.injective_subtype (LinearMap.ker f))
    have hm : (LinearMap.ker f).map L.subtype = Kr L i := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply, Kr,
        Submodule.mem_inf]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
      · rintro ⟨hx, hx0⟩; exact ⟨⟨x, hx⟩, hx0, rfl⟩
    rw [heq, hm]
  rw [hr, hk] at hrn
  exact hrn

theorem perp_rho4 (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ))
    (hL : ∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60) (i : Fin 3)
    (h4 : finrank ℂ (Ur L i) = 4) (q : Fin 5 → ℂ)
    (hU : ∀ u ∈ Ur L i, ∑ l, u l * q l = 0) (h1 : ∑ l, q l = 0) : q = 0 := by
  set one : Fin 5 → ℂ := fun _ => 1
  have hone : one ≠ 0 := by intro h; have := congrFun h 0; simp [one] at this
  have hnot : one ∉ Ur L i := by
    rintro ⟨t, ht, hti⟩
    exact no_row_one L hL t ht i (fun j => congrFun hti j)
  have hdisj : Ur L i ⊓ Submodule.span ℂ {one} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hone).2 hnot)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Ur L i) (Submodule.span ℂ {one})
  rw [hdisj, finrank_bot, finrank_span_singleton hone, h4] at hsum
  have htop : Ur L i ⊔ Submodule.span ℂ {one} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simp only [Module.finrank_fin_fun]
    omega
  let φ : (Fin 5 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w => ∑ l, w l * q l
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.mul_sum, mul_assoc] }
  have hker : Ur L i ⊔ Submodule.span ℂ {one} ≤ LinearMap.ker φ := by
    apply sup_le
    · intro u hu; exact hU u hu
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      show ∑ l, one l * q l = 0
      simp only [one, one_mul]; exact h1
  rw [htop] at hker
  funext l
  have := hker (Submodule.mem_top (x := fun m => if m = l then (1 : ℂ) else 0))
  rw [LinearMap.mem_ker] at this
  change ∑ m, (if m = l then (1 : ℂ) else 0) * q m = 0 at this
  simpa [ite_mul] using this

theorem Q_zero_rho4 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk2 : finrank ℂ (Kr L i) = 2) :
    ∀ x ∈ Kr L i, ∀ l, Qf (fun m => x (j, m)) (fun m => x (k, m)) l = 0 := by
  intro x hx
  have hL := (hyp_iff L).2 he
  have h4 : finrank ℂ (Ur L i) = 4 := by have := rho_add_k L i; omega
  obtain ⟨hxL, hx0⟩ := mem_Kr.1 hx
  have hq := perp_rho4 L hL i h4 (fun l => Qf (fun m => x (j, m)) (fun m => x (k, m)) l)
    (by
      rintro u ⟨v, hv, rfl⟩
      exact T5 he hij hik hjk hxL hx0 hv)
    (T5_one he hij hik hjk hxL hx0)
  intro l
  exact congrFun hq l

def singleMap (i : Fin 3) : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 3 × Fin 5 → ℂ) where
  toFun z := single i z
  map_add' a b := by funext p; simp only [single, Pi.add_apply]; split_ifs <;> simp
  map_smul' c a := by funext p; simp only [single, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

abbrev Sr (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) (i : Fin 3) : Submodule ℂ (Fin 5 → ℂ) :=
  L.comap (singleMap i)

theorem Sr_ne_bot_of {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Fin 3 × Fin 5 → ℂ} (hx : x ∈ L) (hne : x ≠ 0)
    (hi : ∀ l, x (i, l) = 0) (hk : ∀ l, x (k, l) = 0) : Sr L j ≠ ⊥ := by
  have hxs : single j (fun l => x (j, l)) = x := by
    funext ⟨p, l⟩
    by_cases hp : p = j
    · subst hp; simp [single]
    · rw [single_ne hp]
      rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      fin_cases p <;> first | exact absurd rfl hp | exact (hi l).symm | exact (hk l).symm
  intro hbot
  have hmem : (fun l => x (j, l)) ∈ Sr L j := by
    show singleMap j (fun l => x (j, l)) ∈ L
    show single j (fun l => x (j, l)) ∈ L
    rw [hxs]; exact hx
  rw [hbot, Submodule.mem_bot] at hmem
  apply hne
  rw [← hxs, hmem]
  funext p; simp [single]

theorem comb_two : ∀ f : Fin 5 → Bool, (∃ a b, ∀ l, l ≠ a → l ≠ b → f l = true) ∨
    (∃ a b, ∀ l, l ≠ a → l ≠ b → f l = false) := by
  decide

theorem kill_row {K : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (h2 : 2 ≤ finrank ℂ K) (k : Fin 3)
    (hs : ∀ x ∈ K, rs x k = 0) (a b : Fin 5) (hab : ∀ x ∈ K, ∀ l, l ≠ a → l ≠ b → x (k, l) = 0) :
    ∃ x ∈ K, x ≠ 0 ∧ ∀ l, x (k, l) = 0 := by
  let ψ : K →ₗ[ℂ] ℂ :=
    { toFun := fun x => (x : Fin 3 × Fin 5 → ℂ) (k, a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hr : finrank ℂ (LinearMap.range ψ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range ψ)
    simpa using this
  have hker : 0 < finrank ℂ (LinearMap.ker ψ) := by omega
  have hne : LinearMap.ker ψ ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hker; omega
  obtain ⟨⟨x, hxK⟩, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxa : x (k, a) = 0 := hxker
  refine ⟨x, hxK, fun h => hx0 (Subtype.ext h), ?_⟩
  intro l
  by_cases hla : l = a
  · rw [hla]; exact hxa
  by_cases hlb : l = b
  · subst hlb
    have hsum := hs x hxK
    simp only [rs] at hsum
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)] at hsum
    · exact hsum
    · intro m _ hm
      by_cases hma : m = a
      · rw [hma]; exact hxa
      · exact hab x hxK m hma hm
  · exact hab x hxK l hla hlb

theorem lemma31 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk2 : finrank ℂ (Kr L i) = 2) :
    Sr L j ≠ ⊥ ∨ Sr L k ≠ ⊥ := by
  have hQ := Q_zero_rho4 he hdim hij hik hjk hk2
  obtain ⟨hAB, -, hcol⟩ := lemma2n he hij hik hjk le_rfl hQ hk2.ge
  classical
  rcases comb_two (fun l => decide (∀ x ∈ Kr L i, x (j, l) = 0)) with ⟨a, b, hf⟩ | ⟨a, b, hf⟩
  ·
    obtain ⟨x, hxK, hx0, hxj⟩ := kill_row hk2.ge j (fun x hx => (hAB x hx).1) a b
      (fun x hx l hla hlb => by
        have := hf l hla hlb
        simp only [decide_eq_true_eq] at this
        exact this x hx)
    right
    exact Sr_ne_bot_of hik hij (Ne.symm hjk) (mem_Kr.1 hxK).1 hx0 (mem_Kr.1 hxK).2 hxj
  · obtain ⟨x, hxK, hx0, hxk⟩ := kill_row hk2.ge k (fun x hx => (hAB x hx).2) a b
      (fun x hx l hla hlb => by
        have := hf l hla hlb
        simp only [decide_eq_false_iff_not] at this
        exact ((hcol l).resolve_left this) x hx)
    left
    exact Sr_ne_bot_of hij hik hjk (mem_Kr.1 hxK).1 hx0 (mem_Kr.1 hxK).2 hxk

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main Finset Module

theorem singleMap_apply (i : Fin 3) (z : Fin 5 → ℂ) : singleMap i z = single i z := rfl

theorem singleMap_injective (i : Fin 3) : Function.Injective (singleMap i) := by
  intro a b h
  funext l
  have := congrFun h (i, l)
  simpa [singleMap, single] using this

theorem KK_eq {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Kr L j ⊓ Kr L k = (Sr L i).map (singleMap i) := by
  ext x
  rw [Submodule.mem_inf, mem_Kr, mem_Kr, Submodule.mem_map]
  constructor
  · rintro ⟨⟨hx, hj⟩, -, hk⟩
    refine ⟨fun l => x (i, l), ?_, ?_⟩
    · have : singleMap i (fun l => x (i, l)) = x := by
        funext ⟨p, l⟩
        by_cases hp : p = i
        · subst hp; simp [singleMap, single]
        · rw [singleMap_apply, single_ne hp]
          rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          fin_cases p <;> first | exact absurd rfl hp | exact (hj l).symm | exact (hk l).symm
      show singleMap i (fun l => x (i, l)) ∈ L
      rw [this]; exact hx
    · funext ⟨p, l⟩
      by_cases hp : p = i
      · subst hp; simp [singleMap, single]
      · rw [singleMap_apply, single_ne hp]
        rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        fin_cases p <;> first | exact absurd rfl hp | exact (hj l).symm | exact (hk l).symm
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨hz, fun l => single_ne (Ne.symm hij) z l⟩, hz, fun l => single_ne (Ne.symm hik) z l⟩

theorem finrank_KK {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank ℂ (Kr L j ⊓ Kr L k : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = finrank ℂ (Sr L i) := by
  rw [KK_eq hij hik hjk]
  exact (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ (singleMap_injective i) (Sr L i))).symm

theorem k_range {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (i : Fin 3) : 2 ≤ finrank ℂ (Kr L i) ∧ finrank ℂ (Kr L i) ≤ 4 := by
  constructor
  · have := k_ge L ((hyp_iff L).2 he) i
    simp only [Kr] at *
    omega
  · fin_cases i
    · exact k_le4 he (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    · exact k_le4 he (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
    · exact k_le4 he (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)

theorem single_of_KK {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h7 : 7 ≤ finrank ℂ (Kr L j) + finrank ℂ (Kr L k)) : Sr L i ≠ ⊥ := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Kr L j) (Kr L k)
  have hle : finrank ℂ (Kr L j ⊔ Kr L k : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) ≤ 6 := by
    rw [← hdim]
    exact Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  rw [finrank_KK hij hik hjk] at hsum
  intro hb
  rw [hb, finrank_bot] at hsum
  omega

theorem branch_split {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6) :
    (∃ r, Sr L r ≠ ⊥) ∨ (∀ i, finrank ℂ (Kr L i) = 3) := by
  have r0 := k_range he hdim 0
  have r1 := k_range he hdim 1
  have r2 := k_range he hdim 2
  by_cases h0 : finrank ℂ (Kr L 0) = 2
  · rcases lemma31 he hdim (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) h0
      with h | h
    · exact Or.inl ⟨1, h⟩
    · exact Or.inl ⟨2, h⟩
  by_cases h1 : finrank ℂ (Kr L 1) = 2
  · rcases lemma31 he hdim (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) h1
      with h | h
    · exact Or.inl ⟨0, h⟩
    · exact Or.inl ⟨2, h⟩
  by_cases h2 : finrank ℂ (Kr L 2) = 2
  · rcases lemma31 he hdim (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) h2
      with h | h
    · exact Or.inl ⟨0, h⟩
    · exact Or.inl ⟨1, h⟩
  by_cases h01 : 7 ≤ finrank ℂ (Kr L 0) + finrank ℂ (Kr L 1)
  · exact Or.inl ⟨2, single_of_KK hdim (i := 2) (j := 0) (k := 1) (by decide) (by decide)
      (by decide) h01⟩
  by_cases h02 : 7 ≤ finrank ℂ (Kr L 0) + finrank ℂ (Kr L 2)
  · exact Or.inl ⟨1, single_of_KK hdim (i := 1) (j := 0) (k := 2) (by decide) (by decide)
      (by decide) h02⟩
  right
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem two_supp (z : Fin 5 → ℂ) (hz : z ≠ 0) (hs : ∑ l, z l = 0) :
    ∃ a b, a ≠ b ∧ z a ≠ 0 ∧ z b ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, z a ≠ 0 := by
    by_contra h; push_neg at h; exact hz (funext h)
  by_contra hcon
  push_neg at hcon
  apply ha
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)] at hs
  · exact hs
  · intro b _ hb
    by_contra hb0
    exact hb0 (hcon a b (Ne.symm hb) ha)

theorem ne_of_disj {u w : Fin 5 → ℂ} (hd : ∀ l, u l = 0 ∨ w l = 0) {a b : Fin 5} (ha : u a ≠ 0)
    (hb : w b ≠ 0) : a ≠ b := by
  rintro rfl
  rcases hd a with h | h
  · exact ha h
  · exact hb h

theorem three_disjoint (z0 z1 z2 : Fin 5 → ℂ) (n0 : z0 ≠ 0) (n1 : z1 ≠ 0) (n2 : z2 ≠ 0)
    (s0 : ∑ l, z0 l = 0) (s1 : ∑ l, z1 l = 0) (s2 : ∑ l, z2 l = 0)
    (d01 : ∀ l, z0 l = 0 ∨ z1 l = 0) (d02 : ∀ l, z0 l = 0 ∨ z2 l = 0)
    (d12 : ∀ l, z1 l = 0 ∨ z2 l = 0) : False := by
  obtain ⟨a0, b0, hab0, ha0, hb0⟩ := two_supp z0 n0 s0
  obtain ⟨a1, b1, hab1, ha1, hb1⟩ := two_supp z1 n1 s1
  obtain ⟨a2, b2, hab2, ha2, hb2⟩ := two_supp z2 n2 s2
  have x1 := ne_of_disj d01 ha0 ha1
  have x2 := ne_of_disj d01 ha0 hb1
  have x3 := ne_of_disj d01 hb0 ha1
  have x4 := ne_of_disj d01 hb0 hb1
  have x5 := ne_of_disj d02 ha0 ha2
  have x6 := ne_of_disj d02 ha0 hb2
  have x7 := ne_of_disj d02 hb0 ha2
  have x8 := ne_of_disj d02 hb0 hb2
  have x9 := ne_of_disj d12 ha1 ha2
  have x10 := ne_of_disj d12 ha1 hb2
  have x11 := ne_of_disj d12 hb1 ha2
  have x12 := ne_of_disj d12 hb1 hb2
  let f : Fin 6 → Fin 5 := ![a0, b0, a1, b1, a2, b2]
  have hf : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢ <;> first
      | exact absurd hxy ‹_› | exact absurd hxy.symm ‹_› | skip
    all_goals first
      | exact absurd hxy hab0 | exact absurd hxy.symm hab0 | exact absurd hxy hab1
      | exact absurd hxy.symm hab1 | exact absurd hxy hab2 | exact absurd hxy.symm hab2
      | exact absurd hxy x1 | exact absurd hxy.symm x1 | exact absurd hxy x2
      | exact absurd hxy.symm x2 | exact absurd hxy x3 | exact absurd hxy.symm x3
      | exact absurd hxy x4 | exact absurd hxy.symm x4 | exact absurd hxy x5
      | exact absurd hxy.symm x5 | exact absurd hxy x6 | exact absurd hxy.symm x6
      | exact absurd hxy x7 | exact absurd hxy.symm x7 | exact absurd hxy x8
      | exact absurd hxy.symm x8 | exact absurd hxy x9 | exact absurd hxy.symm x9
      | exact absurd hxy x10 | exact absurd hxy.symm x10 | exact absurd hxy x11
      | exact absurd hxy.symm x11 | exact absurd hxy x12 | exact absurd hxy.symm x12
  have := Fintype.card_le_of_injective f hf
  simp at this

theorem disj_rho4 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk2 : finrank ℂ (Kr L i) = 2)
    {zj zk : Fin 5 → ℂ} (hzj : zj ∈ Sr L j) (hzk : zk ∈ Sr L k) :
    ∀ l, zj l = 0 ∨ zk l = 0 := by
  have hQ := Q_zero_rho4 he hdim hij hik hjk hk2
  obtain ⟨-, -, hcol⟩ := lemma2n he hij hik hjk le_rfl hQ hk2.ge
  have mj : single j zj ∈ Kr L i := mem_Kr.2 ⟨hzj, fun l => single_ne hij zj l⟩
  have mk : single k zk ∈ Kr L i := mem_Kr.2 ⟨hzk, fun l => single_ne hik zk l⟩
  intro l
  rcases hcol l with h | h
  · left; have := h _ mj; rwa [single_same] at this
  · right; have := h _ mk; rwa [single_same] at this

theorem Sr_sum {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {r : Fin 3} {z : Fin 5 → ℂ}
    (hz : z ∈ Sr L r) : ∑ l, z l = 0 := by
  rcases (by decide : ∀ r : Fin 3, ∃ p q, r ≠ p ∧ r ≠ q ∧ p ≠ q) r with ⟨p, q, h1, h2, h3⟩
  exact (SR he h1 h2 h3 hz (L.zero_mem)).1

theorem corD {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (hk : ∀ i, finrank ℂ (Kr L i) = 2) (hs : ∀ i, Sr L i ≠ ⊥) : False := by
  obtain ⟨z0, hz0, n0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hs 0)
  obtain ⟨z1, hz1, n1⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hs 1)
  obtain ⟨z2, hz2, n2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hs 2)
  exact three_disjoint z0 z1 z2 n0 n1 n2 (Sr_sum he hz0) (Sr_sum he hz1) (Sr_sum he hz2)
    (disj_rho4 he hdim (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) (hk 2) hz0 hz1)
    (disj_rho4 he hdim (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) (hk 1) hz0 hz2)
    (disj_rho4 he hdim (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (hk 0) hz1 hz2)

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main Finset Module

noncomputable def sig (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) : ℕ :=
  finrank ℂ (Kr L 0 ⊔ Kr L 1 ⊔ Kr L 2 : Submodule ℂ (Fin 3 × Fin 5 → ℂ))

theorem sig_eq {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank ℂ (Kr L i ⊔ (Kr L j ⊔ Kr L k) : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = sig L := by
  unfold sig
  rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  congr 2 <;> ac_rfl

theorem KKK_bot {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (Kr L i ⊓ Kr L k ⊓ (Kr L i ⊓ Kr L j) : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  simp only [Submodule.mem_inf] at hx
  obtain ⟨⟨hi, hk⟩, -, hj⟩ := hx
  have hi' := (mem_Kr.1 hi).2
  have hj' := (mem_Kr.1 hj).2
  have hk' := (mem_Kr.1 hk).2
  rw [Submodule.mem_bot]
  funext ⟨p, l⟩
  rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  fin_cases p <;> first | exact hi' l | exact hj' l | exact hk' l

theorem sandwich (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank ℂ (Sr L j) + finrank ℂ (Sr L k) + finrank ℂ (Sr L i) + sig L
        ≤ finrank ℂ (Kr L i) + finrank ℂ (Kr L j) + finrank ℂ (Kr L k) ∧
      finrank ℂ (Kr L j) + finrank ℂ (Kr L k) ≤ finrank ℂ (Sr L i) + sig L := by

  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Kr L j) (Kr L k)
  rw [finrank_KK hij hik hjk] at h1

  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Kr L i) (Kr L j ⊔ Kr L k)
  rw [sig_eq hij hik hjk] at h2

  have hX : finrank ℂ (Kr L i ⊓ Kr L k : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = finrank ℂ (Sr L j) :=
    finrank_KK (Ne.symm hij) hjk hik
  have hY : finrank ℂ (Kr L i ⊓ Kr L j : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = finrank ℂ (Sr L k) :=
    finrank_KK (Ne.symm hik) (Ne.symm hjk) hij
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (Kr L i ⊓ Kr L k) (Kr L i ⊓ Kr L j)
  rw [KKK_bot hij hik hjk, finrank_bot, hX, hY] at h3
  have hle : (Kr L i ⊓ Kr L k ⊔ Kr L i ⊓ Kr L j : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) ≤
      (Kr L i ⊓ (Kr L j ⊔ Kr L k) : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) := by
    apply sup_le
    · exact le_inf inf_le_left (inf_le_right.trans le_sup_right)
    · exact le_inf inf_le_left (inf_le_right.trans le_sup_left)
  have h4 := Submodule.finrank_mono hle
  have h5 : finrank ℂ (Kr L i ⊓ (Kr L j ⊔ Kr L k) : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) ≤ finrank ℂ (Kr L i) := Submodule.finrank_mono inf_le_left
  constructor <;> omega

theorem sig_le (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) : sig L ≤ finrank ℂ L := by
  unfold sig
  exact Submodule.finrank_mono (sup_le (sup_le inf_le_left inf_le_left) inf_le_left)

theorem profile {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6) :
    (∀ i, 2 ≤ finrank ℂ (Kr L i) ∧ finrank ℂ (Kr L i) ≤ 4) ∧
    ¬ (∀ i, finrank ℂ (Kr L i) = 4) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → finrank ℂ (Kr L i) = 2 →
      1 ≤ finrank ℂ (Sr L j) + finrank ℂ (Sr L k)) ∧
    sig L ≤ 6 ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      finrank ℂ (Sr L j) + finrank ℂ (Sr L k) + finrank ℂ (Sr L i) + sig L
        ≤ finrank ℂ (Kr L i) + finrank ℂ (Kr L j) + finrank ℂ (Kr L k) ∧
      finrank ℂ (Kr L j) + finrank ℂ (Kr L k) ≤ finrank ℂ (Sr L i) + sig L) := by
  refine ⟨k_range he hdim, ?_, ?_, hdim ▸ sig_le L, fun i j k hij hik hjk => sandwich L hij hik hjk⟩
  · intro h4
    apply case_k444 L ((hyp_iff L).2 he) hdim
    intro i
    exact (h4 i).ge
  · intro i j k hij hik hjk hk2
    rcases lemma31 he hdim hij hik hjk hk2 with h | h
    · have : finrank ℂ (Sr L j) ≠ 0 := fun h0 => h (Submodule.finrank_eq_zero.1 h0)
      omega
    · have : finrank ℂ (Sr L k) ≠ 0 := fun h0 => h (Submodule.finrank_eq_zero.1 h0)
      omega

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main Finset Module

theorem perp_finrank {m : ℕ} (vs : Fin m → (Fin 5 → ℂ)) (hli : LinearIndependent ℂ vs) :
    finrank ℂ (LinearMap.ker (Matrix.of vs).mulVecLin) + m = 5 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.of vs).mulVecLin
  have hrow : LinearIndependent ℂ (Matrix.of vs).row := hli
  have hr : (Matrix.of vs).rank = m := by rw [hrow.rank_matrix]; simp
  rw [← Matrix.rank, hr] at h
  simp at h
  omega

theorem cons_one_indep {m : ℕ} (z : Fin m → (Fin 5 → ℂ)) (hz : LinearIndependent ℂ z)
    (hs : ∀ r, ∑ l, z r l = 0) :
    LinearIndependent ℂ (Fin.cons (fun _ => (1 : ℂ)) z : Fin (m + 1) → (Fin 5 → ℂ)) := by
  apply hz.finCons
  intro h1
  let sumMap : (Fin 5 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w => ∑ l, w l
      map_add' := fun a b => by simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.mul_sum] }
  have hle : Submodule.span ℂ (Set.range z) ≤ LinearMap.ker sumMap := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact hs r
  have := hle h1
  rw [LinearMap.mem_ker] at this
  change ∑ l : Fin 5, (1 : ℂ) = 0 at this
  norm_num at this

theorem Sr_le_Ur (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) (i : Fin 3) : Sr L i ≤ Ur L i := by
  intro z hz
  refine ⟨single i z, hz, ?_⟩
  funext l
  simp [rowMap, single]

theorem s_le2_of_k2 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk2 : finrank ℂ (Kr L i) = 2) :
    finrank ℂ (Sr L i) ≤ 2 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := Sr L i) (n := 3)
    (by omega)
  have hg' : LinearIndependent ℂ ((Sr L i).subtype ∘ g) :=
    hg.map' (Sr L i).subtype (Submodule.ker_subtype _)
  set z : Fin 3 → (Fin 5 → ℂ) := (Sr L i).subtype ∘ g with hzdef
  have hzS : ∀ r, z r ∈ Sr L i := fun r => (g r).2
  have hzs : ∀ r, ∑ l, z r l = 0 := fun r => Sr_sum he (hzS r)
  have hli := cons_one_indep z hg' hzs
  have hker := perp_finrank _ hli
  have hQ := Q_zero_rho4 he hdim hij hik hjk hk2
  obtain ⟨-, -, hcol⟩ := lemma2n he hij hik hjk le_rfl hQ hk2.ge
  let sg : Kr L i →ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun v => fun l => (v : Fin 3 × Fin 5 → ℂ) (j, l) + (v : Fin 3 × Fin 5 → ℂ) (k, l)
      map_add' := fun a b => by funext l; simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c a => by
        funext l; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hinj : Function.Injective sg := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    have hv0 := (mem_Kr.1 v.2).2
    funext ⟨p, l⟩
    have hl := congrFun hv l
    change (v : Fin 3 × Fin 5 → ℂ) (j, l) + (v : Fin 3 × Fin 5 → ℂ) (k, l) = 0 at hl
    have hjk0 : (v : Fin 3 × Fin 5 → ℂ) (j, l) = 0 ∧ (v : Fin 3 × Fin 5 → ℂ) (k, l) = 0 := by
      rcases hcol l with h | h
      · have := h _ v.2; exact ⟨this, by rw [this, zero_add] at hl; exact hl⟩
      · have := h _ v.2; exact ⟨by rw [this, add_zero] at hl; exact hl, this⟩
    simp only [Submodule.coe_zero, Pi.zero_apply]
    rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    fin_cases p <;> first | exact hv0 l | exact hjk0.1 | exact hjk0.2
  have hrange : LinearMap.range sg ≤ LinearMap.ker (Matrix.of (Fin.cons (fun _ => (1 : ℂ)) z :
      Fin 4 → (Fin 5 → ℂ))).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hvL := (mem_Kr.1 v.2).1
    have hv0 := (mem_Kr.1 v.2).2
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cons_zero, one_mul, Pi.zero_apply]
      have := (e12_K he hij hik hjk hvL hv0).1
      simp only [rs] at this
      change ∑ l, ((v : Fin 3 × Fin 5 → ℂ) (j, l) + (v : Fin 3 × Fin 5 → ℂ) (k, l)) = 0
      rw [Finset.sum_add_distrib]; exact this
    · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cons_succ, Pi.zero_apply]
      exact (SR he hij hik hjk (hzS r) hvL).2.1
  have h1 := Submodule.finrank_mono hrange
  rw [LinearMap.finrank_range_of_inj hinj, hk2] at h1
  omega

theorem lemmaB_half {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank ℂ (Sr L i) ≤ 3 ∧ (finrank ℂ (Sr L i) = 3 → finrank ℂ (Kr L i) = 3) := by
  have hr := rho_add_k L i
  have hm := Submodule.finrank_mono (Sr_le_Ur L i)
  have hkr := k_range he hdim i
  have h2 : finrank ℂ (Kr L i) = 2 → finrank ℂ (Sr L i) ≤ 2 :=
    s_le2_of_k2 he hdim hij hik hjk
  constructor
  · by_contra h
    push_neg at h
    have : finrank ℂ (Kr L i) = 2 := by omega
    have := h2 this
    omega
  · intro h3
    by_contra hne
    have : finrank ℂ (Kr L i) = 2 := by omega
    have := h2 this
    omega

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main Finset Module

theorem le_one_of_mul (N : Submodule ℂ (Fin 5 → ℂ)) (γ : Fin 5 → ℂ)
    (h : ∀ a ∈ N, ∃ c : ℂ, a = c • γ) : finrank ℂ N ≤ 1 := by
  have hle : N ≤ Submodule.span ℂ {γ} := by
    intro a ha
    obtain ⟨c, rfl⟩ := h a ha
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have := Submodule.finrank_mono hle
  have h1 : finrank ℂ (Submodule.span ℂ ({γ} : Set (Fin 5 → ℂ))) ≤ 1 := by
    by_cases hγ : γ = 0
    · rw [hγ, Submodule.span_singleton_eq_bot.2 rfl, finrank_bot]; norm_num
    · rw [finrank_span_singleton hγ]
  omega

theorem prod_zero_on (N : Submodule ℂ (Fin 5 → ℂ)) (F G : (Fin 5 → ℂ) → ℂ)
    (hF : ∀ a b, F (a + b) = F a + F b) (hG : ∀ a b, G (a + b) = G a + G b)
    (h : ∀ a ∈ N, F a * G a = 0) : (∀ a ∈ N, F a = 0) ∨ (∀ a ∈ N, G a = 0) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨a, ha, hFa⟩, ⟨b, hb, hGb⟩⟩ := hcon
  have h1 := h a ha
  have h2 := h b hb
  have h3 := h (a + b) (N.add_mem ha hb)
  have hGa : G a = 0 := (mul_eq_zero.1 h1).resolve_left hFa
  have hFb : F b = 0 := (mul_eq_zero.1 h2).resolve_right hGb
  rw [hF, hG, hGa, hFb, zero_add, add_zero] at h3
  exact mul_ne_zero hFa hGb h3

theorem two_val (x y p q : ℂ) (hx : x * (1 - x) = 0) (hy : y * (1 - y) = 0) (hp : p ≠ 0)
    (h : p * (1 * (2 - 1)) = q * ((x + y) * (2 - (x + y)))) : p = q := by
  rcases mul_eq_zero.1 hx with hx | hx <;> rcases mul_eq_zero.1 hy with hy | hy
  · subst hx; subst hy; exfalso; apply hp; linear_combination h
  · subst hx
    have : y = 1 := by linear_combination -hy
    subst this; linear_combination h
  · have : x = 1 := by linear_combination -hx
    subst this; subst hy; linear_combination h
  · have h1 : x = 1 := by linear_combination -hx
    have h2 : y = 1 := by linear_combination -hy
    subst h1; subst h2; exfalso; apply hp; linear_combination h

theorem lemmaB_core (N : Submodule ℂ (Fin 5 → ℂ)) (h2 : 2 ≤ finrank ℂ N) (φ : Fin 5 → ℂ)
    (hφ : φ ≠ 0) (hφs : ∑ l, φ l = 0)
    (hrel : ∀ a ∈ N, ∀ l m, φ m * (a l * ((∑ n, a n) - a l)) = φ l * (a m * ((∑ n, a n) - a m))) :
    False := by
  obtain ⟨l0, hl0⟩ : ∃ l, φ l ≠ 0 := by
    by_contra h; push_neg at h; exact hφ (funext h)
  have sum_add : ∀ a b : Fin 5 → ℂ, ∑ n, (a + b) n = ∑ n, a n + ∑ n, b n := fun a b => by
    simp [Finset.sum_add_distrib]

  have hZ : ∀ l, φ l = 0 → (∀ a ∈ N, a l = 0) ∨ (∀ a ∈ N, (∑ n, a n) - a l = 0) := by
    intro l hl
    apply prod_zero_on N (fun a => a l) (fun a => (∑ n, a n) - a l)
      (fun a b => by simp) (fun a b => by rw [sum_add]; simp; ring)
    intro a ha
    have := hrel a ha l l0
    rw [hl, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hl0
  by_cases hA : ∀ a ∈ N, ∑ n, a n = 0
  ·
    have hc : ∀ m, ∃ c : ℂ, ∀ a ∈ N, a m = c * a l0 := by
      intro m
      by_cases hm : φ m = 0
      · refine ⟨0, fun a ha => ?_⟩
        rcases hZ m hm with h | h
        · rw [h a ha, zero_mul]
        · have := h a ha; rw [hA a ha, zero_sub, neg_eq_zero] at this; rw [this, zero_mul]
      · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (φ m / φ l0) (by norm_num : 0 < 2)
        rcases prod_zero_on N (fun a => a m - s * a l0) (fun a => a m + s * a l0)
          (fun a b => by simp; ring) (fun a b => by simp; ring) (fun a ha => by
            have := hrel a ha l0 m
            rw [hA a ha] at this
            have hs' : s ^ 2 * φ l0 = φ m := by rw [hs]; field_simp
            have h' : φ l0 * ((a m - s * a l0) * (a m + s * a l0)) = 0 := by
              linear_combination this - (a l0) ^ 2 * hs'
            exact (mul_eq_zero.1 h').resolve_left hl0) with h | h
        · exact ⟨s, fun a ha => by linear_combination h a ha⟩
        · exact ⟨-s, fun a ha => by linear_combination h a ha⟩
    choose c hc using hc
    have := le_one_of_mul N c (fun a ha => ⟨a l0, by funext m; rw [hc m a ha]; simp [mul_comm]⟩)
    omega
  push_neg at hA
  obtain ⟨a0, ha0, hA0⟩ := hA
  by_cases hS : ∃ l, φ l ≠ 0 ∧ ∃ a ∈ N, ∃ a' ∈ N, a l * (∑ n, a' n) - a' l * (∑ n, a n) ≠ 0
  ·
    obtain ⟨l, hl, a, ha, a', ha', hD⟩ := hS
    set D := a l * (∑ n, a' n) - a' l * (∑ n, a n) with hDdef
    set u : Fin 5 → ℂ := D⁻¹ • (((∑ n, a' n) - a' l) • a - ((∑ n, a n) - a l) • a') with hu
    set w : Fin 5 → ℂ := D⁻¹ • (a l • a' - a' l • a) with hw
    have huN : u ∈ N := N.smul_mem _ (N.sub_mem (N.smul_mem _ ha) (N.smul_mem _ ha'))
    have hwN : w ∈ N := N.smul_mem _ (N.sub_mem (N.smul_mem _ ha') (N.smul_mem _ ha))
    have hsum2 : ∀ (c d e : ℂ) (x y : Fin 5 → ℂ),
        ∑ n, (c • (d • x - e • y)) n = c * (d * ∑ n, x n - e * ∑ n, y n) := fun c d e x y => by
      simp [Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
    have hul : u l = 1 := by
      simp only [hu, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [show ((∑ n, a' n) - a' l) * a l - ((∑ n, a n) - a l) * a' l = D by rw [hDdef]; ring]
      exact inv_mul_cancel₀ hD
    have huS : ∑ n, u n = 1 := by
      rw [hu, hsum2]
      rw [show ((∑ n, a' n) - a' l) * (∑ n, a n) - ((∑ n, a n) - a l) * (∑ n, a' n) = D by
        rw [hDdef]; ring]
      exact inv_mul_cancel₀ hD
    have hwl : w l = 0 := by
      simp only [hw, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hwS : ∑ n, w n = 1 := by
      rw [hw, hsum2]
      rw [show a l * (∑ n, a' n) - a' l * (∑ n, a n) = D by rw [hDdef]]
      exact inv_mul_cancel₀ hD
    have hconst : ∀ m, φ m ≠ 0 → φ m = φ l := by
      intro m hm
      have e1 := hrel u huN l m
      have e2 := hrel w hwN l m
      have e3 := hrel (u + w) (N.add_mem huN hwN) l m
      rw [hul, huS] at e1
      rw [hwl, hwS] at e2
      rw [sum_add, huS, hwS, Pi.add_apply, hul, hwl] at e3
      simp only [Pi.add_apply] at e3
      have x1 : u m * (1 - u m) = 0 := by
        have : φ l * (u m * (1 - u m)) = 0 := by linear_combination -e1
        exact (mul_eq_zero.1 this).resolve_left hl
      have x2 : w m * (1 - w m) = 0 := by
        have : φ l * (w m * (1 - w m)) = 0 := by linear_combination -e2
        exact (mul_eq_zero.1 this).resolve_left hl
      exact two_val (u m) (w m) (φ m) (φ l) x1 x2 hm (by linear_combination e3)
    have hφeq : ∀ m, φ m = φ l * (if φ m = 0 then 0 else 1) := by
      intro m
      by_cases hm : φ m = 0
      · simp [hm]
      · simp [hm, hconst m hm]
    have : ∑ m, φ m = φ l * ((Finset.univ.filter (fun m => φ m ≠ 0)).card : ℂ) := by
      rw [Finset.sum_congr rfl (fun m _ => hφeq m), ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hφs] at this
    have hcard : 0 < (Finset.univ.filter (fun m => φ m ≠ 0)).card :=
      Finset.card_pos.2 ⟨l, by simp [hl]⟩
    have : (((Finset.univ.filter (fun m => φ m ≠ 0)).card : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast hcard.ne'
    exact mul_ne_zero hl this (by linear_combination -‹(0 : ℂ) = _›)
  ·
    push_neg at hS
    have hc : ∀ m, ∃ c : ℂ, ∀ a ∈ N, a m = c * ∑ n, a n := by
      intro m
      by_cases hm : φ m = 0
      · rcases hZ m hm with h | h
        · exact ⟨0, fun a ha => by rw [h a ha, zero_mul]⟩
        · exact ⟨1, fun a ha => by linear_combination -(h a ha)⟩
      · refine ⟨a0 m / ∑ n, a0 n, fun a ha => ?_⟩
        have := hS m hm a ha a0 ha0
        field_simp
        linear_combination this
    choose c hc using hc
    have := le_one_of_mul N c (fun a ha => ⟨∑ n, a n, by funext m; rw [hc m a ha]; simp [mul_comm]⟩)
    omega

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main Finset Module

def sgMap (K : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) (j k : Fin 3) : K →ₗ[ℂ] (Fin 5 → ℂ) where
  toFun v := fun l => (v : Fin 3 × Fin 5 → ℂ) (j, l) + (v : Fin 3 × Fin 5 → ℂ) (k, l)
  map_add' a b := by funext l; simp only [Submodule.coe_add, Pi.add_apply]; ring
  map_smul' c a := by
    funext l; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem sg_Q_perp {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {m : ℕ} (z : Fin m → (Fin 5 → ℂ))
    (hzS : ∀ r, z r ∈ Sr L i) (v : Kr L i) :
    sgMap (Kr L i) j k v ∈ LinearMap.ker (Matrix.of (Fin.cons (fun _ => (1 : ℂ)) z :
      Fin (m + 1) → (Fin 5 → ℂ))).mulVecLin ∧
    (fun l => Qf (fun n => (v : Fin 3 × Fin 5 → ℂ) (j, n)) (fun n => (v : Fin 3 × Fin 5 → ℂ) (k, n)) l)
      ∈ LinearMap.ker (Matrix.of (Fin.cons (fun _ => (1 : ℂ)) z :
      Fin (m + 1) → (Fin 5 → ℂ))).mulVecLin := by
  have hvL := (mem_Kr.1 v.2).1
  have hv0 := (mem_Kr.1 v.2).2
  constructor
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cons_zero, one_mul, Pi.zero_apply]
      have := (e12_K he hij hik hjk hvL hv0).1
      simp only [rs] at this
      change ∑ l, ((v : Fin 3 × Fin 5 → ℂ) (j, l) + (v : Fin 3 × Fin 5 → ℂ) (k, l)) = 0
      rw [Finset.sum_add_distrib]; exact this
    · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cons_succ, Pi.zero_apply]
      exact (SR he hij hik hjk (hzS r) hvL).2.1
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cons_zero, one_mul, Pi.zero_apply]
      exact T5_one he hij hik hjk hvL hv0
    · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.cons_succ, Pi.zero_apply]
      have := T5 he hij hik hjk hvL hv0 (hzS r)
      simpa [singleMap_apply, single_same] using this

theorem lemmaB {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : finrank ℂ (Sr L i) ≤ 2 := by
  obtain ⟨h3, h33⟩ := lemmaB_half he hdim hij hik hjk
  by_contra hcon
  have hs3 : finrank ℂ (Sr L i) = 3 := by omega
  have hk3 := h33 hs3
  obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := Sr L i) (n := 3)
    (by omega)
  have hg' : LinearIndependent ℂ ((Sr L i).subtype ∘ g) :=
    hg.map' (Sr L i).subtype (Submodule.ker_subtype _)
  set z : Fin 3 → (Fin 5 → ℂ) := (Sr L i).subtype ∘ g with hzdef
  have hzS : ∀ r, z r ∈ Sr L i := fun r => (g r).2
  have hzs : ∀ r, ∑ l, z r l = 0 := fun r => Sr_sum he (hzS r)
  have hker := perp_finrank _ (cons_one_indep z hg' hzs)
  set KM := LinearMap.ker (Matrix.of (Fin.cons (fun _ => (1 : ℂ)) z :
      Fin 4 → (Fin 5 → ℂ))).mulVecLin with hKM
  have hKM1 : finrank ℂ KM = 1 := by omega

  have hrange : LinearMap.range (sgMap (Kr L i) j k) ≤ KM := by
    rintro _ ⟨v, rfl⟩; exact (sg_Q_perp he hij hik hjk z hzS v).1
  have hrn := LinearMap.finrank_range_add_finrank_ker (sgMap (Kr L i) j k)
  have hr1 := Submodule.finrank_mono hrange

  let NKa : Submodule ℂ (Fin 3 × Fin 5 → ℂ) :=
    (LinearMap.ker (sgMap (Kr L i) j k)).map (Kr L i).subtype
  have hNKa : finrank ℂ NKa = finrank ℂ (LinearMap.ker (sgMap (Kr L i) j k)) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Kr L i).injective_subtype _)).symm
  have hNK : 2 ≤ finrank ℂ NKa := by omega
  have memNKa : ∀ x ∈ NKa, x ∈ Kr L i ∧ ∀ l, x (k, l) = -x (j, l) := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨v.2, fun l => ?_⟩
    have := congrFun (LinearMap.mem_ker.1 hv) l
    change (v : Fin 3 × Fin 5 → ℂ) (j, l) + (v : Fin 3 × Fin 5 → ℂ) (k, l) = 0 at this
    show (v : Fin 3 × Fin 5 → ℂ) (k, l) = -(v : Fin 3 × Fin 5 → ℂ) (j, l)
    linear_combination this
  let f : NKa →ₗ[ℂ] (Fin 5 → ℂ) := rowMap j ∘ₗ NKa.subtype
  have hker0 : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hj0 : ∀ l, (v : Fin 3 × Fin 5 → ℂ) (j, l) = 0 := fun l => congrFun hv l
    obtain ⟨hvK, hkv⟩ := memNKa v v.2
    have hi0 := (mem_Kr.1 hvK).2
    apply Subtype.ext
    funext ⟨p, l⟩
    simp only [Submodule.coe_zero, Pi.zero_apply]
    rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    fin_cases p <;> first | exact hi0 l | exact hj0 l |
      (have hh := hkv l; rw [hj0 l, neg_zero] at hh; exact hh)
  have hN2 : 2 ≤ finrank ℂ (LinearMap.range f) := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [hker0, finrank_bot] at this
    omega

  obtain ⟨φ, hφK, hφ0⟩ : ∃ φ ∈ KM, φ ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro hb; rw [hb, finrank_bot] at hKM1; omega
  have hspan : ∀ q ∈ KM, ∃ β : ℂ, q = β • φ := by
    intro q hq
    have h1 := (finrank_eq_one_iff_of_ne_zero' (⟨φ, hφK⟩ : KM) (by
      intro h; exact hφ0 (congrArg Subtype.val h))).1 hKM1 ⟨q, hq⟩
    obtain ⟨β, hβ⟩ := h1
    exact ⟨β, (congrArg Subtype.val hβ).symm⟩
  have hφs : ∑ l, φ l = 0 := by
    have := congrFun (LinearMap.mem_ker.1 hφK) 0
    simpa [Matrix.mulVec, dotProduct] using this
  apply lemmaB_core (LinearMap.range f) hN2 φ hφ0 hφs
  rintro _ ⟨v, rfl⟩ l m
  obtain ⟨hvK, hkx⟩ := memNKa v v.2
  obtain ⟨β, hβ⟩ := hspan _ (sg_Q_perp he hij hik hjk z hzS ⟨v, hvK⟩).2
  have hq : ∀ n, Qf (fun n => (v : Fin 3 × Fin 5 → ℂ) (j, n))
      (fun n => (v : Fin 3 × Fin 5 → ℂ) (k, n)) n = β * φ n :=
    fun n => congrFun hβ n
  change φ m * ((v : Fin 3 × Fin 5 → ℂ) (j, l) * ((∑ n, (v : Fin 3 × Fin 5 → ℂ) (j, n))
      - (v : Fin 3 × Fin 5 → ℂ) (j, l))) = φ l * ((v : Fin 3 × Fin 5 → ℂ) (j, m) *
      ((∑ n, (v : Fin 3 × Fin 5 → ℂ) (j, n)) - (v : Fin 3 × Fin 5 → ℂ) (j, m)))
  have hxL := (mem_Kr.1 hvK).1
  have hx0 := (mem_Kr.1 hvK).2
  have he2 := (e12_K he hij hik hjk hxL hx0).2
  generalize (v : Fin 3 × Fin 5 → ℂ) = x at hq hkx he2 ⊢
  have hrk : rs x k = -rs x j := by
    simp only [rs]; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun n _ => hkx n)
  have hdot : dot x j k = -∑ n, x (j, n) ^ 2 := by
    simp only [dot]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun n _ => by rw [hkx n]; ring)
  have hQn : ∀ n, β * φ n = 2 * (x (j, n) * ((∑ n', x (j, n')) - x (j, n))) := by
    intro n
    rw [← hq n, Qf_eq, hrk, hdot, hkx n]
    rw [hrk, hdot] at he2
    simp only [rs] at he2 ⊢
    linear_combination he2
  have e1 := hQn l
  have e2 := hQn m
  linear_combination (φ l * e2 - φ m * e1) / 2

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction Module

theorem s_le2 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (i : Fin 3) : finrank ℂ (Sr L i) ≤ 2 := by
  fin_cases i
  · exact lemmaB he hdim (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  · exact lemmaB he hdim (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
  · exact lemmaB he hdim (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)

theorem profile_full {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6) :
    (∀ i, finrank ℂ (Sr L i) ≤ 2) ∧
    (∀ i, 2 ≤ finrank ℂ (Kr L i) ∧ finrank ℂ (Kr L i) ≤ 4) ∧
    ¬ (∀ i, finrank ℂ (Kr L i) = 4) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → finrank ℂ (Kr L i) = 2 →
      1 ≤ finrank ℂ (Sr L j) + finrank ℂ (Sr L k)) ∧
    sig L ≤ 6 ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      finrank ℂ (Sr L j) + finrank ℂ (Sr L k) + finrank ℂ (Sr L i) + sig L
        ≤ finrank ℂ (Kr L i) + finrank ℂ (Kr L j) + finrank ℂ (Kr L k) ∧
      finrank ℂ (Kr L j) + finrank ℂ (Kr L k) ≤ finrank ℂ (Sr L i) + sig L) :=
  ⟨s_le2 he hdim, profile he hdim⟩

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main Finset Module

theorem lemmaH (W : Submodule ℂ (Fin 5 → ℂ)) (hW : ∀ w ∈ W, ∑ l, w l = 0) {r : Fin 5 → ℂ}
    (hrW : r ∈ W) (hr : ∀ w ∈ W, (fun l => r l * w l) ∈ W) : r = 0 := by
  by_contra hne
  obtain ⟨l0, hl0⟩ : ∃ l, r l ≠ 0 := by
    by_contra h; push_neg at h; exact hne (funext h)
  have hB : ∀ B : Finset (Fin 5), (fun l => r l * ∏ m ∈ B, (r l - r m)) ∈ W := by
    intro B
    induction B using Finset.induction_on with
    | empty => simpa using hrW
    | insert a B ha ih =>
      have h1 := hr _ ih
      have h2 := W.smul_mem (r a) ih
      have := W.sub_mem h1 h2
      convert this using 1
      funext l
      simp only [Finset.prod_insert ha, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  classical
  set B := Finset.univ.filter (fun m => r m ≠ r l0)
  have hw := hW _ (hB B)
  set C := r l0 * ∏ m ∈ B, (r l0 - r m)
  have hC : C ≠ 0 := by
    apply mul_ne_zero hl0
    rw [Finset.prod_ne_zero_iff]
    intro m hm
    simp only [B, Finset.mem_filter] at hm
    exact sub_ne_zero.2 (Ne.symm hm.2)
  have hval : ∀ l, r l * ∏ m ∈ B, (r l - r m) = if r l = r l0 then C else 0 := by
    intro l
    by_cases hl : r l = r l0
    · rw [if_pos hl]
      simp only [C]
      rw [hl]
    · rw [if_neg hl]
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (i := l)
      · simp [B, hl]
      · ring
  simp only [hval] at hw
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hw
  have hcard : 0 < (Finset.univ.filter (fun l => r l = r l0)).card :=
    Finset.card_pos.2 ⟨l0, by simp⟩
  have : ((Finset.univ.filter (fun l => r l = r l0)).card : ℂ) ≠ 0 := by exact_mod_cast hcard.ne'
  exact mul_ne_zero this hC hw

def Fform : LinearMap.BilinForm ℂ (Fin 5 → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y => ∑ l, x l * y l - (∑ l, x l) * (∑ l, y l))
    (by intros; simp only [Pi.add_apply, Fin.sum_univ_five]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five]; ring)
    (by intros; simp only [Pi.add_apply, Fin.sum_univ_five]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five]; ring)

theorem Fform_apply (x y : Fin 5 → ℂ) :
    Fform x y = ∑ l, x l * y l - (∑ l, x l) * (∑ l, y l) := rfl

theorem Fform_ker : LinearMap.ker Fform = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have h : ∀ l, x l = ∑ m, x m := by
    intro l
    have := LinearMap.congr_fun hx (fun m => if m = l then 1 else 0)
    simp only [LinearMap.zero_apply, Fform_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    linear_combination this
  rw [Submodule.mem_bot]
  exact eq_sum_zero x h

theorem lemmaM2 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hs : finrank ℂ (Sr L i) = 2) (hk : finrank ℂ (Kr L i) = 4) : False := by

  obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := Sr L i) (n := 2)
    (by omega)
  have hg' : LinearIndependent ℂ ((Sr L i).subtype ∘ g) :=
    hg.map' (Sr L i).subtype (Submodule.ker_subtype _)
  set z : Fin 2 → (Fin 5 → ℂ) := (Sr L i).subtype ∘ g with hzdef
  have hzS : ∀ r, z r ∈ Sr L i := fun r => (g r).2
  have hzs : ∀ r, ∑ l, z r l = 0 := fun r => Sr_sum he (hzS r)
  have hker := perp_finrank _ (cons_one_indep z hg' hzs)
  set KM := LinearMap.ker (Matrix.of (Fin.cons (fun _ => (1 : ℂ)) z :
      Fin 3 → (Fin 5 → ℂ))).mulVecLin with hKM
  have hKM2 : finrank ℂ KM = 2 := by omega
  have hKMs : ∀ w ∈ KM, ∑ l, w l = 0 := by
    intro w hw
    have := congrFun (LinearMap.mem_ker.1 hw) 0
    simpa [Matrix.mulVec, dotProduct] using this

  have hrange : LinearMap.range (sgMap (Kr L i) j k) ≤ KM := by
    rintro _ ⟨v, rfl⟩; exact (sg_Q_perp he hij hik hjk z hzS v).1
  have hrn := LinearMap.finrank_range_add_finrank_ker (sgMap (Kr L i) j k)
  have hr1 := Submodule.finrank_mono hrange

  let NKa : Submodule ℂ (Fin 3 × Fin 5 → ℂ) :=
    (LinearMap.ker (sgMap (Kr L i) j k)).map (Kr L i).subtype
  have hNKa : finrank ℂ NKa = finrank ℂ (LinearMap.ker (sgMap (Kr L i) j k)) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Kr L i).injective_subtype _)).symm
  have memNKa : ∀ x ∈ NKa, x ∈ Kr L i ∧ ∀ l, x (k, l) = -x (j, l) := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨v.2, fun l => ?_⟩
    have := congrFun (LinearMap.mem_ker.1 hv) l
    change (v : Fin 3 × Fin 5 → ℂ) (j, l) + (v : Fin 3 × Fin 5 → ℂ) (k, l) = 0 at this
    show (v : Fin 3 × Fin 5 → ℂ) (k, l) = -(v : Fin 3 × Fin 5 → ℂ) (j, l)
    linear_combination this
  let f : NKa →ₗ[ℂ] (Fin 5 → ℂ) := rowMap j ∘ₗ NKa.subtype
  have hker0 : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hj0 : ∀ l, (v : Fin 3 × Fin 5 → ℂ) (j, l) = 0 := fun l => congrFun hv l
    obtain ⟨hvK, hkv⟩ := memNKa v v.2
    have hi0 := (mem_Kr.1 hvK).2
    apply Subtype.ext
    funext ⟨p, l⟩
    simp only [Submodule.coe_zero, Pi.zero_apply]
    rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    fin_cases p <;> first | exact hi0 l | exact hj0 l |
      (have hh := hkv l; rw [hj0 l, neg_zero] at hh; exact hh)
  set N1 := LinearMap.range f
  have hN1 : finrank ℂ N1 = finrank ℂ NKa := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [hker0, finrank_bot] at this
    omega

  have pol : ∀ x ∈ Kr L i, ∀ y ∈ Kr L i,
      rs x j * rs y k + rs y j * rs x k - (∑ l, x (j, l) * y (k, l) + ∑ l, y (j, l) * x (k, l)) = 0 := by
    intro x hx y hy
    have m := mem_Kr.1 hx
    have m' := mem_Kr.1 hy
    have mxy := mem_Kr.1 (Submodule.add_mem _ hx hy)
    have e := (e12_K he hij hik hjk mxy.1 mxy.2).2
    have ex := (e12_K he hij hik hjk m.1 m.2).2
    have ey := (e12_K he hij hik hjk m'.1 m'.2).2
    simp only [rs, dot, Pi.add_apply, Fin.sum_univ_five] at e ex ey ⊢
    linear_combination e - ex - ey

  have hNF : ∀ d ∈ N1, ∀ v ∈ Kr L i, Fform d (fun l => v (j, l) - v (k, l)) = 0 := by
    rintro _ ⟨x, rfl⟩ v hv
    obtain ⟨hxK, hkx⟩ := memNKa x x.2
    have p := pol v hv x hxK
    rw [Fform_apply]
    change ∑ l, (x : Fin 3 × Fin 5 → ℂ) (j, l) * (v (j, l) - v (k, l))
      - (∑ l, (x : Fin 3 × Fin 5 → ℂ) (j, l)) * (∑ l, (v (j, l) - v (k, l))) = 0
    simp only [rs, hkx, Fin.sum_univ_five] at p ⊢
    linear_combination p
  have hN1iso : N1 ≤ Fform.orthogonal N1 := by
    intro d hd
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro d' hd'
    obtain ⟨x, rfl⟩ := hd
    obtain ⟨hxK, hkx⟩ := memNKa x x.2
    have h0 := hNF d' hd' x hxK
    have h2 : (fun l => (x : Fin 3 × Fin 5 → ℂ) (j, l) - (x : Fin 3 × Fin 5 → ℂ) (k, l))
        = (2 : ℂ) • f x := by
      funext l; rw [hkx l]; show _ = 2 * (x : Fin 3 × Fin 5 → ℂ) (j, l); ring
    rw [h2, map_smul, smul_eq_mul] at h0
    show Fform d' (f x) = 0
    exact (mul_eq_zero.1 h0).resolve_left two_ne_zero
  have horth := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := Fform) N1
  rw [Fform_ker, inf_bot_eq, finrank_bot] at horth
  have h5 : finrank ℂ (Fin 5 → ℂ) = 5 := by simp
  have hiso := Submodule.finrank_mono hN1iso
  have hN1eq : finrank ℂ N1 = 2 := by omega
  have hrangeEq : LinearMap.range (sgMap (Kr L i) j k) = KM :=
    Submodule.eq_of_le_of_finrank_eq hrange (by omega)
  have hperp3 : finrank ℂ (Fform.orthogonal N1) = 3 := by omega

  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := KM) (n := 2) (by omega)
  have hb' : LinearIndependent ℂ (KM.subtype ∘ b) := hb.map' KM.subtype (Submodule.ker_subtype _)
  have hbm : ∀ a, ∃ m : Kr L i, sgMap (Kr L i) j k m = (b a : Fin 5 → ℂ) := by
    intro a
    have : (b a : Fin 5 → ℂ) ∈ LinearMap.range (sgMap (Kr L i) j k) := by
      rw [hrangeEq]; exact (b a).2
    exact this
  choose mm hmm using hbm
  obtain ⟨n, hn⟩ := exists_linearIndependent_of_le_finrank (R := ℂ) (M := N1) (n := 2) (by omega)
  have hn' : LinearIndependent ℂ (N1.subtype ∘ n) := hn.map' N1.subtype (Submodule.ker_subtype _)
  let dl : Kr L i → (Fin 5 → ℂ) := fun v => fun l => (v : Fin 3 × Fin 5 → ℂ) (j, l)
    - (v : Fin 3 × Fin 5 → ℂ) (k, l)
  have hdl : ∀ v : Kr L i, dl v ∈ Fform.orthogonal N1 := by
    intro v
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro d hd
    exact hNF d hd v v.2
  let vs : Fin 4 → (Fin 5 → ℂ) := ![(n 0 : Fin 5 → ℂ), (n 1 : Fin 5 → ℂ), dl (mm 0), dl (mm 1)]
  have hdep : ¬ LinearIndependent ℂ vs := by
    intro hli
    have h4 := finrank_span_eq_card hli
    have hle : Submodule.span ℂ (Set.range vs) ≤ Fform.orthogonal N1 := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      fin_cases a
      · exact hN1iso (n 0).2
      · exact hN1iso (n 1).2
      · exact hdl (mm 0)
      · exact hdl (mm 1)
    have := Submodule.finrank_mono hle
    simp at h4
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hc, hc0⟩ := hdep
  simp only [Fin.sum_univ_four, vs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hc
  have hc23 : c 2 ≠ 0 ∨ c 3 ≠ 0 := by
    by_contra h
    push_neg at h
    rw [h.1, h.2, zero_smul, zero_smul, add_zero, add_zero] at hc
    rw [Fintype.linearIndependent_iff] at hn'
    have := hn' ![c 0, c 1] (by simpa [Fin.sum_univ_two] using hc)
    obtain ⟨a, ha⟩ := hc0
    fin_cases a
    · exact ha (by simpa using this 0)
    · exact ha (by simpa using this 1)
    · exact ha h.1
    · exact ha h.2

  set m : Kr L i := c 2 • mm 0 + c 3 • mm 1 with hmdef
  have hdlm : dl m = -(c 0 • (n 0 : Fin 5 → ℂ) + c 1 • (n 1 : Fin 5 → ℂ)) := by
    have : dl m = c 2 • dl (mm 0) + c 3 • dl (mm 1) := by
      funext l; simp only [dl, hmdef, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    linear_combination (exp := 1) hc
  have hmem : dl m ∈ N1 := by
    rw [hdlm]
    exact N1.neg_mem (N1.add_mem (N1.smul_mem _ (n 0).2) (N1.smul_mem _ (n 1).2))
  obtain ⟨x, hx⟩ := hmem
  obtain ⟨hxK, hkx⟩ := memNKa x x.2
  set y : Fin 3 × Fin 5 → ℂ := (m : Fin 3 × Fin 5 → ℂ) - (1 / 2 : ℂ) • (x : Fin 3 × Fin 5 → ℂ)
    with hydef
  have hyK : y ∈ Kr L i := (Kr L i).sub_mem m.2 ((Kr L i).smul_mem _ hxK)
  have hxj : ∀ l, (x : Fin 3 × Fin 5 → ℂ) (j, l) = dl m l := fun l => congrFun hx l
  have hyjk : ∀ l, y (k, l) = y (j, l) := by
    intro l
    have := hxj l
    simp only [dl] at this
    simp only [hydef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hkx l]
    linear_combination this
  have hsy : sgMap (Kr L i) j k ⟨y, hyK⟩ = sgMap (Kr L i) j k m := by
    funext l
    show y (j, l) + y (k, l) = (m : Fin 3 × Fin 5 → ℂ) (j, l) + (m : Fin 3 × Fin 5 → ℂ) (k, l)
    simp only [hydef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hkx l]
    ring
  have hsm : sgMap (Kr L i) j k m = c 2 • (b 0 : Fin 5 → ℂ) + c 3 • (b 1 : Fin 5 → ℂ) := by
    rw [hmdef, map_add, map_smul, map_smul, hmm 0, hmm 1]
  have hsm0 : sgMap (Kr L i) j k m ≠ 0 := by
    rw [hsm]
    intro h0
    rw [Fintype.linearIndependent_iff] at hb'
    have := hb' ![c 2, c 3] (by simpa [Fin.sum_univ_two] using h0)
    rcases hc23 with h | h
    · exact h (by simpa using this 0)
    · exact h (by simpa using this 1)

  set r : Fin 5 → ℂ := fun l => y (j, l) with hrdef
  have hσy : ∀ l, sgMap (Kr L i) j k ⟨y, hyK⟩ l = 2 * r l := by
    intro l; show y (j, l) + y (k, l) = 2 * y (j, l); rw [hyjk l]; ring
  have hrKM : r ∈ KM := by
    have h1 : sgMap (Kr L i) j k ⟨y, hyK⟩ ∈ KM := hrange ⟨_, rfl⟩
    have : r = (1 / 2 : ℂ) • sgMap (Kr L i) j k ⟨y, hyK⟩ := by
      funext l; rw [Pi.smul_apply, hσy l, smul_eq_mul]; ring
    rw [this]; exact KM.smul_mem _ h1
  have hr0 : r ≠ 0 := by
    intro h0
    apply hsm0
    rw [← hsy]
    funext l
    rw [hσy l]
    have := congrFun h0 l
    simp only [Pi.zero_apply] at this ⊢
    rw [this, mul_zero]
  have hR : ∑ l, r l = 0 := hKMs r hrKM

  have hQ : ∀ v : Kr L i, (fun l => Qf (fun n => (v : Fin 3 × Fin 5 → ℂ) (j, n))
      (fun n => (v : Fin 3 × Fin 5 → ℂ) (k, n)) l) ∈ KM :=
    fun v => (sg_Q_perp he hij hik hjk z hzS v).2
  have hcross : ∀ v ∈ Kr L i, (fun l => r l * ((v (j, l)) + v (k, l))) ∈ KM := by
    intro v hv
    have q1 := hQ ⟨v + y, (Kr L i).add_mem hv hyK⟩
    have q2 := hQ ⟨v, hv⟩
    have q3 := hQ ⟨y, hyK⟩
    have hvAB := (e12_K he hij hik hjk (mem_Kr.1 hv).1 (mem_Kr.1 hv).2).1
    have p := pol v hv y hyK
    have hsub := KM.sub_mem (KM.sub_mem q1 q2) q3
    have : (fun l => r l * ((v (j, l)) + v (k, l))) = (1 / 2 : ℂ) •
        ((fun l => Qf (fun n => (v + y) (j, n)) (fun n => (v + y) (k, n)) l)
          - (fun l => Qf (fun n => v (j, n)) (fun n => v (k, n)) l)
          - (fun l => Qf (fun n => y (j, n)) (fun n => y (k, n)) l)) := by
      funext l
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Qf, Pi.add_apply, hyjk, rs] at hvAB p hR ⊢
      simp only [hrdef] at hR ⊢
      simp only [Fin.sum_univ_five] at hvAB p hR ⊢
      linear_combination (-1 / 2 : ℂ) * p + (1 / 2 : ℂ) * (v (j, l) + v (k, l)) * hR
        + (1 / 2 : ℂ) * y (j, l) * hvAB
    rw [this]
    exact KM.smul_mem _ hsub
  apply hr0
  apply lemmaH KM hKMs hrKM
  intro w hw
  rw [← hrangeEq] at hw
  obtain ⟨v, rfl⟩ := hw
  exact hcross v v.2

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main Finset Module

def dotForm : LinearMap.BilinForm ℂ (Fin 5 → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y => ∑ l, x l * y l)
    (by intros; simp only [Pi.add_apply, Fin.sum_univ_five]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five]; ring)
    (by intros; simp only [Pi.add_apply, Fin.sum_univ_five]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five]; ring)

theorem dotForm_apply (x y : Fin 5 → ℂ) : dotForm x y = ∑ l, x l * y l := rfl

theorem dotForm_ker : LinearMap.ker dotForm = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot]
  funext l
  have := LinearMap.congr_fun hx (fun m => if m = l then 1 else 0)
  simpa [dotForm_apply] using this

theorem dot_perp_dim (X : Submodule ℂ (Fin 5 → ℂ)) :
    finrank ℂ X + finrank ℂ (dotForm.orthogonal X) = 5 := by
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := dotForm) X
  rw [dotForm_ker, inf_bot_eq, finrank_bot] at h
  simpa using h

theorem KrKr (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) (i j : Fin 3) :
    Kr (Kr L i) j = Kr L i ⊓ Kr L j := by
  ext x; simp only [Kr, Submodule.mem_inf]; tauto

theorem lemmaPB {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk2 : finrank ℂ (Kr L i) = 2)
    (hle : Kr L i ≤ Kr L j ⊔ Kr L k) :
    finrank ℂ (Sr L i) ≤ finrank ℂ (Sr L j) + finrank ℂ (Sr L k) := by
  have hQ := Q_zero_rho4 he hdim hij hik hjk hk2
  obtain ⟨hAB, -, hcol⟩ := lemma2n he hij hik hjk le_rfl hQ hk2.ge
  set Pj := (Kr L i).map (rowMap j)
  set Pk := (Kr L i).map (rowMap k)

  have dj : finrank ℂ Pj + finrank ℂ (Sr L k) = finrank ℂ (Kr L i) := by
    have := rho_add_k (Kr L i) j
    rw [KrKr, finrank_KK (Ne.symm hik) (Ne.symm hjk) hij] at this
    exact this
  have dk : finrank ℂ Pk + finrank ℂ (Sr L j) = finrank ℂ (Kr L i) := by
    have := rho_add_k (Kr L i) k
    rw [KrKr, finrank_KK (Ne.symm hij) hjk hik] at this
    exact this

  have hdisj : Pj ⊓ Pk = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyw⟩⟩
    rw [Submodule.mem_bot]
    funext l
    show x (j, l) = 0
    rcases hcol l with h | h
    · exact h x hx
    · have := congrFun hyw l
      change y (k, l) = x (j, l) at this
      rw [← this]; exact h y hy
  have hW := Submodule.finrank_sup_add_finrank_inf_eq Pj Pk
  rw [hdisj, finrank_bot] at hW

  set one : Fin 5 → ℂ := fun _ => 1
  have hone : one ≠ 0 := by intro h; have := congrFun h 0; simp [one] at this
  let sumMap : (Fin 5 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w => ∑ l, w l
      map_add' := fun a b => by simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.mul_sum] }
  have hWV : Pj ⊔ Pk ≤ LinearMap.ker sumMap := by
    apply sup_le
    · rintro _ ⟨x, hx, rfl⟩; exact (hAB x hx).1
    · rintro _ ⟨x, hx, rfl⟩; exact (hAB x hx).2
  have hnot : one ∉ Pj ⊔ Pk := by
    intro h
    have := hWV h
    rw [LinearMap.mem_ker] at this
    change ∑ l : Fin 5, (1 : ℂ) = 0 at this
    norm_num at this
  have hdisj1 : (Pj ⊔ Pk) ⊓ Submodule.span ℂ {one} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hone).2 hnot)
  have hX := Submodule.finrank_sup_add_finrank_inf_eq (Pj ⊔ Pk) (Submodule.span ℂ {one})
  rw [hdisj1, finrank_bot, finrank_span_singleton hone] at hX

  have hXS : Pj ⊔ Pk ⊔ Submodule.span ℂ {one} ≤ dotForm.orthogonal (Sr L i) := by
    have key : ∀ z ∈ Sr L i, ∀ x ∈ Kr L i, ∑ l, z l * x (j, l) = 0 ∧ ∑ l, z l * x (k, l) = 0 := by
      intro z hz x hx
      obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 (hle hx)
      have m := mem_Kr.1 hu
      have m' := mem_Kr.1 hu'
      have s1 := (SR he hij hik hjk hz m.1).2.1
      have s2 := (SR he hij hik hjk hz m'.1).2.1
      simp only [m.2, m'.2, zero_add, add_zero] at s1 s2
      simp only [Pi.add_apply, m.2, m'.2, zero_add, add_zero]
      exact ⟨s2, s1⟩
    apply sup_le
    · apply sup_le
      · rintro _ ⟨x, hx, rfl⟩
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro z hz
        exact (key z hz x hx).1
      · rintro _ ⟨x, hx, rfl⟩
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro z hz
        exact (key z hz x hx).2
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.BilinForm.mem_orthogonal_iff]
      intro z hz
      show ∑ l, z l * 1 = 0
      simpa using Sr_sum he hz
  have h1 := Submodule.finrank_mono hXS
  have h2 := dot_perp_dim (Sr L i)
  omega

theorem no_s2_k4 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (i : Fin 3) : ¬ (finrank ℂ (Sr L i) = 2 ∧ finrank ℂ (Kr L i) = 4) := by
  rintro ⟨hs, hk⟩
  fin_cases i
  · exact lemmaM2 he hdim (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hs hk
  · exact lemmaM2 he hdim (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) hs hk
  · exact lemmaM2 he hdim (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) hs hk

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main Finset Module

theorem lemmaK {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk2 : finrank ℂ (Kr L i) = 2)
    {z : Fin 5 → ℂ} (hz : z ∈ Sr L j) (hz0 : z ≠ 0) (hperp : ∀ v ∈ L, ∑ l, z l * v (k, l) = 0) :
    False := by
  have h4 : finrank ℂ (Ur L i) = 4 := by have := rho_add_k L i; omega
  apply hz0
  apply perp_rho4 L ((hyp_iff L).2 he) i h4 z
  · rintro u ⟨v, hv, rfl⟩
    have s := (SR he hjk (Ne.symm hij) (Ne.symm hik) hz hv).2.1
    have p := hperp v hv
    change ∑ l, v (i, l) * z l = 0
    have : ∑ l, z l * (v (k, l) + v (i, l)) = ∑ l, z l * v (k, l) + ∑ l, v (i, l) * z l := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [this, p, zero_add] at s
    exact s
  · exact Sr_sum he hz

theorem rest2 : ∀ p q l : Fin 5, p ≠ q → p ≠ l → q ≠ l →
    ∃ a b, a ≠ b ∧ ∀ m, m = p ∨ m = q ∨ m = l ∨ m = a ∨ m = b := by
  decide

theorem lemmaP12 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk2 : finrank ℂ (Kr L i) = 2)
    (hPj : 2 ≤ finrank ℂ ((Kr L i).map (rowMap j)))
    {y : Fin 3 × Fin 5 → ℂ} (hy : y ∈ Kr L i) (hyk : ∃ l, y (k, l) ≠ 0) :
    ∃ p q, p ≠ q ∧ (∀ x ∈ Kr L i, ∀ l, l ≠ p → l ≠ q → x (k, l) = 0) ∧
      (∀ x ∈ Kr L i, x (j, p) = 0 ∧ x (j, q) = 0) := by
  have hQ := Q_zero_rho4 he hdim hij hik hjk hk2
  obtain ⟨hAB, -, hcol⟩ := lemma2n he hij hik hjk le_rfl hQ hk2.ge
  have hyk0 : (fun l => y (k, l)) ≠ 0 := by
    obtain ⟨l, hl⟩ := hyk; intro h; exact hl (congrFun h l)
  obtain ⟨p, q, hpq, hp, hq⟩ := two_supp _ hyk0 (hAB y hy).2
  have hjp : ∀ x ∈ Kr L i, x (j, p) = 0 :=
    ((hcol p).resolve_right (fun h => hp (h y hy)))
  have hjq : ∀ x ∈ Kr L i, x (j, q) = 0 :=
    ((hcol q).resolve_right (fun h => hq (h y hy)))
  refine ⟨p, q, hpq, ?_, fun x hx => ⟨hjp x hx, hjq x hx⟩⟩
  intro x hx l hlp hlq
  by_contra hxl
  have hjl : ∀ x ∈ Kr L i, x (j, l) = 0 := ((hcol l).resolve_right (fun h => hxl (h x hx)))
  obtain ⟨a, b, hab, hcov⟩ := rest2 p q l hpq (Ne.symm hlp) (Ne.symm hlq)

  have := le_one_of_mul ((Kr L i).map (rowMap j)) (fun m => if m = a then 1 else if m = b then -1 else 0)
    (by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨w (j, a), ?_⟩
      have hs := (hAB w hw).1
      simp only [rs] at hs
      have hzero : ∀ m, m ≠ a → m ≠ b → w (j, m) = 0 := by
        intro m hma hmb
        rcases hcov m with h | h | h | h | h
        · rw [h]; exact hjp w hw
        · rw [h]; exact hjq w hw
        · rw [h]; exact hjl w hw
        · exact absurd h hma
        · exact absurd h hmb
      rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
        (fun c _ hc => hzero c hc.1 hc.2)] at hs
      funext m
      show w (j, m) = w (j, a) * (if m = a then 1 else if m = b then -1 else 0)
      by_cases hma : m = a
      · subst hma; simp
      · by_cases hmb : m = b
        · subst hmb; simp [hma]; linear_combination hs
        · simp [hma, hmb]; exact hzero m hma hmb)
  omega

theorem closeHAND3_1 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsk : finrank ℂ (Sr L k) = 0) (hsj : finrank ℂ (Sr L j) = 1) (hsi : finrank ℂ (Sr L i) = 2)
    (hk2 : finrank ℂ (Kr L i) = 2) : False := by
  have hQ := Q_zero_rho4 he hdim hij hik hjk hk2
  obtain ⟨hAB, -, -⟩ := lemma2n he hij hik hjk le_rfl hQ hk2.ge

  have dj : finrank ℂ ((Kr L i).map (rowMap j)) + finrank ℂ (Sr L k) = finrank ℂ (Kr L i) := by
    have := rho_add_k (Kr L i) j
    rw [KrKr, finrank_KK (Ne.symm hik) (Ne.symm hjk) hij] at this
    exact this
  have dk : finrank ℂ ((Kr L i).map (rowMap k)) + finrank ℂ (Sr L j) = finrank ℂ (Kr L i) := by
    have := rho_add_k (Kr L i) k
    rw [KrKr, finrank_KK (Ne.symm hij) hjk hik] at this
    exact this

  obtain ⟨xk, hxk, hxk0⟩ : ∃ w ∈ (Kr L i).map (rowMap k), w ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (by
      intro hb; rw [hb, finrank_bot] at dk; omega)
  obtain ⟨g, hg, rfl⟩ := hxk
  have hgk : ∃ l, g (k, l) ≠ 0 := by
    by_contra h; push_neg at h; exact hxk0 (funext h)
  obtain ⟨p, q, hpq, hkpq, hjpq⟩ := lemmaP12 he hdim hij hik hjk hk2 (by omega) hg hgk

  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Sr L j, z ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro hb; rw [hb, finrank_bot] at hsj; omega)
  have hzK : single j z ∈ Kr L i := mem_Kr.2 ⟨hz, fun l => single_ne hij z l⟩
  have hzp : z p = 0 := by have := (hjpq _ hzK).1; rwa [single_same] at this
  have hzq : z q = 0 := by have := (hjpq _ hzK).2; rwa [single_same] at this
  have hzs : ∑ l, z l = 0 := Sr_sum he hz

  set x : Fin 5 → ℂ := fun l => g (k, l) with hxdef
  set y : Fin 5 → ℂ := fun l => g (j, l) with hydef
  have hxs : ∑ l, x l = 0 := (hAB g hg).2
  have hys : ∑ l, y l = 0 := (hAB g hg).1
  have hxoff : ∀ l, l ≠ p → l ≠ q → x l = 0 := fun l h1 h2 => hkpq g hg l h1 h2
  have hxq : x q = -x p := by
    rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun c _ hc => hxoff c hc.1 hc.2)] at hxs
    linear_combination hxs
  have hxp : x p ≠ 0 := by
    intro h0
    apply hxk0
    funext l
    show x l = 0
    by_cases hlp : l = p
    · rw [hlp, h0]
    by_cases hlq : l = q
    · rw [hlq, hxq, h0, neg_zero]
    exact hxoff l hlp hlq
  have hyp : y p = 0 := (hjpq g hg).1
  have hyq : y q = 0 := (hjpq g hg).2

  let vs : Fin 3 → (Fin 5 → ℂ) := ![fun _ => 1, z, fun l => x l + y l]
  have hli : LinearIndependent ℂ vs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hp' := congrFun hc p
    have hq' := congrFun hc q
    simp only [Fin.sum_univ_three, vs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, Pi.zero_apply, hzp, hzq, hyp, hyq, hxq] at hp' hq'
    have hc2 : c 2 = 0 := by
      have : c 2 * (2 * x p) = 0 := by linear_combination hp' - hq'
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exfalso; apply hxp; linear_combination h / 2
    have hc0 : c 0 = 0 := by rw [hc2] at hp'; linear_combination hp'
    have hc1 : c 1 = 0 := by
      rw [Fin.sum_univ_three, hc0, hc2, zero_smul, zero_smul, zero_add, add_zero] at hc
      by_contra h1
      apply hz0
      funext l
      have := congrFun hc l
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vs, Matrix.cons_val_one,
        Matrix.head_cons] at this
      exact (mul_eq_zero.1 this).resolve_left h1
    intro a; fin_cases a
    · exact hc0
    · exact hc1
    · exact hc2
  have hY := perp_finrank vs hli
  set Y := LinearMap.ker (Matrix.of vs).mulVecLin with hYdef
  have memY : ∀ w : Fin 5 → ℂ, ∑ l, w l = 0 → ∑ l, z l * w l = 0 → ∑ l, (x l + y l) * w l = 0 →
      w ∈ Y := by
    intro w h0 h1 h2
    rw [hYdef, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext r
    fin_cases r
    · simpa [Matrix.mulVec, dotProduct, vs] using h0
    · simpa [Matrix.mulVec, dotProduct, vs] using h1
    · simpa [Matrix.mulVec, dotProduct, vs] using h2
  have hSY : Sr L i ≤ Y := by
    intro w hw
    apply memY w (Sr_sum he hw)
    ·
      have hwL : single i w ∈ L := hw
      have := (SR he (Ne.symm hij) hjk hik hz hwL).2.1
      simp only [single_same, single_ne (Ne.symm hik) w, add_zero] at this
      exact this
    · have := (SR he hij hik hjk hw (mem_Kr.1 hg).1).2.1
      rw [← this]
      exact Finset.sum_congr rfl (fun l _ => by simp only [hxdef, hydef]; ring)
  have hSeq : Sr L i = Y := Submodule.eq_of_le_of_finrank_eq hSY (by omega)

  set m : Fin 5 → ℂ := fun l => 2 - 5 * ((if l = p then 1 else 0) + (if l = q then 1 else 0))
    with hmdef
  have sum_m : ∀ u : Fin 5 → ℂ, ∑ l, u l * m l = 2 * ∑ l, u l - 5 * (u p + u q) := by
    intro u
    simp only [hmdef, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    ring
  have hmS : m ∈ Sr L i := by
    rw [hSeq]
    apply memY
    · have := sum_m (fun _ => 1); simp only [one_mul] at this; rw [this]; simp; norm_num
    · rw [sum_m, hzs, hzp, hzq]; ring
    · rw [sum_m, Finset.sum_add_distrib, hxs, hys, hxq, hyp, hyq]; ring

  have hzm : ∀ l, z l * m l = 2 * z l := by
    intro l
    by_cases hlp : l = p
    · rw [hlp, hzp]; ring
    by_cases hlq : l = q
    · rw [hlq, hzq]; ring
    simp [hmdef, hlp, hlq]; ring
  apply lemmaK he hdim hij hik hjk hk2 hz hz0
  intro v hv
  have hb : single j z ∈ L := hz
  have hc : single i m ∈ L := hmS
  have e := fun t (ht : t ∈ L) => (he t ht).2.2
  have h1 := e _ (L.add_mem (L.add_mem hv hb) hc)
  have h2 := e _ (L.add_mem hv hb)
  have h3 := e _ (L.add_mem hv hc)
  have h4 := e _ (L.add_mem hb hc)
  have h5 := e _ hv
  have h6 := e _ hb
  have h7 := e _ hc
  have hM : ∑ l, m l = 0 := Sr_sum he hmS
  have hZM : ∑ l, z l * m l = 0 := by
    simp only [hzm, ← Finset.mul_sum, hzs, mul_zero]
  have key : ∑ l, v (k, l) * (z l * m l) = 0 := by
    rw [e3_row (Ne.symm hik) (Ne.symm hjk) hij] at h1 h2 h3 h4 h5 h6 h7
    simp only [Pi.add_apply, single_same, single_ne hij, single_ne hik, single_ne (Ne.symm hij),
      single_ne (Ne.symm hik), single_ne hjk, single_ne (Ne.symm hjk), add_zero, zero_add,
      zero_mul, Finset.sum_const_zero] at h1 h2 h3 h4 h5 h6 h7
    simp only [Qf, Fin.sum_univ_five] at h1 h2 h3 h4 h5 h6 h7 hzs hM hZM ⊢
    linear_combination (h1 - h2 - h3 + h5) / 2 + ((-(v (k, 0) + v (k, 1) + v (k, 2) + v (k, 3) + v (k, 4)) * (m 0 + m 1 + m 2 + m 3 + m 4) + (v (k, 0) * m 0 + v (k, 1) * m 1 + v (k, 2) * m 2 + v (k, 3) * m 3 + v (k, 4) * m 4)) / 2) * hzs
      + ((v (k, 0) * z 0 + v (k, 1) * z 1 + v (k, 2) * z 2 + v (k, 3) * z 3 + v (k, 4) * z 4) / 2) * hM + ((v (k, 0) + v (k, 1) + v (k, 2) + v (k, 3) + v (k, 4)) / 2) * hZM
  have : ∑ l, v (k, l) * (z l * m l) = 2 * ∑ l, z l * v (k, l) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by rw [hzm]; ring)
  rw [this] at key
  linear_combination key / 2

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main Finset Module

theorem dim_le1_of_three (P : Submodule ℂ (Fin 5 → ℂ)) (hs : ∀ w ∈ P, ∑ l, w l = 0)
    {p q l : Fin 5} (hpq : p ≠ q) (hpl : p ≠ l) (hql : q ≠ l)
    (h : ∀ w ∈ P, w p = 0 ∧ w q = 0 ∧ w l = 0) : finrank ℂ P ≤ 1 := by
  obtain ⟨a, b, hab, hcov⟩ := rest2 p q l hpq hpl hql
  apply le_one_of_mul P (fun m => if m = a then 1 else if m = b then -1 else 0)
  intro w hw
  refine ⟨w a, ?_⟩
  have hsw := hs w hw
  obtain ⟨h1, h2, h3⟩ := h w hw
  have hzero : ∀ m, m ≠ a → m ≠ b → w m = 0 := by
    intro m hma hmb
    rcases hcov m with h | h | h | h | h
    · rw [h]; exact h1
    · rw [h]; exact h2
    · rw [h]; exact h3
    · exact absurd h hma
    · exact absurd h hmb
  rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
    (fun c _ hc => hzero c hc.1 hc.2)] at hsw
  funext m
  show w m = w a * (if m = a then 1 else if m = b then -1 else 0)
  by_cases hma : m = a
  · subst hma; simp
  · by_cases hmb : m = b
    · subst hmb; simp [hma]; linear_combination hsw
    · simp [hma, hmb]; exact hzero m hma hmb

theorem proj_dim (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank ℂ ((Kr L i).map (rowMap j)) + finrank ℂ (Sr L k) = finrank ℂ (Kr L i) := by
  have := rho_add_k (Kr L i) j
  rw [KrKr, finrank_KK (Ne.symm hik) (Ne.symm hjk) hij] at this
  exact this

theorem closeG3 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hki : finrank ℂ (Kr L i) = 2) (hkj : finrank ℂ (Kr L j) = 2)
    (hsi : finrank ℂ (Sr L i) = 0) (hsj : finrank ℂ (Sr L j) = 0) (hsk : finrank ℂ (Sr L k) = 1)
    (hle : Kr L i ≤ Kr L j ⊔ Kr L k) : False := by

  have d_ik := proj_dim L hik hij (Ne.symm hjk)
  have d_ij := proj_dim L hij hik hjk
  have d_jk := proj_dim L hjk (Ne.symm hij) (Ne.symm hik)

  have hQi := Q_zero_rho4 he hdim hik hij (Ne.symm hjk) hki
  obtain ⟨hABi, -, -⟩ := lemma2n he hik hij (Ne.symm hjk) le_rfl hQi hki.ge
  have hQj := Q_zero_rho4 he hdim hjk (Ne.symm hij) (Ne.symm hik) hkj
  obtain ⟨hABj, -, -⟩ := lemma2n he hjk (Ne.symm hij) (Ne.symm hik) le_rfl hQj hkj.ge

  obtain ⟨xg, hxg, hxg0⟩ : ∃ w ∈ (Kr L i).map (rowMap j), w ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro hb; rw [hb, finrank_bot] at d_ij; omega)
  obtain ⟨g, hg, rfl⟩ := hxg
  have hgj : ∃ l, g (j, l) ≠ 0 := by by_contra h; push_neg at h; exact hxg0 (funext h)

  obtain ⟨p, q, hpq, hjpq, hkpq⟩ := lemmaP12 he hdim hik hij (Ne.symm hjk) hki (by omega) hg hgj

  have hsub : (Kr L i).map (rowMap k) ≤ (Kr L j).map (rowMap k) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (hle hx)
    refine ⟨u, hu, ?_⟩
    funext l
    show u (k, l) = (u + w) (k, l)
    simp [(mem_Kr.1 hw).2 l]
  have heq := Submodule.eq_of_le_of_finrank_eq hsub (by omega)

  have hKjk : ∀ u ∈ Kr L j, u (k, p) = 0 ∧ u (k, q) = 0 := by
    intro u hu
    have : (fun l => u (k, l)) ∈ (Kr L i).map (rowMap k) := by rw [heq]; exact ⟨u, hu, rfl⟩
    obtain ⟨x, hx, hxu⟩ := this
    have e1 := congrFun hxu p
    have e2 := congrFun hxu q
    change x (k, p) = u (k, p) at e1
    change x (k, q) = u (k, q) at e2
    exact ⟨by rw [← e1]; exact (hkpq x hx).1, by rw [← e2]; exact (hkpq x hx).2⟩

  obtain ⟨u, hu, w, hw, hguw⟩ := Submodule.mem_sup.1 (hle hg)
  have hgi := (mem_Kr.1 hg).2
  have hui := (mem_Kr.1 hu).2
  have hwk := (mem_Kr.1 hw).2

  have hu0 : ∃ l, u (i, l) ≠ 0 := by
    by_contra h
    push_neg at h
    have hwi : ∀ l, w (i, l) = 0 := by
      intro l; have := congrFun hguw (i, l); simp only [Pi.add_apply] at this
      rw [hgi l, h l, zero_add] at this; exact this
    have hwne : w ≠ 0 := by
      intro h0
      obtain ⟨l, hl⟩ := hgj
      apply hl
      have := congrFun hguw (j, l)
      simp only [Pi.add_apply, h0, Pi.zero_apply, add_zero] at this
      rw [← this]; exact hui l
    have := Sr_ne_bot_of hij hik hjk (mem_Kr.1 hw).1 hwne hwi hwk
    exact this (Submodule.finrank_eq_zero.1 hsj)

  obtain ⟨p', q', hpq', hipq', hkpq'⟩ :=
    lemmaP12 he hdim hjk (Ne.symm hij) (Ne.symm hik) hkj (by omega) hu hu0

  have hsumK : ∀ v ∈ (Kr L j).map (rowMap k), ∑ l, v l = 0 := by
    rintro _ ⟨v, hv, rfl⟩; exact (hABj v hv).1
  have inpq : ∀ r, (∀ v ∈ Kr L j, v (k, r) = 0) → r = p ∨ r = q := by
    intro r hr
    by_contra hcon
    push_neg at hcon
    have := dim_le1_of_three ((Kr L j).map (rowMap k)) hsumK hpq (Ne.symm hcon.1) (Ne.symm hcon.2)
      (by
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨(hKjk v hv).1, (hKjk v hv).2, hr v hv⟩)
    omega
  have hp' := inpq p' (fun v hv => (hkpq' v hv).1)
  have hq' := inpq q' (fun v hv => (hkpq' v hv).2)

  have huoff : ∀ l, l ≠ p → l ≠ q → u (i, l) = 0 := by
    intro l hlp hlq
    apply hipq' u hu l
    · intro h; rcases hp' with h' | h'
      · exact hlp (h.trans h')
      · exact hlq (h.trans h')
    · intro h; rcases hq' with h' | h'
      · exact hlp (h.trans h')
      · exact hlq (h.trans h')
  have hgoff : ∀ l, l ≠ p → l ≠ q → g (j, l) = 0 := fun l h1 h2 => hjpq g hg l h1 h2

  have hus : u (i, q) = -u (i, p) := by
    have hs := (hABj u hu).2
    simp only [rs] at hs
    rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun c _ hc => huoff c hc.1 hc.2)] at hs
    linear_combination hs
  have hgs : g (j, q) = -g (j, p) := by
    have hs := (hABi g hg).2
    simp only [rs] at hs
    rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun c _ hc => hgoff c hc.1 hc.2)] at hs
    linear_combination hs
  have hup : u (i, p) ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := hu0
    apply hl
    by_cases hlp : l = p
    · rw [hlp, h0]
    by_cases hlq : l = q
    · rw [hlq, hus, h0, neg_zero]
    exact huoff l hlp hlq
  have hgp : g (j, p) ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := hgj
    apply hl
    by_cases hlp : l = p
    · rw [hlp, h0]
    by_cases hlq : l = q
    · rw [hlq, hgs, h0, neg_zero]
    exact hgoff l hlp hlq

  have hwi : ∀ l, w (i, l) = -u (i, l) := by
    intro l; have := congrFun hguw (i, l); simp only [Pi.add_apply] at this
    rw [hgi l] at this; linear_combination this
  have hwj : ∀ l, w (j, l) = g (j, l) := by
    intro l; have := congrFun hguw (j, l); simp only [Pi.add_apply] at this
    rw [hui l, zero_add] at this; exact this
  have e2w := (e12_K he (Ne.symm hik) (Ne.symm hjk) hij (mem_Kr.1 hw).1 hwk).2
  have hdot : dot w i j = -(2 * (u (i, p) * g (j, p))) := by
    simp only [dot]
    rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun c _ hc => by rw [hwj c, hgoff c hc.1 hc.2, mul_zero])]
    rw [hwi p, hwi q, hwj p, hwj q, hus, hgs]
    ring
  have hrwi : rs w i = 0 := by
    simp only [rs, hwi, Finset.sum_neg_distrib]
    have := (hABj u hu).2; simp only [rs] at this; rw [this, neg_zero]
  rw [hdot, hrwi, zero_mul, zero_sub, neg_neg] at e2w
  exact mul_ne_zero two_ne_zero (mul_ne_zero hup hgp) e2w

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main Finset Module

theorem rest3 : ∀ p q : Fin 5, p ≠ q → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧
    b ≠ q ∧ c ≠ p ∧ c ≠ q ∧ ∀ m, m = p ∨ m = q ∨ m = a ∨ m = b ∨ m = c := by
  decide

theorem F9 (W : Submodule ℂ (Fin 5 → ℂ)) (hW2 : 2 ≤ finrank ℂ W) {p q : Fin 5} (hpq : p ≠ q)
    (hW : ∀ w ∈ W, ∑ l, w l = 0 ∧ w p = 0 ∧ w q = 0) {z : Fin 5 → ℂ} (hzs : ∑ l, z l = 0)
    (hzp : z p = 0) (hzq : z q = 0) (hzW : ∀ w ∈ W, ∑ l, z l * w l = 0) : z = 0 := by
  obtain ⟨a, b, c, hab, hac, hbc, hap, haq, hbp, hbq, hcp, hcq, hcov⟩ := rest3 p q hpq
  let ea : Fin 5 → ℂ := fun m => (if m = a then 1 else 0) - (if m = c then 1 else 0)
  let eb : Fin 5 → ℂ := fun m => (if m = b then 1 else 0) - (if m = c then 1 else 0)

  have hsum3 : ∀ w : Fin 5 → ℂ, w p = 0 → w q = 0 → ∑ l, w l = w a + w b + w c := by
    intro w hp hq
    rw [← Finset.sum_subset (Finset.subset_univ {a, b, c})]
    · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton, add_assoc]
    · intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rcases hcov m with h | h | h | h | h
      · rw [h, hp]
      · rw [h, hq]
      · exact absurd h hm.1
      · exact absurd h hm.2.1
      · exact absurd h hm.2.2

  have hle : W ≤ Submodule.span ℂ {ea, eb} := by
    intro w hw
    obtain ⟨hs, hp, hq⟩ := hW w hw
    rw [hsum3 w hp hq] at hs
    rw [Submodule.mem_span_pair]
    refine ⟨w a, w b, ?_⟩
    funext m
    simp only [ea, eb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hcov m with h | h | h | h | h <;> rw [h]
    · simp [Ne.symm hap, Ne.symm hbp, Ne.symm hcp, hp]
    · simp [Ne.symm haq, Ne.symm hbq, Ne.symm hcq, hq]
    · simp [hab, hac]
    · simp [Ne.symm hab, hbc]
    · simp [Ne.symm hac, Ne.symm hbc]; linear_combination -hs
  have hspan : finrank ℂ (Submodule.span ℂ ({ea, eb} : Set (Fin 5 → ℂ))) ≤ 2 := by
    classical
    have := finrank_span_le_card (R := ℂ) ({ea, eb} : Set (Fin 5 → ℂ))
    have h2 : ({ea, eb} : Set (Fin 5 → ℂ)).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact Finset.card_insert_le _ _
    omega
  have heq : W = Submodule.span ℂ {ea, eb} :=
    Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) (by omega))
  have hea : ea ∈ W := by rw [heq]; exact Submodule.subset_span (by simp)
  have heb : eb ∈ W := by rw [heq]; exact Submodule.subset_span (by simp)
  have h1 := hzW ea hea
  have h2 := hzW eb heb
  simp only [ea, eb, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1 h2
  have hs := hsum3 z hzp hzq
  rw [hzs] at hs
  have hzc : z c = 0 := by linear_combination -(h1 + h2 + hs) / 3
  have hza : z a = 0 := by linear_combination h1 + hzc
  have hzb : z b = 0 := by linear_combination h2 + hzc
  funext m
  rcases hcov m with h | h | h | h | h <;> subst h <;> assumption

theorem closeF9 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 0) (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1)
    (hkj : finrank ℂ (Kr L j) = 2) (hkk : finrank ℂ (Kr L k) = 2)
    (hle : Kr L j ≤ Kr L i ⊔ Kr L k) : False := by

  have d_ji := proj_dim L (Ne.symm hij) hjk hik
  have d_jk := proj_dim L hjk (Ne.symm hij) (Ne.symm hik)
  have d_ki := proj_dim L (Ne.symm hik) (Ne.symm hjk) hij
  have d_kj := proj_dim L (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij)
  have hQj := Q_zero_rho4 he hdim hjk (Ne.symm hij) (Ne.symm hik) hkj
  obtain ⟨hABj, -, -⟩ := lemma2n he hjk (Ne.symm hij) (Ne.symm hik) le_rfl hQj hkj.ge

  obtain ⟨xy, hxy, hxy0⟩ : ∃ w ∈ (Kr L j).map (rowMap i), w ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro hb; rw [hb, finrank_bot] at d_ji; omega)
  obtain ⟨y, hy, rfl⟩ := hxy
  have hyi : ∃ l, y (i, l) ≠ 0 := by by_contra h; push_neg at h; exact hxy0 (funext h)

  obtain ⟨p, q, hpq, hipq, hkpq⟩ := lemmaP12 he hdim hjk (Ne.symm hij) (Ne.symm hik) hkj
    (by omega) hy hyi

  have hyoff : ∀ l, l ≠ p → l ≠ q → y (i, l) = 0 := fun l h1 h2 => hipq y hy l h1 h2
  have hys : y (i, q) = -y (i, p) := by
    have hs := (hABj y hy).2
    simp only [rs] at hs
    rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun c _ hc => hyoff c hc.1 hc.2)] at hs
    linear_combination hs
  have hyp : y (i, p) ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := hyi
    apply hl
    by_cases hlp : l = p
    · rw [hlp, h0]
    by_cases hlq : l = q
    · rw [hlq, hys, h0, neg_zero]
    exact hyoff l hlp hlq

  obtain ⟨u, hu, w, hw, hyuw⟩ := Submodule.mem_sup.1 (hle hy)
  have hwi : ∀ l, w (i, l) = y (i, l) := by
    intro l; have := congrFun hyuw (i, l); simp only [Pi.add_apply] at this
    rw [(mem_Kr.1 hu).2 l, zero_add] at this; exact this
  have hwi0 : ∃ l, w (i, l) ≠ 0 := ⟨p, by rw [hwi]; exact hyp⟩

  obtain ⟨p', q', hpq', hipq', hjpq'⟩ := lemmaP12 he hdim (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij) hkk
    (by omega) hw hwi0
  have hp_in : p = p' ∨ p = q' := by
    by_contra h; push_neg at h
    exact hyp (by rw [← hwi]; exact hipq' w hw p h.1 h.2)
  have hq_in : q = p' ∨ q = q' := by
    by_contra h; push_neg at h
    apply hyp
    have := hipq' w hw q h.1 h.2
    rw [hwi, hys] at this
    linear_combination -this

  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Sr L j, z ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro hb; rw [hb, finrank_bot] at hsj; omega)
  have hzK : single j z ∈ Kr L k := mem_Kr.2 ⟨hz, fun l => single_ne (Ne.symm hjk) z l⟩
  have hz_pq : z p' = 0 ∧ z q' = 0 := by
    have := hjpq' _ hzK; simpa [single_same] using this
  have hzp : z p = 0 := by rcases hp_in with h | h <;> rw [h] <;> simp [hz_pq]
  have hzq : z q = 0 := by rcases hq_in with h | h <;> rw [h] <;> simp [hz_pq]

  apply hz0
  apply F9 ((Kr L j).map (rowMap k)) (by omega) hpq
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨(hABj v hv).1, (hkpq v hv).1, (hkpq v hv).2⟩
  · exact Sr_sum he hz
  · exact hzp
  · exact hzq
  · rintro _ ⟨v, hv, rfl⟩
    have s := (SR he (Ne.symm hij) hjk hik hz (mem_Kr.1 hv).1).2.1
    have hvi : ∑ l, z l * v (i, l) = 0 := by
      rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
        (fun c _ hc => by rw [hipq v hv c hc.1 hc.2, mul_zero])]
      rw [hzp, hzq]; ring
    have : ∑ l, z l * (v (i, l) + v (k, l)) = ∑ l, z l * v (i, l) + ∑ l, z l * v (k, l) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [this, hvi, zero_add] at s
    exact s

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.T2

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Found PEqualNP.Outside.L_gct_350.D35K444 Finset Module

noncomputable def Hr (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) (i : Fin 3) : Submodule ℂ (Fin 5 → ℂ) :=
  dotForm.orthogonal (Ur L i ⊔ Submodule.span ℂ {fun _ => (1 : ℂ)})

theorem mem_Hr {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i : Fin 3} {y : Fin 5 → ℂ} :
    y ∈ Hr L i ↔ (∑ l, y l = 0 ∧ ∀ v ∈ L, ∑ l, y l * v (i, l) = 0) := by
  unfold Hr
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    refine ⟨?_, fun v hv => ?_⟩
    · have := h (fun _ => (1 : ℂ))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      simpa [dotForm_apply] using this
    · have := h (rowMap i v) (Submodule.mem_sup_left ⟨v, hv, rfl⟩)
      simp only [dotForm_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp [rowMap, mul_comm]
  · rintro ⟨h1, h2⟩ n hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hn
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    simp only [dotForm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, add_mul,
      Finset.sum_add_distrib]
    rw [← Finset.mul_sum, h1, mul_zero, add_zero, ← h2 v hv]
    exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)

theorem finrank_Hr {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (i : Fin 3) : finrank ℂ (Hr L i) + 2 = finrank ℂ (Kr L i) := by
  have hL := (hyp_iff L).2 he
  set one : Fin 5 → ℂ := fun _ => 1 with hone_def
  have hone : one ≠ 0 := by intro h; have := congrFun h 0; simp [one] at this
  have hnot : one ∉ Ur L i := by
    rintro ⟨t, ht, hti⟩
    exact no_row_one L hL t ht i (fun j => congrFun hti j)
  have hdisj : Ur L i ⊓ Submodule.span ℂ {one} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hone).2 hnot)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Ur L i) (Submodule.span ℂ {one})
  rw [hdisj, finrank_bot, finrank_span_singleton hone] at hsum
  have hp := dot_perp_dim (Ur L i ⊔ Submodule.span ℂ {one})
  have hr := rho_add_k L i
  have hH : Hr L i = dotForm.orthogonal (Ur L i ⊔ Submodule.span ℂ {one}) := rfl
  rw [hH]
  omega

theorem Q_mem_Hr {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Fin 3 × Fin 5 → ℂ} (hx : x ∈ Kr L i) :
    (fun l => Qf (fun m => x (j, m)) (fun m => x (k, m)) l) ∈ Hr L i := by
  obtain ⟨hxL, hx0⟩ := mem_Kr.1 hx
  refine mem_Hr.2 ⟨T5_one he hij hik hjk hxL hx0, fun v hv => ?_⟩
  have := T5 he hij hik hjk hxL hx0 hv
  rw [← this]
  exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)

def ZRb : LinearMap.BilinForm ℂ (Fin 3 × Fin 5 → ℂ) :=
  LinearMap.mk₂ ℂ (fun s t => ∑ l, (s (0, l) * (t (1, l) + t (2, l)) + s (1, l) * (t (0, l) + t (2, l))
      + s (2, l) * (t (0, l) + t (1, l))))
    (by intros; simp only [Pi.add_apply, Fin.sum_univ_five]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five]; ring)
    (by intros; simp only [Pi.add_apply, Fin.sum_univ_five]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five]; ring)

theorem ZRb_apply (s t : Fin 3 × Fin 5 → ℂ) :
    ZRb s t = ∑ l, (s (0, l) * (t (1, l) + t (2, l)) + s (1, l) * (t (0, l) + t (2, l))
      + s (2, l) * (t (0, l) + t (1, l))) := rfl

theorem ZRb_ker : LinearMap.ker ZRb = ⊥ := by
  rw [eq_bot_iff]
  intro s hs
  rw [LinearMap.mem_ker] at hs
  rw [Submodule.mem_bot]
  funext ⟨p, l⟩
  have h : ∀ q : Fin 3, ZRb s (fun r => if r = (q, l) then 1 else 0) = 0 :=
    fun q => LinearMap.congr_fun hs _
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [ZRb_apply, Prod.mk.injEq] at h0 h1 h2
  simp at h0 h1 h2
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0 h1 h2
  have a0 : s (0, l) = 0 := by linear_combination (h1 + h2 - h0) / 2
  have a1 : s (1, l) = 0 := by linear_combination (h0 + h2 - h1) / 2
  have a2 : s (2, l) = 0 := by linear_combination (h0 + h1 - h2) / 2
  simp only [Pi.zero_apply]
  fin_cases p
  exacts [a0, a1, a2]

def cmap : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 × Fin 5 → ℂ) where
  toFun c := fun p => c p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cmap_injective : Function.Injective cmap := by
  intro a b h
  funext i
  have := congrFun h (i, 0)
  exact this

theorem e2_cross {s t : Fin 3 × Fin 5 → ℂ} (hs : ∀ r, rs s r = 0) (ht : ∀ r, rs t r = 0) :
    ZRb s t = -(e2 (s + t) - e2 s - e2 t) := by
  have hst : ∀ r, rs (s + t) r = 0 := fun r => by rw [rs_add, hs, ht, add_zero]
  simp only [e2, hs, ht, hst, ZRb_apply, dot, Pi.add_apply, Fin.sum_univ_five]
  ring

theorem zr1 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (hZ : ∀ t ∈ L, ∀ r, rs t r = 0) {E : Fin 3 × Fin 5 → ℂ} (hE : ∀ r, rs E r = 0)
    (hEL : ∀ t ∈ L, ZRb t E = 0) : E ∈ L := by
  by_contra hEn
  set C := LinearMap.range cmap with hC
  have hCdim : finrank ℂ C = 3 := by
    rw [hC, LinearMap.finrank_range_of_inj cmap_injective]; simp

  have hCo : ∀ c ∈ C, ∀ t : Fin 3 × Fin 5 → ℂ, (∀ r, rs t r = 0) → ZRb c t = 0 := by
    rintro _ ⟨c, rfl⟩ t ht
    have h0 := ht 0; have h1 := ht 1; have h2 := ht 2
    simp only [rs, Fin.sum_univ_five] at h0 h1 h2
    simp only [ZRb_apply, cmap, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_five]
    linear_combination c 0 * (h1 + h2) + c 1 * (h0 + h2) + c 2 * (h0 + h1)
  have hLC : L ⊓ C = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxL, c, rfl⟩ := hx
    rw [Submodule.mem_bot]
    have hc : ∀ r, c r = 0 := by
      intro r
      have := hZ _ hxL r
      simp only [rs, cmap, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_five] at this
      linear_combination this / 5
    funext p; simp [cmap, hc]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L C
  rw [hLC, finrank_bot, hCdim, hdim] at hsum
  have horth := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := ZRb) (L ⊔ C)
  rw [ZRb_ker, inf_bot_eq, finrank_bot] at horth
  have hEne : E ≠ 0 := by rintro rfl; exact hEn L.zero_mem
  have hdisj : L ⊓ Submodule.span ℂ {E} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hEne).2 hEn)
  have hsum2 := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.span ℂ {E})
  rw [hdisj, finrank_bot, finrank_span_singleton hEne, hdim] at hsum2
  have hle : L ⊔ Submodule.span ℂ {E} ≤ ZRb.orthogonal (L ⊔ C) := by
    have key : ∀ y : Fin 3 × Fin 5 → ℂ, (∀ r, rs y r = 0) → (∀ t ∈ L, ZRb t y = 0) →
        y ∈ ZRb.orthogonal (L ⊔ C) := by
      intro y hy hyL
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro n hn
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hn
      show ZRb (a + b) y = 0
      rw [map_add, LinearMap.add_apply, hyL a ha, hCo b hb y hy, add_zero]
    apply sup_le
    · intro y hy
      refine key y (hZ y hy) (fun t ht => ?_)
      rw [e2_cross (hZ t ht) (hZ y hy), (he _ (L.add_mem ht hy)).2.1, (he t ht).2.1,
        (he y hy).2.1]; ring
    · rw [Submodule.span_singleton_le_iff_mem]
      exact key E hE hEL
  have hmono := Submodule.finrank_mono hle
  have h15 : finrank ℂ (Fin 3 × Fin 5 → ℂ) = 15 := by simp
  omega

def Ev (i j k : Fin 3) (y : Fin 5 → ℂ) : Fin 3 × Fin 5 → ℂ :=
  single j y + single k y - single i y

theorem Ev_apply {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (y : Fin 5 → ℂ)
    (l : Fin 5) : Ev i j k y (i, l) = -y l ∧ Ev i j k y (j, l) = y l ∧ Ev i j k y (k, l) = y l := by
  simp [Ev, single, hij, hik, hjk, hij.symm, hik.symm, hjk.symm]

theorem rs_Ev {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {y : Fin 5 → ℂ}
    (hy : ∑ l, y l = 0) (r : Fin 3) : rs (Ev i j k y) r = 0 := by
  have hr : r = i ∨ r = j ∨ r = k := by
    rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_cases r <;> simp
  unfold rs
  rcases hr with rfl | rfl | rfl
  · simp only [fun l => (Ev_apply hij hik hjk y l).1, Finset.sum_neg_distrib, hy, neg_zero]
  · simp only [fun l => (Ev_apply hij hik hjk y l).2.1, hy]
  · simp only [fun l => (Ev_apply hij hik hjk y l).2.2, hy]

theorem row_cyc {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t s : Fin 3 × Fin 5 → ℂ)
    (l : Fin 5) :
    t (0, l) * (s (1, l) + s (2, l)) + t (1, l) * (s (0, l) + s (2, l)) + t (2, l) * (s (0, l) + s (1, l))
      = t (i, l) * (s (j, l) + s (k, l)) + t (j, l) * (s (i, l) + s (k, l))
        + t (k, l) * (s (i, l) + s (j, l)) := by
  rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring

theorem tau_cyc {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : Fin 3 × Fin 5 → ℂ) :
    tau t = ∑ l, t (i, l) * t (j, l) * t (k, l) := by
  unfold tau
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring

theorem e3_ZR {t : Fin 3 × Fin 5 → ℂ} (ht : ∀ r, rs t r = 0) : e3 t = 2 * tau t := by
  simp only [e3, ht]; ring

theorem zr1E {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (hZ : ∀ t ∈ L, ∀ r, rs t r = 0) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {y : Fin 5 → ℂ} (hy : y ∈ Hr L i) : Ev i j k y ∈ L := by
  obtain ⟨hy1, hy2⟩ := mem_Hr.1 hy
  refine zr1 he hdim hZ (rs_Ev hij hik hjk hy1) (fun t ht => ?_)
  rw [ZRb_apply]
  have := hy2 t ht
  calc _ = ∑ l, 2 * (y l * t (i, l)) := by
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [row_cyc hij hik hjk]
        obtain ⟨a, b, c⟩ := Ev_apply hij hik hjk y l
        rw [a, b, c]
        ring
    _ = 0 := by rw [← Finset.mul_sum, this, mul_zero]

theorem zr_facts {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (hZ : ∀ t ∈ L, ∀ r, rs t r = 0) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {y : Fin 5 → ℂ} (hy : y ∈ Hr L i) :
    ∑ l, y l = 0 ∧ ∑ l, y l ^ 2 = 0 ∧ ∑ l, y l ^ 3 = 0 := by
  have hE := zr1E he hdim hZ hij hik hjk hy
  obtain ⟨hy1, hy2⟩ := mem_Hr.1 hy
  refine ⟨hy1, ?_, ?_⟩
  · have := hy2 _ hE
    rw [← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [(Ev_apply hij hik hjk y l).1]; ring
  · have h3 := (he _ hE).2.2
    rw [e3_ZR (hZ _ hE), tau_cyc hij hik hjk] at h3
    have : ∑ l, Ev i j k y (i, l) * Ev i j k y (j, l) * Ev i j k y (k, l) = -∑ l, y l ^ 3 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      obtain ⟨a, b, c⟩ := Ev_apply hij hik hjk y l
      rw [a, b, c]; ring
    rw [this] at h3
    linear_combination -h3 / 2

theorem zr2 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (hZ : ∀ t ∈ L, ∀ r, rs t r = 0) (i : Fin 3) : finrank ℂ (Kr L i) ≤ 3 := by
  obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have h := prop33 (Hr L i) (fun v hv => zr_facts he hdim hZ hij hik hjk hv)
  have := finrank_Hr he hdim i
  omega

theorem zr_mixed {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (hZ : ∀ t ∈ L, ∀ r, rs t r = 0) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {y y' : Fin 5 → ℂ} (hy : y ∈ Hr L i) (hy' : y' ∈ Hr L j) :
    ∑ l, (y l + y' l) = 0 ∧ ∑ l, (y l + y' l) ^ 2 = 0 ∧ ∑ l, (y l + y' l) ^ 3 = 0 := by
  obtain ⟨a1, a2, a3⟩ := zr_facts he hdim hZ hij hik hjk hy
  obtain ⟨b1, b2, b3⟩ := zr_facts he hdim hZ hij.symm hjk hik hy'
  have hE := zr1E he hdim hZ hij hik hjk hy
  have hE' := zr1E he hdim hZ hij.symm hjk hik hy'

  have hyy : ∑ l, y l * y' l = 0 := by
    have := (mem_Hr.1 hy').2 _ hE
    rw [← this]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [(Ev_apply hij hik hjk y l).2.1]; ring

  have hp := (he _ (L.add_mem hE hE')).2.2
  have hm := (he _ (L.sub_mem hE hE')).2.2
  rw [e3_ZR (hZ _ (L.add_mem hE hE')), tau_cyc hij hik hjk] at hp
  rw [e3_ZR (hZ _ (L.sub_mem hE hE')), tau_cyc hij hik hjk] at hm
  have ep : ∀ l, (Ev i j k y + Ev j i k y') (i, l) * (Ev i j k y + Ev j i k y') (j, l)
      * (Ev i j k y + Ev j i k y') (k, l) = (y' l - y l) * (y l - y' l) * (y l + y' l) := by
    intro l
    simp only [Pi.add_apply, (Ev_apply hij hik hjk y l).1, (Ev_apply hij hik hjk y l).2.1,
      (Ev_apply hij hik hjk y l).2.2, (Ev_apply hij.symm hjk hik y' l).1,
      (Ev_apply hij.symm hjk hik y' l).2.1, (Ev_apply hij.symm hjk hik y' l).2.2]
    ring
  have em : ∀ l, (Ev i j k y - Ev j i k y') (i, l) * (Ev i j k y - Ev j i k y') (j, l)
      * (Ev i j k y - Ev j i k y') (k, l) = (-y' l - y l) * (y l + y' l) * (y l - y' l) := by
    intro l
    simp only [Pi.sub_apply, (Ev_apply hij hik hjk y l).1, (Ev_apply hij hik hjk y l).2.1,
      (Ev_apply hij hik hjk y l).2.2, (Ev_apply hij.symm hjk hik y' l).1,
      (Ev_apply hij.symm hjk hik y' l).2.1, (Ev_apply hij.symm hjk hik y' l).2.2]
    ring
  simp only [ep] at hp
  simp only [em] at hm
  simp only [Fin.sum_univ_five] at *
  refine ⟨by linear_combination a1 + b1, by linear_combination a2 + b2 + 2 * hyy, ?_⟩
  linear_combination (3 / 2 : ℂ) * hp + 4 * a3 + 4 * b3

end PEqualNP.Outside.L_gct_350.T2

namespace PEqualNP.Outside.L_gct_350.T2

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Found PEqualNP.Outside.L_gct_350.D35K444 Finset Module

theorem third : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide

theorem zr_eq {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (hZ : ∀ t ∈ L, ∀ r, rs t r = 0) {i j : Fin 3} (hij : i ≠ j)
    (hki : finrank ℂ (Kr L i) = 3) (hkj : finrank ℂ (Kr L j) = 3) : Hr L i = Hr L j := by
  obtain ⟨k, hik, hjk⟩ := third i j hij
  have h := prop33 (Hr L i ⊔ Hr L j) (by
    intro v hv
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 hv
    simpa only [Pi.add_apply] using zr_mixed he hdim hZ hij hik hjk hy hy')
  have hi := finrank_Hr he hdim i
  have hj := finrank_Hr he hdim j
  have e1 : Hr L i = Hr L i ⊔ Hr L j :=
    Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  have e2 : Hr L j = Hr L i ⊔ Hr L j :=
    Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
  rw [e1, ← e2]

theorem zr3 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (hZ : ∀ t ∈ L, ∀ r, rs t r = 0) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hki : finrank ℂ (Kr L i) = 3) (hkj : finrank ℂ (Kr L j) = 3)
    {η : Fin 5 → ℂ} (hη : η ∈ Hr L i) : single k η ∈ L := by
  have hη' : η ∈ Hr L j := by rw [← zr_eq he hdim hZ hij hki hkj]; exact hη
  have h1 := zr1E he hdim hZ hij hik hjk hη
  have h2 := zr1E he hdim hZ hij.symm hjk hik hη'
  have : single k η = (2 : ℂ)⁻¹ • (Ev i j k η + Ev j i k η) := by
    funext ⟨p, l⟩
    simp only [Ev, single, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    split_ifs <;> first | ring | (exfalso; simp_all)
  rw [this]
  exact L.smul_mem _ (L.add_mem h1 h2)

theorem zr3_S {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (hZ : ∀ t ∈ L, ∀ r, rs t r = 0) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hki : finrank ℂ (Kr L i) = 3) (hkj : finrank ℂ (Kr L j) = 3) : Sr L k ≠ ⊥ := by
  have hi := finrank_Hr he hdim i
  have hne : Hr L i ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hi; omega
  obtain ⟨η, hη, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  intro hS
  have hmem : η ∈ Sr L k := zr3 he hdim hZ hij hik hjk hki hkj hη
  rw [hS, Submodule.mem_bot] at hmem
  exact hη0 hmem

theorem zr4 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (hZ : ∀ t ∈ L, ∀ r, rs t r = 0) (hk : ∀ i, finrank ℂ (Kr L i) = 3) : False := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hi := finrank_Hr he hdim 0
  rw [hk 0] at hi
  have hne : Hr L 0 ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hi; omega
  obtain ⟨η, hη, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have s2 := zr3 he hdim hZ h01 h02 h12 (hk 0) (hk 1) hη
  have s1 := zr3 he hdim hZ h02 h01 h12.symm (hk 0) (hk 2) hη
  obtain ⟨f1, f2, f3⟩ := zr_facts he hdim hZ h01 h02 h12 hη
  have hx : single 1 η + single 2 η ∈ Kr L 0 := by
    refine mem_Kr.2 ⟨L.add_mem s1 s2, fun l => ?_⟩
    simp [single]
  have hQ := Q_mem_Hr he h01 h02 h12 hx
  have hQ' : (fun l => Qf (fun m => (single 1 η + single 2 η) (1, m))
      (fun m => (single 1 η + single 2 η) (2, m)) l) = (2 : ℂ) • (fun l => η l * η l) := by
    funext l
    simp only [Qf, Pi.add_apply, single, Pi.smul_apply, smul_eq_mul]
    simp only [show (1 : Fin 3) ≠ 2 from h12, show (2 : Fin 3) ≠ 1 from h12.symm, if_true,
      if_false, add_zero, zero_add]
    have e2 : ∑ m, η m * η m = 0 := by rw [← f2]; exact Finset.sum_congr rfl (fun m _ => by ring)
    rw [f1, e2]; ring
  rw [hQ'] at hQ
  have hsq : (fun l => η l * η l) ∈ Hr L 0 := by
    have := (Hr L 0).smul_mem (2 : ℂ)⁻¹ hQ
    rwa [smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul] at this
  have hspan : Submodule.span ℂ {η} = Hr L 0 := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hη
    · rw [finrank_span_singleton hη0]; omega
  apply hη0
  apply lemmaH (Hr L 0) (fun w hw => (mem_Hr.1 hw).1) hη
  intro w hw
  rw [← hspan] at hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have := (Hr L 0).smul_mem c hsq
  convert this using 1
  funext l; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem zr_of_K {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (hdim : finrank ℂ L = 6) (hsig : sig L = 6)
    (hK : ∀ i, ∀ x ∈ Kr L i, ∀ r, rs x r = 0) : ∀ t ∈ L, ∀ r, rs t r = 0 := by
  have hle : (Kr L 0 ⊔ Kr L 1 ⊔ Kr L 2 : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) ≤ L :=
    sup_le (sup_le inf_le_left inf_le_left) inf_le_left
  have heq : (Kr L 0 ⊔ Kr L 1 ⊔ Kr L 2 : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = L :=
    Submodule.eq_of_le_of_finrank_eq hle (by unfold sig at hsig; omega)
  intro t ht r
  rw [← heq] at ht
  obtain ⟨ab, hab, c, hc, rfl⟩ := Submodule.mem_sup.1 ht
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hab
  rw [rs_add, rs_add, hK 0 a ha r, hK 1 b hb r, hK 2 c hc r]; ring

end PEqualNP.Outside.L_gct_350.T2

namespace PEqualNP.Outside.L_gct_350.T1

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem fin3 {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : Fin 3) :
    p = i ∨ p = j ∨ p = k := by
  rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_cases p <;> decide

theorem ext3 {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Fin 3 × Fin 5 → ℂ}
    (hi : ∀ l, x (i, l) = 0) (hj : ∀ l, x (j, l) = 0) (hk : ∀ l, x (k, l) = 0) : x = 0 := by
  funext ⟨p, l⟩
  rcases fin3 hij hik hjk p with rfl | rfl | rfl
  · exact hi l
  · exact hj l
  · exact hk l

theorem five_cover : ∀ a b c d e l : Fin 5, a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d →
    b ≠ e → c ≠ d → c ≠ e → d ≠ e → l = a ∨ l = b ∨ l = c ∨ l = d ∨ l = e := by
  intro a b c d e l; omega

theorem Qf_K {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Fin 3 × Fin 5 → ℂ} (hx : x ∈ Kr L i)
    (l : Fin 5) :
    Qf (fun m => x (j, m)) (fun m => x (k, m)) l
      = rs x j * (x (j, l) - x (k, l)) + 2 * x (j, l) * x (k, l) := by
  obtain ⟨h1, h2⟩ := e12_K he hij hik hjk (mem_Kr.1 hx).1 (mem_Kr.1 hx).2
  rw [Qf_eq]
  have hB : rs x k = -rs x j := by linear_combination h1
  have hD : dot x j k = rs x j * rs x k := by linear_combination -h2
  rw [hD, hB]; ring

def rsMap (j : Fin 3) : (Fin 3 × Fin 5 → ℂ) →ₗ[ℂ] ℂ where
  toFun t := rs t j
  map_add' x y := rs_add x y j
  map_smul' c x := by simp only [RingHom.id_apply, smul_eq_mul]; exact rs_smul' c x j

theorem finrank_cut (K : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) (f : (Fin 3 × Fin 5 → ℂ) →ₗ[ℂ] ℂ) :
    finrank ℂ K ≤ finrank ℂ (K ⊓ LinearMap.ker f : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq K (LinearMap.ker f)
  have h2 := Submodule.finrank_le (K ⊔ LinearMap.ker f)
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  have h4 := Submodule.finrank_le (LinearMap.range f)
  have hV : finrank ℂ (Fin 3 × Fin 5 → ℂ) = 15 := by simp
  rw [Module.finrank_self] at h4
  omega

theorem det_core (a0 a1 a2 b0 b1 b2 c L00 L01 L02 L11 L12 L22 : ℂ)
    (g00 : a0 - b0 + 2 * a0 * b0 = c * L00)
    (g01 : a1 - b1 + 2 * (a0 * b1 + a1 * b0) = 2 * (c * L01))
    (g02 : a2 - b2 + 2 * (a0 * b2 + a2 * b0) = 2 * (c * L02))
    (g11 : 2 * a1 * b1 = c * L11)
    (g12 : 2 * (a1 * b2 + a2 * b1) = 2 * (c * L12))
    (g22 : 2 * a2 * b2 = c * L22) :
    c ^ 2 * (c * (L00 * (L11 * L22 - L12 ^ 2) - (L01 ^ 2 * L22 - 2 * L01 * L02 * L12
      + L02 ^ 2 * L11)) - (L11 * L22 - L12 ^ 2) / 2) = 0 := by
  have e : c ^ 2 * (c * (L00 * (L11 * L22 - L12 ^ 2) - (L01 ^ 2 * L22 - 2 * L01 * L02 * L12
      + L02 ^ 2 * L11)) - (L11 * L22 - L12 ^ 2) / 2)
      = (c * L00 - 1 / 2) * ((c * L11) * (c * L22) - (c * L12) ^ 2)
        - (c * L01) * ((c * L01) * (c * L22) - (c * L12) * (c * L02))
        + (c * L02) * ((c * L01) * (c * L12) - (c * L11) * (c * L02)) := by ring
  have e01 : c * L01 = (a1 - b1 + 2 * (a0 * b1 + a1 * b0)) / 2 := by
    linear_combination (-1/2 : ℂ) * g01
  have e02 : c * L02 = (a2 - b2 + 2 * (a0 * b2 + a2 * b0)) / 2 := by
    linear_combination (-1/2 : ℂ) * g02
  have e12 : c * L12 = (a1 * b2 + a2 * b1) := by linear_combination (-1/2 : ℂ) * g12
  rw [e, ← g00, ← g11, ← g22, e01, e02, e12]
  ring

theorem rad_core (a0 a1 a2 b0 b1 b2 c L00 L01 L02 L11 L12 L22 : ℂ)
    (g00 : a0 - b0 + 2 * a0 * b0 = c * L00)
    (g01 : a1 - b1 + 2 * (a0 * b1 + a1 * b0) = 2 * (c * L01))
    (g02 : a2 - b2 + 2 * (a0 * b2 + a2 * b0) = 2 * (c * L02))
    (g11 : 2 * a1 * b1 = c * L11)
    (g12 : 2 * (a1 * b2 + a2 * b1) = 2 * (c * L12))
    (g22 : 2 * a2 * b2 = c * L22)
    (hY : L11 * L22 - L12 ^ 2 = 0) (hmn : L02 * L11 - L01 * L12 = 0) (hL : L11 ≠ 0) :
    -L12 * a1 + L11 * a2 = 0 ∧ -L12 * b1 + L11 * b2 = 0 := by
  have eq0 : (a0 - 1/2) * (-L12 * b1 + L11 * b2) + (b0 + 1/2) * (-L12 * a1 + L11 * a2) = 0 := by
    linear_combination (-L12/2) * g01 + (L11/2) * g02 + c * hmn
  have eq1 : a1 * (-L12 * b1 + L11 * b2) + b1 * (-L12 * a1 + L11 * a2) = 0 := by
    linear_combination (-L12) * g11 + (L11/2) * g12
  have eq2 : a2 * (-L12 * b1 + L11 * b2) + b2 * (-L12 * a1 + L11 * a2) = 0 := by
    linear_combination (-L12/2) * g12 + L11 * g22 + c * hY
  have hPR : (-L12 * a1 + L11 * a2) * (-L12 * b1 + L11 * b2) = 0 := by
    linear_combination (-L12 * eq1 + L11 * eq2) / 2
  rcases mul_eq_zero.1 hPR with hP | hR
  · refine ⟨hP, ?_⟩
    by_contra hR
    rw [hP, mul_zero, add_zero] at eq0 eq1
    have ha0 : a0 - 1/2 = 0 := (mul_eq_zero.1 eq0).resolve_right hR
    have ha1 : a1 = 0 := (mul_eq_zero.1 eq1).resolve_right hR
    rw [ha1] at g11
    have hc : c = 0 := by
      have : c * L11 = 0 := by linear_combination -g11
      exact (mul_eq_zero.1 this).resolve_right hL
    rw [hc] at g00
    have : (1:ℂ)/2 = 0 := by linear_combination g00 - (1 + 2 * b0) * ha0
    norm_num at this
  · refine ⟨?_, hR⟩
    by_contra hP
    rw [hR, mul_zero, zero_add] at eq0 eq1
    have hb0 : b0 + 1/2 = 0 := (mul_eq_zero.1 eq0).resolve_right hP
    have hb1 : b1 = 0 := (mul_eq_zero.1 eq1).resolve_right hP
    rw [hb1] at g11
    have hc : c = 0 := by
      have : c * L11 = 0 := by linear_combination -g11
      exact (mul_eq_zero.1 this).resolve_right hL
    rw [hc] at g00
    have : (1:ℂ)/2 = 0 := by linear_combination g00 - (2 * a0 - 1) * hb0
    norm_num at this

theorem two_vals (eta : Fin 5 → ℂ) (h0 : eta ≠ 0) (hs : ∑ l, eta l = 0) :
    ∃ l1 l2, eta l1 ≠ 0 ∧ eta l2 ≠ 0 ∧ eta l1 ≠ eta l2 := by
  obtain ⟨l1, hl1⟩ : ∃ l, eta l ≠ 0 := by
    by_contra h; push_neg at h; exact h0 (funext h)
  by_contra hcon
  push_neg at hcon
  have hsum : ∑ l, eta l = ∑ l, (if eta l = 0 then (0:ℂ) else eta l1) := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    split_ifs with h
    · exact h
    · exact hcon l l1 h hl1
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul] at hs
  rcases mul_eq_zero.1 hs with h | h
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    exact h (Finset.mem_univ l1) hl1
  · exact hl1 h

noncomputable def Hl (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) (i : Fin 3) : Submodule ℂ (Fin 5 → ℂ) :=
  dotForm.orthogonal (Ur L i ⊔ Submodule.span ℂ {fun _ => (1 : ℂ)})

theorem mem_Hl {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i : Fin 3} {y : Fin 5 → ℂ} :
    y ∈ Hl L i ↔ (∑ l, y l = 0 ∧ ∀ u ∈ Ur L i, ∑ l, u l * y l = 0) := by
  unfold Hl
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    refine ⟨?_, fun u hu => ?_⟩
    · have := h (fun _ => (1 : ℂ))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      simpa [dotForm_apply] using this
    · exact h u (Submodule.mem_sup_left hu)
  · rintro ⟨h1, h2⟩ n hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hn
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    show dotForm _ y = 0
    simp only [dotForm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, add_mul,
      Finset.sum_add_distrib]
    rw [← Finset.mul_sum, h1, mul_zero, add_zero]
    exact h2 a ha

theorem finrank_Hl {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (i : Fin 3) : finrank ℂ (Hl L i) + 2 = finrank ℂ (Kr L i) := by
  have hL := (hyp_iff L).2 he
  set one : Fin 5 → ℂ := fun _ => 1 with hone_def
  have hone : one ≠ 0 := by intro h; have := congrFun h 0; simp [one] at this
  have hnot : one ∉ Ur L i := by
    rintro ⟨t, ht, hti⟩
    exact no_row_one L hL t ht i (fun j => congrFun hti j)
  have hdisj : Ur L i ⊓ Submodule.span ℂ {one} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hone).2 hnot)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Ur L i) (Submodule.span ℂ {one})
  rw [hdisj, finrank_bot, finrank_span_singleton hone] at hsum
  have hp := dot_perp_dim (Ur L i ⊔ Submodule.span ℂ {one})
  have hr := rho_add_k L i
  have hH : Hl L i = dotForm.orthogonal (Ur L i ⊔ Submodule.span ℂ {one}) := rfl
  rw [hH]
  omega

theorem rho3_eta {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i : Fin 3} (hk3 : finrank ℂ (Kr L i) = 3) :
    ∃ eta : Fin 5 → ℂ, eta ≠ 0 ∧ ∑ l, eta l = 0 ∧ (∀ u ∈ Ur L i, ∑ l, u l * eta l = 0) ∧
      ∀ q : Fin 5 → ℂ, ∑ l, q l = 0 → (∀ u ∈ Ur L i, ∑ l, u l * q l = 0) →
        ∃ c : ℂ, q = c • eta := by
  have h1 : finrank ℂ (Hl L i) = 1 := by have := finrank_Hl he hdim i; omega
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 h1
  refine ⟨(v : Fin 5 → ℂ), fun h => hv0 (Subtype.ext h), (mem_Hl.1 v.2).1, (mem_Hl.1 v.2).2, ?_⟩
  intro q hq1 hqU
  obtain ⟨c, hc⟩ := hv ⟨q, mem_Hl.2 ⟨hq1, hqU⟩⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm

theorem rho3_line {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk3 : finrank ℂ (Kr L i) = 3)
    {eta : Fin 5 → ℂ} (heta : eta ≠ 0 ∧ ∑ l, eta l = 0 ∧ (∀ u ∈ Ur L i, ∑ l, u l * eta l = 0) ∧
      ∀ q : Fin 5 → ℂ, ∑ l, q l = 0 → (∀ u ∈ Ur L i, ∑ l, u l * q l = 0) →
        ∃ c : ℂ, q = c • eta) :
    ∀ x ∈ Kr L i, ∃ c : ℂ, ∀ l, Qf (fun m => x (j, m)) (fun m => x (k, m)) l = c * eta l := by
  intro x hx
  obtain ⟨hxL, hx0⟩ := mem_Kr.1 hx
  obtain ⟨c, hc⟩ := heta.2.2.2 (fun l => Qf (fun m => x (j, m)) (fun m => x (k, m)) l)
    (T5_one he hij hik hjk hxL hx0) (by
      rintro u ⟨v, hv, rfl⟩
      exact T5 he hij hik hjk hxL hx0 hv)
  exact ⟨c, fun l => by simpa using congrFun hc l⟩

theorem count2 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {K : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (hK : K ≤ Kr L i) (h2 : 2 ≤ finrank ℂ K)
    (hs : ∀ x ∈ K, rs x j = 0 ∧ rs x k = 0)
    (hcol : ∀ l, (∀ x ∈ K, x (j, l) = 0) ∨ (∀ x ∈ K, x (k, l) = 0))
    (l0 : Fin 5) (hl0 : ∀ x ∈ K, x (j, l0) = 0 ∧ x (k, l0) = 0) :
    2 ≤ finrank ℂ (Sr L j) + finrank ℂ (Sr L k) := by
  by_cases hJ : ∀ x ∈ K, ∀ l, x (j, l) = 0
  · have hle : K ≤ Kr L i ⊓ Kr L j := fun x hx =>
      ⟨hK hx, mem_Kr.2 ⟨(mem_Kr.1 (hK hx)).1, hJ x hx⟩⟩
    have := Submodule.finrank_mono hle
    rw [finrank_KK (Ne.symm hik) (Ne.symm hjk) hij] at this
    omega
  by_cases hKk : ∀ x ∈ K, ∀ l, x (k, l) = 0
  · have hle : K ≤ Kr L i ⊓ Kr L k := fun x hx =>
      ⟨hK hx, mem_Kr.2 ⟨(mem_Kr.1 (hK hx)).1, hKk x hx⟩⟩
    have := Submodule.finrank_mono hle
    rw [finrank_KK (Ne.symm hij) hjk hik] at this
    omega
  push_neg at hJ hKk
  obtain ⟨x, hx, a, hxa⟩ := hJ
  obtain ⟨y, hy, b, hyb⟩ := hKk
  have hxr : (fun l => x (j, l)) ≠ 0 := fun h => hxa (congrFun h a)
  have hyr : (fun l => y (k, l)) ≠ 0 := fun h => hyb (congrFun h b)
  obtain ⟨a1, a2, ha12, ha1, ha2⟩ := two_supp _ hxr (hs x hx).1
  obtain ⟨b1, b2, hb12, hb1, hb2⟩ := two_supp _ hyr (hs y hy).2
  have dk : ∀ l, x (j, l) ≠ 0 → ∀ w ∈ K, w (k, l) = 0 := fun l h =>
    (hcol l).resolve_left (fun h' => h (h' x hx))
  have dj : ∀ l, y (k, l) ≠ 0 → ∀ w ∈ K, w (j, l) = 0 := fun l h =>
    (hcol l).resolve_right (fun h' => h (h' y hy))
  have n11 : a1 ≠ b1 := by rintro rfl; exact ha1 (dj _ hb1 x hx)
  have n12 : a1 ≠ b2 := by rintro rfl; exact ha1 (dj _ hb2 x hx)
  have n21 : a2 ≠ b1 := by rintro rfl; exact ha2 (dj _ hb1 x hx)
  have n22 : a2 ≠ b2 := by rintro rfl; exact ha2 (dj _ hb2 x hx)
  have m1 : a1 ≠ l0 := by rintro rfl; exact ha1 (hl0 x hx).1
  have m2 : a2 ≠ l0 := by rintro rfl; exact ha2 (hl0 x hx).1
  have m3 : b1 ≠ l0 := by rintro rfl; exact hb1 (hl0 y hy).2
  have m4 : b2 ≠ l0 := by rintro rfl; exact hb2 (hl0 y hy).2
  have cover := fun l => five_cover a1 a2 b1 b2 l0 l ha12 n11 n12 m1 n21 n22 m2 hb12 m3 m4
  obtain ⟨w, hwK, hw0, hwj⟩ := kill_row h2 j (fun w hw => (hs w hw).1) a1 a2 (by
    intro w hw l hla hlb
    rcases cover l with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hla
    · exact absurd rfl hlb
    · exact dj _ hb1 w hw
    · exact dj _ hb2 w hw
    · exact (hl0 w hw).1)
  obtain ⟨w', hwK', hw0', hwk'⟩ := kill_row h2 k (fun w hw => (hs w hw).2) b1 b2 (by
    intro w hw l hla hlb
    rcases cover l with rfl | rfl | rfl | rfl | rfl
    · exact dk _ ha1 w hw
    · exact dk _ ha2 w hw
    · exact absurd rfl hla
    · exact absurd rfl hlb
    · exact (hl0 w hw).2)
  have hSk : Sr L k ≠ ⊥ := Sr_ne_bot_of hik hij (Ne.symm hjk) (mem_Kr.1 (hK hwK)).1 hw0
    (mem_Kr.1 (hK hwK)).2 hwj
  have hSj : Sr L j ≠ ⊥ := Sr_ne_bot_of hij hik hjk (mem_Kr.1 (hK hwK')).1 hw0'
    (mem_Kr.1 (hK hwK')).2 hwk'
  have e1 : finrank ℂ (Sr L k) ≠ 0 := fun h => hSk (Submodule.finrank_eq_zero.1 h)
  have e2 : finrank ℂ (Sr L j) ≠ 0 := fun h => hSj (Submodule.finrank_eq_zero.1 h)
  omega

theorem caseII_bundle {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk3 : finrank ℂ (Kr L i) = 3)
    {x1 : Fin 3 × Fin 5 → ℂ} (hx1 : x1 ∈ Kr L i) (hA1 : rs x1 j ≠ 0) :
    ∃ x0 ∈ Kr L i, rs x0 j = 1 ∧
      (∀ y ∈ Kr L i, rs y j = 0 → ∀ l, Qf (fun m => y (j, m)) (fun m => y (k, m)) l = 0) ∧
      (∀ y ∈ Kr L i, rs y j = 0 → ∀ l,
        y (j, l) - y (k, l) + 2 * (x0 (j, l) * y (k, l) + y (j, l) * x0 (k, l)) = 0) ∧
      (∀ l, (∀ y ∈ Kr L i, rs y j = 0 → y (j, l) = 0) ∨
        (∀ y ∈ Kr L i, rs y j = 0 → y (k, l) = 0)) ∧
      (∃ l0, ∀ y ∈ Kr L i, rs y j = 0 → y (j, l0) = 0 ∧ y (k, l0) = 0) ∧
      (∃ eta : Fin 5 → ℂ, eta ≠ 0 ∧ ∑ l, eta l = 0 ∧ (∀ u ∈ Ur L i, ∑ l, u l * eta l = 0) ∧
        ∃ L00 : ℂ, ∀ l, x0 (j, l) - x0 (k, l) + 2 * x0 (j, l) * x0 (k, l) = L00 * eta l) := by
  obtain ⟨eta, heta⟩ := rho3_eta he hdim hk3
  have hline := rho3_line he hdim hij hik hjk hk3 heta
  obtain ⟨heta0, hetas, hetaU, -⟩ := heta
  set x0 : Fin 3 × Fin 5 → ℂ := (rs x1 j)⁻¹ • x1 with hx0def
  have hx0 : x0 ∈ Kr L i := Submodule.smul_mem _ _ hx1
  have hA0 : rs x0 j = 1 := by rw [hx0def, rs_smul', inv_mul_cancel₀ hA1]
  have hpt : ∀ x ∈ Kr L i, ∃ c : ℂ, ∀ l,
      rs x j * (x (j, l) - x (k, l)) + 2 * x (j, l) * x (k, l) = c * eta l := by
    intro x hx
    obtain ⟨c, hc⟩ := hline x hx
    exact ⟨c, fun l => by rw [← Qf_K he hij hik hjk hx l]; exact hc l⟩
  obtain ⟨L00, q0⟩ := hpt x0 hx0
  rw [hA0] at q0
  set K' : Submodule ℂ (Fin 3 × Fin 5 → ℂ) := Kr L i ⊓ LinearMap.ker (rsMap j) with hK'def
  have memK' : ∀ {y : Fin 3 × Fin 5 → ℂ}, y ∈ K' ↔ y ∈ Kr L i ∧ rs y j = 0 := by
    intro y; rw [hK'def, Submodule.mem_inf, LinearMap.mem_ker]; exact Iff.rfl
  have hK'le : K' ≤ Kr L i := inf_le_left
  have hK'2 : 2 ≤ finrank ℂ K' := by
    have h := finrank_cut (Kr L i) (rsMap j)
    have : finrank ℂ K' = finrank ℂ (Kr L i ⊓ LinearMap.ker (rsMap j) : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) := rfl
    omega
  have partner : ∀ y ∈ K', y ≠ 0 → ∃ y2 ∈ K', y2 ∉ Submodule.span ℂ {y} := by
    intro y _ hy0
    have hnle : ¬ K' ≤ Submodule.span ℂ {y} := by
      intro hle
      have := Submodule.finrank_mono hle
      rw [finrank_span_singleton hy0] at this
      omega
    exact SetLike.not_le_iff_exists.1 hnle

  have hQ' : ∀ y ∈ K', ∀ l, Qf (fun m => y (j, m)) (fun m => y (k, m)) l = 0 := by
    intro y hy
    obtain ⟨hyK, hAy⟩ := memK'.1 hy
    by_cases hy0 : y = 0
    · subst hy0; intro l; simp [Qf]
    obtain ⟨y2, hy2, hy2n⟩ := partner y hy hy0
    obtain ⟨hy2K, hAy2⟩ := memK'.1 hy2
    obtain ⟨L11, q1⟩ := hpt y hyK
    obtain ⟨L22, q2⟩ := hpt y2 hy2K
    obtain ⟨M01, q01⟩ := hpt (x0 + y) (add_mem hx0 hyK)
    obtain ⟨M02, q02⟩ := hpt (x0 + y2) (add_mem hx0 hy2K)
    obtain ⟨M12, q12⟩ := hpt (y + y2) (add_mem hyK hy2K)
    simp only [rs_add, Pi.add_apply, hA0, hAy, hAy2] at q1 q2 q01 q02 q12
    obtain ⟨L01, hL01⟩ : ∃ L01 : ℂ, L01 = (M01 - L00 - L11) / 2 := ⟨_, rfl⟩
    obtain ⟨L02, hL02⟩ : ∃ L02 : ℂ, L02 = (M02 - L00 - L22) / 2 := ⟨_, rfl⟩
    obtain ⟨L12, hL12⟩ : ∃ L12 : ℂ, L12 = (M12 - L11 - L22) / 2 := ⟨_, rfl⟩
    have G : ∀ l,
        (x0 (j, l) - x0 (k, l) + 2 * x0 (j, l) * x0 (k, l) = eta l * L00) ∧
        (y (j, l) - y (k, l) + 2 * (x0 (j, l) * y (k, l) + y (j, l) * x0 (k, l))
          = 2 * (eta l * L01)) ∧
        (y2 (j, l) - y2 (k, l) + 2 * (x0 (j, l) * y2 (k, l) + y2 (j, l) * x0 (k, l))
          = 2 * (eta l * L02)) ∧
        (2 * y (j, l) * y (k, l) = eta l * L11) ∧
        (2 * (y (j, l) * y2 (k, l) + y2 (j, l) * y (k, l)) = 2 * (eta l * L12)) ∧
        (2 * y2 (j, l) * y2 (k, l) = eta l * L22) := by
      intro l
      have a0 := q0 l; have a1 := q1 l; have a2 := q2 l
      have a01 := q01 l; have a02 := q02 l; have a12 := q12 l
      rw [hL01, hL02, hL12]
      exact ⟨by linear_combination a0, by linear_combination a01 - a0 - a1,
        by linear_combination a02 - a0 - a2, by linear_combination a1,
        by linear_combination a12 - a1 - a2, by linear_combination a2⟩
    obtain ⟨l1, l2, hc1, hc2, hc12⟩ := two_vals eta heta0 hetas
    have D1 := det_core _ _ _ _ _ _ _ _ _ _ _ _ _ (G l1).1 (G l1).2.1 (G l1).2.2.1
      (G l1).2.2.2.1 (G l1).2.2.2.2.1 (G l1).2.2.2.2.2
    have D2 := det_core _ _ _ _ _ _ _ _ _ _ _ _ _ (G l2).1 (G l2).2.1 (G l2).2.2.1
      (G l2).2.2.2.1 (G l2).2.2.2.2.1 (G l2).2.2.2.2.2
    have e1 := (mul_eq_zero.1 D1).resolve_left (pow_ne_zero 2 hc1)
    have e2 := (mul_eq_zero.1 D2).resolve_left (pow_ne_zero 2 hc2)
    have hX0 : L00 * (L11 * L22 - L12 ^ 2) - (L01 ^ 2 * L22 - 2 * L01 * L02 * L12
        + L02 ^ 2 * L11) = 0 := by
      have : (eta l1 - eta l2) * (L00 * (L11 * L22 - L12 ^ 2) - (L01 ^ 2 * L22
          - 2 * L01 * L02 * L12 + L02 ^ 2 * L11)) = 0 := by linear_combination e1 - e2
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc12)
    have hY0 : L11 * L22 - L12 ^ 2 = 0 := by linear_combination -2 * e1 + 2 * eta l1 * hX0
    have hS : (L02 * L11 - L01 * L12) ^ 2 = 0 := by
      linear_combination (L11 * L00 - L01 ^ 2) * hY0 - L11 * hX0
    have hmn : L02 * L11 - L01 * L12 = 0 := (pow_eq_zero_iff two_ne_zero).1 hS
    have hL11 : L11 = 0 := by
      by_contra hL
      have hw : ∀ l, -L12 * y (j, l) + L11 * y2 (j, l) = 0 ∧
          -L12 * y (k, l) + L11 * y2 (k, l) = 0 := fun l =>
        rad_core _ _ _ _ _ _ _ _ _ _ _ _ _ (G l).1 (G l).2.1 (G l).2.2.1
          (G l).2.2.2.1 (G l).2.2.2.2.1 (G l).2.2.2.2.2 hY0 hmn hL
      have hz : (-L12) • y + L11 • y2 = 0 := ext3 hij hik hjk
        (fun l => by
          show (-L12) * y (i, l) + L11 * y2 (i, l) = 0
          rw [(mem_Kr.1 hyK).2 l, (mem_Kr.1 hy2K).2 l]; ring)
        (fun l => (hw l).1) (fun l => (hw l).2)
      apply hy2n
      rw [Submodule.mem_span_singleton]
      refine ⟨L12 / L11, ?_⟩
      funext p
      have := congrFun hz p
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_eq_iff hL]
      linear_combination -this
    intro l
    rw [Qf_K he hij hik hjk hyK l, hAy]
    linear_combination q1 l + eta l * hL11

  obtain ⟨hAB', -, hcol⟩ := lemma2n he hij hik hjk hK'le hQ' hK'2

  have hmu : ∀ y ∈ K', ∃ μ : ℂ, ∀ l,
      y (j, l) - y (k, l) + 2 * (x0 (j, l) * y (k, l) + y (j, l) * x0 (k, l)) = μ * eta l := by
    intro y hy
    obtain ⟨hyK, hAy⟩ := memK'.1 hy
    obtain ⟨M, qM⟩ := hpt (x0 + y) (add_mem hx0 hyK)
    refine ⟨M - L00, fun l => ?_⟩
    have a := qM l
    have b := q0 l
    have c := hQ' y hy l
    rw [Qf_K he hij hik hjk hyK l, hAy] at c
    simp only [rs_add, Pi.add_apply, hA0, hAy] at a
    linear_combination a - b - c
  have hmu0 : ∀ y ∈ K', ∀ l,
      y (j, l) - y (k, l) + 2 * (x0 (j, l) * y (k, l) + y (j, l) * x0 (k, l)) = 0 := by
    intro y hy
    obtain ⟨μ, hμ⟩ := hmu y hy
    suffices hμ0 : μ = 0 by intro l; rw [hμ l, hμ0, zero_mul]
    by_contra hμne
    have hy0 : y ≠ 0 := by
      rintro rfl
      apply heta0
      funext l
      have h' : μ * eta l = 0 := by
        have := hμ l
        simp only [Pi.zero_apply] at this
        linear_combination -this
      exact (mul_eq_zero.1 h').resolve_left hμne
    obtain ⟨y', hy', hy'n⟩ := partner y hy hy0
    obtain ⟨μ', hμ'⟩ := hmu y' hy'
    set z : Fin 3 × Fin 5 → ℂ := μ • y' - μ' • y with hz
    have hzK : z ∈ K' := sub_mem (Submodule.smul_mem _ _ hy') (Submodule.smul_mem _ _ hy)
    have hzl : ∀ l, z (j, l) - z (k, l) + 2 * (x0 (j, l) * z (k, l) + z (j, l) * x0 (k, l)) = 0 := by
      intro l
      simp only [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination μ * hμ' l - μ' * hμ l
    have hzz : ∀ l, z (j, l) = 0 ∧ z (k, l) = 0 := by
      intro l
      have e0 := q0 l
      have ez := hzl l
      have ey := hμ l
      rcases hcol l with hu | hv
      · have hzj : z (j, l) = 0 := hu z hzK
        have hyj : y (j, l) = 0 := hu y hy
        refine ⟨hzj, ?_⟩
        rw [hzj] at ez
        rw [hyj] at ey
        have h1 : (2 * x0 (j, l) - 1) * z (k, l) = 0 := by linear_combination ez
        rcases mul_eq_zero.1 h1 with h | h
        · exfalso
          have h2 : μ * eta l = 0 := by linear_combination -ey + y (k, l) * h
          have h3 : eta l = 0 := (mul_eq_zero.1 h2).resolve_left hμne
          have : (1:ℂ) / 2 = 0 := by
            linear_combination e0 + L00 * h3 - (1 + 2 * x0 (k, l)) / 2 * h
          norm_num at this
        · exact h
      · have hzk : z (k, l) = 0 := hv z hzK
        have hyk : y (k, l) = 0 := hv y hy
        refine ⟨?_, hzk⟩
        rw [hzk] at ez
        rw [hyk] at ey
        have h1 : (1 + 2 * x0 (k, l)) * z (j, l) = 0 := by linear_combination ez
        rcases mul_eq_zero.1 h1 with h | h
        · exfalso
          have h2 : μ * eta l = 0 := by linear_combination -ey + y (j, l) * h
          have h3 : eta l = 0 := (mul_eq_zero.1 h2).resolve_left hμne
          have : (1:ℂ) / 2 = 0 := by
            linear_combination e0 + L00 * h3 - (2 * x0 (j, l) - 1) / 2 * h
          norm_num at this
        · exact h
    have hz0 : z = 0 := ext3 hij hik hjk (fun l => (mem_Kr.1 (hK'le hzK)).2 l)
      (fun l => (hzz l).1) (fun l => (hzz l).2)
    apply hy'n
    rw [Submodule.mem_span_singleton]
    refine ⟨μ' / μ, ?_⟩
    funext p
    have := congrFun hz0 p
    simp only [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hμne]
    linear_combination -this

  obtain ⟨l0, hl0⟩ : ∃ l0, eta l0 * L00 ≠ 1 / 2 := by
    by_contra h
    push_neg at h
    have : (5:ℂ) / 2 = 0 := by
      simp only [Fin.sum_univ_five] at hetas
      linear_combination L00 * hetas - (h 0 + h 1 + h 2 + h 3 + h 4)
    norm_num at this
  have hdead : ∀ y ∈ K', y (j, l0) = 0 ∧ y (k, l0) = 0 := by
    intro y hy
    have e0 := q0 l0
    have em := hmu0 y hy l0
    have eq := hQ' y hy l0
    rw [Qf_K he hij hik hjk (hK'le hy) l0, (memK'.1 hy).2] at eq
    have hne : (2 * x0 (j, l0) - 1) * (2 * x0 (k, l0) + 1) ≠ 0 := by
      intro h0; apply hl0; linear_combination h0 / 2 - e0
    have huv : y (j, l0) * y (k, l0) = 0 := by linear_combination eq / 2
    rcases mul_eq_zero.1 huv with hu | hv
    · refine ⟨hu, ?_⟩
      rw [hu] at em
      have : (2 * x0 (j, l0) - 1) * y (k, l0) = 0 := by linear_combination em
      exact (mul_eq_zero.1 this).resolve_left (left_ne_zero_of_mul hne)
    · refine ⟨?_, hv⟩
      rw [hv] at em
      have : (2 * x0 (k, l0) + 1) * y (j, l0) = 0 := by linear_combination em
      exact (mul_eq_zero.1 this).resolve_left (right_ne_zero_of_mul hne)
  refine ⟨x0, hx0, hA0, fun y hy hAy => hQ' y (memK'.2 ⟨hy, hAy⟩),
    fun y hy hAy => hmu0 y (memK'.2 ⟨hy, hAy⟩), fun l => ?_, ⟨l0,
    fun y hy hAy => hdead y (memK'.2 ⟨hy, hAy⟩)⟩, eta, heta0, hetas, hetaU, L00,
    fun l => by linear_combination q0 l⟩
  rcases hcol l with h | h
  · exact Or.inl (fun y hy hAy => h y (memK'.2 ⟨hy, hAy⟩))
  · exact Or.inr (fun y hy hAy => h y (memK'.2 ⟨hy, hAy⟩))

theorem lemma3n {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk3 : finrank ℂ (Kr L i) = 3) :
    (∀ x ∈ Kr L i, rs x j = 0 ∧ rs x k = 0) ∨ 2 ≤ finrank ℂ (Sr L j) + finrank ℂ (Sr L k) := by
  by_cases hA : ∀ x ∈ Kr L i, rs x j = 0
  · left
    intro x hx
    obtain ⟨h1, -⟩ := e12_K he hij hik hjk (mem_Kr.1 hx).1 (mem_Kr.1 hx).2
    exact ⟨hA x hx, by linear_combination h1 - hA x hx⟩
  right
  push_neg at hA
  obtain ⟨x1, hx1, hA1⟩ := hA
  obtain ⟨x0, hx0, hA0, -, -, hcol, ⟨l0, hdead⟩, -⟩ := caseII_bundle he hdim hij hik hjk hk3 hx1 hA1
  set K' : Submodule ℂ (Fin 3 × Fin 5 → ℂ) := Kr L i ⊓ LinearMap.ker (rsMap j) with hK'def
  have memK' : ∀ {y : Fin 3 × Fin 5 → ℂ}, y ∈ K' ↔ y ∈ Kr L i ∧ rs y j = 0 := by
    intro y; rw [hK'def, Submodule.mem_inf, LinearMap.mem_ker]; exact Iff.rfl
  have hK'le : K' ≤ Kr L i := inf_le_left
  have hK'2 : 2 ≤ finrank ℂ K' := by
    have h := finrank_cut (Kr L i) (rsMap j)
    have : finrank ℂ K' = finrank ℂ (Kr L i ⊓ LinearMap.ker (rsMap j) : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) := rfl
    omega
  refine count2 hij hik hjk hK'le hK'2 ?_ ?_ l0 (fun y hy => hdead y (memK'.1 hy).1 (memK'.1 hy).2)
  · intro y hy
    obtain ⟨hyK, hAy⟩ := memK'.1 hy
    obtain ⟨h1, -⟩ := e12_K he hij hik hjk (mem_Kr.1 hyK).1 (mem_Kr.1 hyK).2
    exact ⟨hAy, by linear_combination h1 - hAy⟩
  · intro l
    rcases hcol l with h | h
    · exact Or.inl (fun y hy => h y (memK'.1 hy).1 (memK'.1 hy).2)
    · exact Or.inr (fun y hy => h y (memK'.1 hy).1 (memK'.1 hy).2)

theorem C1 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk3 : finrank ℂ (Kr L i) = 3)
    (hs : finrank ℂ (Sr L j) + finrank ℂ (Sr L k) ≤ 1) :
    ∀ x ∈ Kr L i, rs x j = 0 ∧ rs x k = 0 :=
  (lemma3n he hdim hij hik hjk hk3).resolve_right (by omega)

end PEqualNP.Outside.L_gct_350.T1

namespace PEqualNP.Outside.L_gct_350.T1

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found
  PEqualNP.Outside.L_gct_350.T2 Finset Module

theorem allrows {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Fin 3 × Fin 5 → ℂ}
    (hi : ∀ l, x (i, l) = 0) (hj : rs x j = 0) (hk : rs x k = 0) : ∀ r, rs x r = 0 := by
  intro r
  rcases fin3 hij hik hjk r with rfl | rfl | rfl
  · simp [rs, hi]
  · exact hj
  · exact hk

theorem zr_from_two {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hsi : finrank ℂ (Sr L i) = 0)
    (hkj : finrank ℂ (Kr L j) = 3) (hkk : finrank ℂ (Kr L k) = 3)
    (hzj : ∀ x ∈ Kr L j, ∀ r, rs x r = 0) (hzk : ∀ x ∈ Kr L k, ∀ r, rs x r = 0) : False := by
  have hsup : Kr L j ⊔ Kr L k = L := by
    apply Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Kr L j) (Kr L k)
    rw [finrank_KK hij hik hjk, hsi] at h1
    omega
  have hZ : ∀ t ∈ L, ∀ r, rs t r = 0 := by
    intro t ht r
    rw [← hsup] at ht
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 ht
    rw [rs_add, hzj a ha r, hzk b hb r, add_zero]
  exact zr3_S he hdim hZ hjk (Ne.symm hij) (Ne.symm hik) hkj hkk (Submodule.finrank_eq_zero.1 hsi)

theorem no_zr {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hkj : finrank ℂ (Kr L j) = 3) (hkk : finrank ℂ (Kr L k) = 3)
    (hsi : finrank ℂ (Sr L i) = 0) (hsj : finrank ℂ (Sr L j) ≤ 1) (hsk : finrank ℂ (Sr L k) ≤ 1) :
    False := by
  have cj := C1 he hdim (Ne.symm hij) hjk hik hkj (by omega)
  have ck := C1 he hdim (Ne.symm hik) (Ne.symm hjk) hij hkk (by omega)
  refine zr_from_two he hdim hij hik hjk hsi hkj hkk ?_ ?_
  · intro x hx
    exact allrows (Ne.symm hij) hjk hik (mem_Kr.1 hx).2 (cj x hx).1 (cj x hx).2
  · intro x hx
    exact allrows (Ne.symm hik) (Ne.symm hjk) hij (mem_Kr.1 hx).2 (ck x hx).1 (ck x hx).2

theorem no_zr_b0 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hkj : finrank ℂ (Kr L j) = 3) (hkk : finrank ℂ (Kr L k) = 3)
    (hsi : finrank ℂ (Sr L i) = 0) (hsk : finrank ℂ (Sr L k) ≤ 1)
    (hle : Kr L k ≤ Kr L i ⊔ Kr L j) : False := by
  have cj := C1 he hdim (Ne.symm hij) hjk hik hkj (by omega)
  have hzj : ∀ x ∈ Kr L j, ∀ r, rs x r = 0 := fun x hx =>
    allrows (Ne.symm hij) hjk hik (mem_Kr.1 hx).2 (cj x hx).1 (cj x hx).2
  refine zr_from_two he hdim hij hik hjk hsi hkj hkk hzj ?_
  intro v hv
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hle hv)
  have hsum : ∀ r, rs v r = rs a r + rs b r := fun r => by rw [← hab, rs_add]
  have hvk : rs v k = 0 := by simp [rs, (mem_Kr.1 hv).2]
  have hai : rs a i = 0 := by simp [rs, (mem_Kr.1 ha).2]
  have hak : rs a k = 0 := by have := hsum k; rw [hvk, hzj b hb k] at this; linear_combination -this
  have e := (he a (mem_Kr.1 ha).1).1
  rw [e1_row hij hik hjk] at e
  have haj : rs a j = 0 := by linear_combination e - hai - hak
  have hva : ∀ r, rs a r = 0 := allrows hij hik hjk (mem_Kr.1 ha).2 haj hak
  intro r
  rw [hsum r, hva r, hzj b hb r, add_zero]

end PEqualNP.Outside.L_gct_350.T1

namespace PEqualNP.Outside.L_gct_350.T1

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem exists_fifth : ∀ a b c d : Fin 5, ∃ e, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by decide

def ev (p : Fin 3 × Fin 5) : (Fin 3 × Fin 5 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 × Fin 5 => ℂ) p

theorem mem_ker_ev {p : Fin 3 × Fin 5} {x : Fin 3 × Fin 5 → ℂ} : x ∈ LinearMap.ker (ev p) ↔ x p = 0 :=
  Iff.rfl

theorem zero_of_single_supp (w : Fin 5 → ℂ) (hs : ∑ l, w l = 0) (c : Fin 5)
    (h : ∀ l, l ≠ c → w l = 0) : ∀ l, w l = 0 := by
  have hc : w c = 0 := by
    rw [Finset.sum_eq_single c (fun l _ hl => h l hl) (by simp)] at hs
    exact hs
  intro l
  by_cases hl : l = c
  · rw [hl]; exact hc
  · exact h l hl

theorem kill_one {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i r : Fin 3}
    {K : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (hK : K ≤ Kr L i) (hs : ∀ x ∈ K, rs x r = 0)
    (a b : Fin 5) (hab : ∀ x ∈ K, ∀ l, l ≠ a → l ≠ b → x (r, l) = 0) :
    finrank ℂ K ≤ finrank ℂ (Kr L i ⊓ Kr L r : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) + 1 := by
  have h1 := finrank_cut K (ev (r, a))
  have hle : (K ⊓ LinearMap.ker (ev (r, a)) : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) ≤ Kr L i ⊓ Kr L r := by
    rintro x ⟨hxK, hxa⟩
    replace hxa : x (r, a) = 0 := hxa
    refine ⟨hK hxK, mem_Kr.2 ⟨(mem_Kr.1 (hK hxK)).1, ?_⟩⟩
    apply zero_of_single_supp (fun l => x (r, l)) (hs x hxK) b
    intro l hlb
    by_cases hla : l = a
    · rw [hla]; exact hxa
    · exact hab x hxK l hla hlb
  have := Submodule.finrank_mono hle
  omega

theorem kill_two {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i r : Fin 3}
    {K : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (hK : K ≤ Kr L i) (hs : ∀ x ∈ K, rs x r = 0)
    (a b c : Fin 5) (hab : ∀ x ∈ K, ∀ l, l ≠ a → l ≠ b → l ≠ c → x (r, l) = 0) :
    finrank ℂ K ≤ finrank ℂ (Kr L i ⊓ Kr L r : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) + 2 := by
  have h1 := finrank_cut K (ev (r, a))
  have h2 := finrank_cut (K ⊓ LinearMap.ker (ev (r, a))) (ev (r, b))
  have hle : (K ⊓ LinearMap.ker (ev (r, a)) ⊓ LinearMap.ker (ev (r, b)) :
      Submodule ℂ (Fin 3 × Fin 5 → ℂ)) ≤ Kr L i ⊓ Kr L r := by
    rintro x ⟨⟨hxK, hxa⟩, hxb⟩
    replace hxa : x (r, a) = 0 := hxa
    replace hxb : x (r, b) = 0 := hxb
    refine ⟨hK hxK, mem_Kr.2 ⟨(mem_Kr.1 (hK hxK)).1, ?_⟩⟩
    apply zero_of_single_supp (fun l => x (r, l)) (hs x hxK) c
    intro l hlc
    by_cases hla : l = a
    · rw [hla]; exact hxa
    by_cases hlb : l = b
    · rw [hlb]; exact hxb
    exact hab x hxK l hla hlb hlc
  have := Submodule.finrank_mono hle
  omega

theorem C2 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk3 : finrank ℂ (Kr L i) = 3)
    (hQ : ∀ x ∈ Kr L i, ∀ l, Qf (fun m => x (j, m)) (fun m => x (k, m)) l = 0) :
    3 ≤ finrank ℂ (Sr L j) + finrank ℂ (Sr L k) := by
  obtain ⟨hs, -, hcol⟩ := lemma2n he hij hik hjk le_rfl hQ (by omega)
  have eK : finrank ℂ (Kr L i ⊓ Kr L j : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = finrank ℂ (Sr L k) :=
    finrank_KK (Ne.symm hik) (Ne.symm hjk) hij
  have eJ : finrank ℂ (Kr L i ⊓ Kr L k : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = finrank ℂ (Sr L j) :=
    finrank_KK (Ne.symm hij) hjk hik
  by_cases hJ : ∀ x ∈ Kr L i, ∀ l, x (j, l) = 0
  · have hle : Kr L i ≤ Kr L i ⊓ Kr L j := fun x hx =>
      ⟨hx, mem_Kr.2 ⟨(mem_Kr.1 hx).1, hJ x hx⟩⟩
    have := Submodule.finrank_mono hle
    omega
  by_cases hKk : ∀ x ∈ Kr L i, ∀ l, x (k, l) = 0
  · have hle : Kr L i ≤ Kr L i ⊓ Kr L k := fun x hx =>
      ⟨hx, mem_Kr.2 ⟨(mem_Kr.1 hx).1, hKk x hx⟩⟩
    have := Submodule.finrank_mono hle
    omega
  push_neg at hJ hKk
  obtain ⟨x, hx, a, hxa⟩ := hJ
  obtain ⟨y, hy, b, hyb⟩ := hKk
  have hxr : (fun l => x (j, l)) ≠ 0 := fun h => hxa (congrFun h a)
  have hyr : (fun l => y (k, l)) ≠ 0 := fun h => hyb (congrFun h b)
  obtain ⟨a1, a2, ha12, ha1, ha2⟩ := two_supp _ hxr (hs x hx).1
  obtain ⟨b1, b2, hb12, hb1, hb2⟩ := two_supp _ hyr (hs y hy).2
  have dk : ∀ l, x (j, l) ≠ 0 → ∀ w ∈ Kr L i, w (k, l) = 0 := fun l h =>
    (hcol l).resolve_left (fun h' => h (h' x hx))
  have dj : ∀ l, y (k, l) ≠ 0 → ∀ w ∈ Kr L i, w (j, l) = 0 := fun l h =>
    (hcol l).resolve_right (fun h' => h (h' y hy))
  have n11 : a1 ≠ b1 := by rintro rfl; exact ha1 (dj _ hb1 x hx)
  have n12 : a1 ≠ b2 := by rintro rfl; exact ha1 (dj _ hb2 x hx)
  have n21 : a2 ≠ b1 := by rintro rfl; exact ha2 (dj _ hb1 x hx)
  have n22 : a2 ≠ b2 := by rintro rfl; exact ha2 (dj _ hb2 x hx)
  obtain ⟨l5, m1, m2, m3, m4⟩ := exists_fifth a1 a2 b1 b2
  have cover := fun l => five_cover a1 a2 b1 b2 l5 l ha12 n11 n12 (Ne.symm m1) n21 n22
    (Ne.symm m2) hb12 (Ne.symm m3) (Ne.symm m4)
  rcases hcol l5 with h5 | h5
  ·
    have hA := kill_one (le_refl (Kr L i)) (fun w hw => (hs w hw).1) a1 a2 (by
      intro w hw l hla hlb
      rcases cover l with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hla
      · exact absurd rfl hlb
      · exact dj _ hb1 w hw
      · exact dj _ hb2 w hw
      · exact h5 w hw)
    have hB := kill_two (le_refl (Kr L i)) (fun w hw => (hs w hw).2) b1 b2 l5 (by
      intro w hw l hla hlb hlc
      rcases cover l with rfl | rfl | rfl | rfl | rfl
      · exact dk _ ha1 w hw
      · exact dk _ ha2 w hw
      · exact absurd rfl hla
      · exact absurd rfl hlb
      · exact absurd rfl hlc)
    omega
  ·
    have hA := kill_one (le_refl (Kr L i)) (fun w hw => (hs w hw).2) b1 b2 (by
      intro w hw l hla hlb
      rcases cover l with rfl | rfl | rfl | rfl | rfl
      · exact dk _ ha1 w hw
      · exact dk _ ha2 w hw
      · exact absurd rfl hla
      · exact absurd rfl hlb
      · exact h5 w hw)
    have hB := kill_two (le_refl (Kr L i)) (fun w hw => (hs w hw).1) a1 a2 l5 (by
      intro w hw l hla hlb hlc
      rcases cover l with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hla
      · exact absurd rfl hlb
      · exact dj _ hb1 w hw
      · exact dj _ hb2 w hw
      · exact absurd rfl hlc)
    omega

end PEqualNP.Outside.L_gct_350.T1

namespace PEqualNP.Outside.L_gct_350.T1

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem caseII {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk3 : finrank ℂ (Kr L i) = 3)
    (hII : ∃ x ∈ Kr L i, rs x j ≠ 0) :
    finrank ℂ (Sr L j) + finrank ℂ (Sr L k) = 2 ∧
    (∀ x ∈ Kr L i, rs x j = 0 → x ∈ (Kr L i ⊓ Kr L k) ⊔ (Kr L i ⊓ Kr L j)) ∧
    (∀ z ∈ Sr L j, ∀ l, z l ≠ 0 → ∀ x ∈ Kr L i, 2 * x (k, l) = rs x k) ∧
    (∀ z ∈ Sr L k, ∀ l, z l ≠ 0 → ∀ x ∈ Kr L i, 2 * x (j, l) = rs x j) := by
  obtain ⟨x1, hx1, hA1⟩ := hII
  obtain ⟨x0, hx0, hA0, -, hmu0, hcol, -, -⟩ := caseII_bundle he hdim hij hik hjk hk3 hx1 hA1
  have h2 := (lemma3n he hdim hij hik hjk hk3).resolve_left (fun h => hA1 (h x1 hx1).1)
  set K' : Submodule ℂ (Fin 3 × Fin 5 → ℂ) := Kr L i ⊓ LinearMap.ker (rsMap j) with hK'def
  have memK' : ∀ {y : Fin 3 × Fin 5 → ℂ}, y ∈ K' ↔ y ∈ Kr L i ∧ rs y j = 0 := by
    intro y; rw [hK'def, Submodule.mem_inf, LinearMap.mem_ker]; exact Iff.rfl

  have hlt : K' < Kr L i := lt_of_le_of_ne inf_le_left
    (fun h => hA1 (memK'.1 (by rw [h]; exact hx1)).2)
  have hK'3 := Submodule.finrank_lt_finrank_of_lt hlt

  set S : Submodule ℂ (Fin 3 × Fin 5 → ℂ) := (Kr L i ⊓ Kr L k) ⊔ (Kr L i ⊓ Kr L j) with hSdef
  have hSle : S ≤ K' := by
    apply sup_le
    · rintro x ⟨hxi, hxk⟩
      refine memK'.2 ⟨hxi, ?_⟩
      obtain ⟨h1, -⟩ := e12_K he hij hik hjk (mem_Kr.1 hxi).1 (mem_Kr.1 hxi).2
      have : rs x k = 0 := by simp [rs, (mem_Kr.1 hxk).2]
      linear_combination h1 - this
    · rintro x ⟨hxi, hxj⟩
      exact memK'.2 ⟨hxi, by simp [rs, (mem_Kr.1 hxj).2]⟩
  have hinf : ((Kr L i ⊓ Kr L k) ⊓ (Kr L i ⊓ Kr L j) : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨hxi, hxk⟩, -, hxj⟩
    rw [Submodule.mem_bot]
    exact ext3 hij hik hjk (mem_Kr.1 hxi).2 (mem_Kr.1 hxj).2 (mem_Kr.1 hxk).2
  have hSdim := Submodule.finrank_sup_add_finrank_inf_eq (Kr L i ⊓ Kr L k) (Kr L i ⊓ Kr L j)
  rw [hinf, finrank_bot, finrank_KK (Ne.symm hij) hjk hik,
    finrank_KK (Ne.symm hik) (Ne.symm hjk) hij] at hSdim
  have hSS : finrank ℂ S = finrank ℂ ((Kr L i ⊓ Kr L k) ⊔ (Kr L i ⊓ Kr L j) :
      Submodule ℂ (Fin 3 × Fin 5 → ℂ)) := rfl
  have hSK' := Submodule.finrank_mono hSle
  have hsum : finrank ℂ (Sr L j) + finrank ℂ (Sr L k) = 2 := by omega
  have hSeq : S = K' := Submodule.eq_of_le_of_finrank_eq hSle (by omega)
  refine ⟨hsum, fun x hx hAx => by rw [hSeq]; exact memK'.2 ⟨hx, hAx⟩, ?_, ?_⟩
  · intro z hz l hzl x hx
    have hyL : single j z ∈ L := hz
    have hyK : single j z ∈ Kr L i := mem_Kr.2 ⟨hyL, single_ne hij z⟩
    have hAy : rs (single j z) j = 0 := by
      simp only [rs, single_same]; exact (SR he (Ne.symm hij) hjk hik hyL hyL).1
    have hm := hmu0 _ hyK hAy l
    rw [single_same, single_ne (Ne.symm hjk)] at hm
    have hx0k : x0 (k, l) = -1/2 := by
      have : (1 + 2 * x0 (k, l)) * z l = 0 := by linear_combination hm
      have := (mul_eq_zero.1 this).resolve_right hzl
      linear_combination this / 2
    have hdead : ∀ y ∈ Kr L i, rs y j = 0 → y (k, l) = 0 :=
      (hcol l).resolve_left (fun h => hzl (by have := h _ hyK hAy; rwa [single_same] at this))
    have hx'K : x - rs x j • x0 ∈ Kr L i := sub_mem hx (Submodule.smul_mem _ _ hx0)
    have hx'A : rs (x - rs x j • x0) j = 0 := by rw [rs_sub, rs_smul', hA0, mul_one, sub_self]
    have h0 := hdead _ hx'K hx'A
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx0k] at h0
    obtain ⟨h1, -⟩ := e12_K he hij hik hjk (mem_Kr.1 hx).1 (mem_Kr.1 hx).2
    linear_combination 2 * h0 - h1
  · intro z hz l hzl x hx
    have hyL : single k z ∈ L := hz
    have hyK : single k z ∈ Kr L i := mem_Kr.2 ⟨hyL, single_ne hik z⟩
    have hAy : rs (single k z) j = 0 := by simp [rs, single_ne hjk]
    have hm := hmu0 _ hyK hAy l
    rw [single_same, single_ne hjk] at hm
    have hx0j : x0 (j, l) = 1/2 := by
      have : (2 * x0 (j, l) - 1) * z l = 0 := by linear_combination hm
      have := (mul_eq_zero.1 this).resolve_right hzl
      linear_combination this / 2
    have hdead : ∀ y ∈ Kr L i, rs y j = 0 → y (j, l) = 0 :=
      (hcol l).resolve_right (fun h => hzl (by have := h _ hyK hAy; rwa [single_same] at this))
    have hx'K : x - rs x j • x0 ∈ Kr L i := sub_mem hx (Submodule.smul_mem _ _ hx0)
    have hx'A : rs (x - rs x j • x0) j = 0 := by rw [rs_sub, rs_smul', hA0, mul_one, sub_self]
    have h0 := hdead _ hx'K hx'A
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx0j] at h0
    linear_combination 2 * h0

end PEqualNP.Outside.L_gct_350.T1

namespace PEqualNP.Outside.L_gct_350.T1

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem rest2' : ∀ p q t : Fin 5, p ≠ q → p ≠ t → q ≠ t →
    ∃ a b, a ≠ b ∧ a ≠ p ∧ a ≠ q ∧ a ≠ t ∧ b ≠ p ∧ b ≠ q ∧ b ≠ t := by
  decide

theorem sum5 (f : Fin 5 → ℂ) {a b c d e : Fin 5} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d)
    (h4 : a ≠ e) (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    ∑ l, f l = f a + f b + f c + f d + f e := by
  have hu : (Finset.univ : Finset (Fin 5)) = {a, b, c, d, e} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact five_cover a b c d e l h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [hu, Finset.sum_insert (by simp [h1, h2, h3, h4]), Finset.sum_insert (by simp [h5, h6, h7]),
    Finset.sum_insert (by simp [h8, h9]), Finset.sum_insert (by simp [h10]), Finset.sum_singleton]
  ring

theorem W2 (P : Submodule ℂ (Fin 5 → ℂ)) {a b t p q : Fin 5} (h1 : a ≠ b) (h2 : a ≠ t) (h3 : a ≠ p)
    (h4 : a ≠ q) (h5 : b ≠ t) (h6 : b ≠ p) (h7 : b ≠ q) (h8 : t ≠ p) (h9 : t ≠ q) (h10 : p ≠ q)
    (zp zq : ℂ) (hzq : zq ≠ 0)
    (hP : ∀ w ∈ P, w t = 0 ∧ w a + w b + w p + w q = 0 ∧ zp * w p + zq * w q = 0) :
    finrank ℂ P ≤ 2 := by
  let ψ : P →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun w => ((w : Fin 5 → ℂ) a, (w : Fin 5 → ℂ) p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have ha : (w : Fin 5 → ℂ) a = 0 := congrArg Prod.fst hw
    have hp : (w : Fin 5 → ℂ) p = 0 := congrArg Prod.snd hw
    obtain ⟨ht, hs, hz⟩ := hP w w.2
    have hq : (w : Fin 5 → ℂ) q = 0 := by
      rw [hp, mul_zero, zero_add] at hz
      exact (mul_eq_zero.1 hz).resolve_left hzq
    have hb : (w : Fin 5 → ℂ) b = 0 := by linear_combination hs - ha - hp - hq
    apply Subtype.ext
    funext l
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    rcases five_cover a b t p q l h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 with h | h | h | h | h <;>
      rw [h] <;> assumption
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

theorem no_b120 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 0) (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1)
    (hki : finrank ℂ (Kr L i) = 2) (hkj : finrank ℂ (Kr L j) = 3) (hkk : finrank ℂ (Kr L k) = 2) :
    False := by

  obtain ⟨z1, hz1, hz10⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => by rw [h, finrank_bot] at hsj; omega : Sr L j ≠ ⊥)
  obtain ⟨z2, hz2, hz20⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => by rw [h, finrank_bot] at hsk; omega : Sr L k ≠ ⊥)
  have hz1L : single j z1 ∈ L := hz1
  have hz2L : single k z2 ∈ L := hz2
  have hs1 : ∑ l, z1 l = 0 := Sr_sum he hz1
  have hs2 : ∑ l, z2 l = 0 := Sr_sum he hz2

  have hQi := Q_zero_rho4 he hdim hij hik hjk hki
  obtain ⟨-, hprodi, -⟩ := lemma2n he hij hik hjk le_rfl hQi (by omega)
  have hsum12 : single j z1 + single k z2 ∈ Kr L i :=
    mem_Kr.2 ⟨add_mem hz1L hz2L, fun l => by simp [single_ne hij, single_ne hik]⟩
  have hdisj : ∀ l, z1 l * z2 l = 0 := by
    intro l
    have := hprodi _ hsum12 l
    simp only [Pi.add_apply, single_same, single_ne hjk, single_ne (Ne.symm hjk), add_zero,
      zero_add] at this
    exact this

  have hQk := Q_zero_rho4 he hdim (Ne.symm hik) (Ne.symm hjk) hij hkk
  obtain ⟨hABk, -, -⟩ := lemma2n he (Ne.symm hik) (Ne.symm hjk) hij le_rfl hQk (by omega)
  have hPj : finrank ℂ ((Kr L k).map (rowMap j)) = 2 := by
    have := proj_dim L (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij); omega
  have hPi : finrank ℂ ((Kr L k).map (rowMap i)) = 1 := by
    have := proj_dim L (Ne.symm hik) (Ne.symm hjk) hij; omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => by rw [h, finrank_bot] at hPi; omega : (Kr L k).map (rowMap i) ≠ ⊥)
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.1 hu
  have hgi : ∃ l, g (i, l) ≠ 0 := by
    by_contra h; push_neg at h; exact hu0 (funext h)
  obtain ⟨p, q, hpq, hProw, hPj0⟩ := lemmaP12 he hdim (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij)
    hkk (by omega) hg hgi
  have hgL := (mem_Kr.1 hg).1
  have hgsum : g (i, p) + g (i, q) = 0 := by
    have := (hABk g hg).1
    simp only [rs] at this
    rwa [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun c _ hc => hProw g hg c hc.1 hc.2)] at this
  have hgp : g (i, p) ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := hgi
    apply hl
    by_cases hlp : l = p
    · rw [hlp]; exact h0
    by_cases hlq : l = q
    · rw [hlq]; linear_combination hgsum - h0
    exact hProw g hg l hlp hlq

  obtain ⟨t, htp, htq, hz2t⟩ : ∃ t, t ≠ p ∧ t ≠ q ∧ z2 t ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hsr := (SR he (Ne.symm hik) (Ne.symm hjk) hij hz2L hgL).2.1
    rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun c _ hc => by rw [hcon c hc.1 hc.2, zero_mul])] at hsr
    have hs2' := hs2
    rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun c _ hc => hcon c hc.1 hc.2)] at hs2'
    obtain ⟨hjp, hjq⟩ := hPj0 g hg
    rw [hjp, hjq] at hsr
    have h1 : z2 p * g (i, p) = 0 := by
      linear_combination hsr / 2 + g (i, p) / 2 * hs2' - z2 q / 2 * hgsum
    have hz2p : z2 p = 0 := (mul_eq_zero.1 h1).resolve_right hgp
    have hz2q : z2 q = 0 := by linear_combination hs2' - hz2p
    apply hz20
    funext l
    simp only [Pi.zero_apply]
    by_cases hlp : l = p
    · rw [hlp]; exact hz2p
    by_cases hlq : l = q
    · rw [hlq]; exact hz2q
    exact hcon l hlp hlq

  have hz1K : single j z1 ∈ Kr L k := mem_Kr.2 ⟨hz1L, single_ne (Ne.symm hjk) z1⟩
  have hz1p : z1 p = 0 := by have := (hPj0 _ hz1K).1; rwa [single_same] at this
  have hz1q : z1 q = 0 := by have := (hPj0 _ hz1K).2; rwa [single_same] at this
  have hz1t : z1 t = 0 := (mul_eq_zero.1 (hdisj t)).resolve_right hz2t
  obtain ⟨a, b, hab, hap, haq, hat, hbp, hbq, hbt⟩ :=
    rest2' p q t hpq (Ne.symm htp) (Ne.symm htq)
  have S5 : ∀ f : Fin 5 → ℂ, ∑ l, f l = f a + f b + f t + f p + f q := fun f =>
    sum5 f hab hat hap haq hbt hbp hbq htp htq hpq
  have hz1ab : z1 a + z1 b = 0 := by
    have := hs1
    rw [S5, hz1t, hz1p, hz1q] at this
    linear_combination this
  have hz1a : z1 a ≠ 0 := by
    intro h0
    apply hz10
    funext l
    simp only [Pi.zero_apply]
    rcases five_cover a b t p q l hab hat hap haq hbt hbp hbq htp htq hpq with h | h | h | h | h <;>
      rw [h]
    · exact h0
    · linear_combination hz1ab - h0
    · exact hz1t
    · exact hz1p
    · exact hz1q
  have hz1b : z1 b ≠ 0 := fun h0 => hz1a (by linear_combination hz1ab - h0)
  have hz2a : z2 a = 0 := (mul_eq_zero.1 (hdisj a)).resolve_left hz1a
  have hz2b : z2 b = 0 := (mul_eq_zero.1 (hdisj b)).resolve_left hz1b

  have hI := C1 he hdim (Ne.symm hij) hjk hik hkj (by omega)
  obtain ⟨eta, heta⟩ := rho3_eta he hdim hkj
  have hline := rho3_line he hdim (Ne.symm hij) hjk hik hkj heta
  have hetaU := heta.2.2.1
  have hQj : ∀ x ∈ Kr L j, ∃ c : ℂ, ∀ l, 2 * x (i, l) * x (k, l) = c * eta l := by
    intro x hx
    obtain ⟨c, hc⟩ := hline x hx
    refine ⟨c, fun l => ?_⟩
    have := hc l
    rw [Qf_K he (Ne.symm hij) hjk hik hx l, (hI x hx).1] at this
    linear_combination this

  have hz1U : z1 ∈ Ur L j := ⟨single j z1, hz1L, by funext l; exact single_same j z1 l⟩
  have he1 : eta a = eta b := by
    have := hetaU z1 hz1U
    rw [S5, hz1t, hz1p, hz1q] at this
    have h2 : z1 a * (eta a - eta b) = 0 := by linear_combination this - eta b * hz1ab
    linear_combination (mul_eq_zero.1 h2).resolve_left hz1a
  obtain ⟨g', hg', hg't⟩ : ∃ g' ∈ Kr L k, g' (j, t) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := dim_le1_of_three ((Kr L k).map (rowMap j))
      (by rintro _ ⟨x, hx, rfl⟩; exact (hABk x hx).2) hpq (Ne.symm htp) (Ne.symm htq)
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨(hPj0 x hx).1, (hPj0 x hx).2, hcon x hx⟩)
    omega
  have he2 : eta t = eta a := by
    have hU' : (fun l => g' (j, l)) ∈ Ur L j := ⟨g', (mem_Kr.1 hg').1, rfl⟩
    have h1 := hetaU _ hU'
    have h2 := (hABk g' hg').2
    simp only [rs] at h2
    rw [S5] at h1 h2
    beta_reduce at h1
    rw [(hPj0 g' hg').1, (hPj0 g' hg').2] at h1 h2
    have h3 : g' (j, t) * (eta t - eta a) = 0 := by
      linear_combination h1 - eta a * h2 + g' (j, b) * he1
    linear_combination (mul_eq_zero.1 h3).resolve_left hg't

  have hz2K : single k z2 ∈ Kr L j := mem_Kr.2 ⟨hz2L, single_ne hjk z2⟩
  have hat0 : ∀ x ∈ Kr L j, x (i, t) = 0 := by
    intro x hx
    obtain ⟨c1, hc1⟩ := hQj x hx
    obtain ⟨c2, hc2⟩ := hQj _ (add_mem hx hz2K)
    have ea := hc2 a
    have ea' := hc1 a
    have et := hc2 t
    have et' := hc1 t
    simp only [Pi.add_apply, single_ne hik, single_same, add_zero] at ea et
    rw [hz2a] at ea
    have h1 : (c2 - c1) * eta a = 0 := by linear_combination ea' - ea
    have h2 : 2 * x (i, t) * z2 t = (c2 - c1) * eta t := by linear_combination et - et'
    rw [he2, h1] at h2
    have : x (i, t) * z2 t = 0 := by linear_combination h2 / 2
    exact (mul_eq_zero.1 this).resolve_right hz2t
  have horth : ∀ x ∈ Kr L j, ∑ l, z2 l * x (i, l) = 0 := by
    intro x hx
    have := (SR he (Ne.symm hik) (Ne.symm hjk) hij hz2L (mem_Kr.1 hx).1).2.1
    rw [← this]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [(mem_Kr.1 hx).2 l, add_zero]

  have hXdim : finrank ℂ ((Kr L j).map (rowMap i)) = 2 := by
    have := proj_dim L (Ne.symm hij) hjk hik; omega
  have hW : ∀ w ∈ (Kr L j).map (rowMap i) ⊔ Submodule.span ℂ {z1},
      w t = 0 ∧ w a + w b + w p + w q = 0 ∧ z2 p * w p + z2 q * w q = 0 := by
    intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have h1 := hat0 x hx
    have h2 := (hI x hx).1
    have h3 := horth x hx
    simp only [rs] at h2
    rw [S5] at h2 h3
    change x (i, t) + c * z1 t = 0 ∧
      (x (i, a) + c * z1 a) + (x (i, b) + c * z1 b) + (x (i, p) + c * z1 p) + (x (i, q) + c * z1 q) = 0 ∧
      z2 p * (x (i, p) + c * z1 p) + z2 q * (x (i, q) + c * z1 q) = 0
    refine ⟨by linear_combination h1 + c * hz1t,
      by linear_combination h2 - h1 + c * hz1ab + c * hz1p + c * hz1q,
      by linear_combination h3 - x (i, a) * hz2a - x (i, b) * hz2b - z2 t * h1
        + c * z2 p * hz1p + c * z2 q * hz1q⟩
  have hle2 : finrank ℂ ((Kr L j).map (rowMap i) ⊔ Submodule.span ℂ {z1} :
      Submodule ℂ (Fin 5 → ℂ)) ≤ 2 := by
    by_cases hq0 : z2 q = 0
    · have hp0 : z2 p ≠ 0 := by
        intro hp0
        apply hz2t
        have := hs2
        rw [S5, hz2a, hz2b, hp0, hq0] at this
        linear_combination this
      exact W2 _ hab hat haq hap hbt hbq hbp htq htp (Ne.symm hpq) (z2 q) (z2 p) hp0
        (fun w hw => by
          obtain ⟨h1, h2, h3⟩ := hW w hw
          exact ⟨h1, by linear_combination h2, by linear_combination h3⟩)
    · exact W2 _ hab hat hap haq hbt hbp hbq htp htq hpq (z2 p) (z2 q) hq0 hW
  have hXle : (Kr L j).map (rowMap i) ≤ (Kr L j).map (rowMap i) ⊔ Submodule.span ℂ {z1} :=
    le_sup_left
  have heq := Submodule.eq_of_le_of_finrank_eq hXle
    (by have := Submodule.finrank_mono hXle; omega)
  have hz1X : z1 ∈ (Kr L j).map (rowMap i) := by
    rw [heq]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self z1)

  obtain ⟨kst, hkst, hkrow⟩ := Submodule.mem_map.1 hz1X
  have hki' : ∀ l, kst (i, l) = z1 l := fun l => congrFun hkrow l
  obtain ⟨c, hc⟩ := hQj kst hkst
  have hct : c * eta t = 0 := by
    have := hc t
    rw [hki', hz1t] at this
    linear_combination -this
  have hka : kst (k, a) = 0 := by
    have := hc a
    rw [hki'] at this
    have h0 : z1 a * kst (k, a) = 0 := by linear_combination this / 2 - c / 2 * he2 + hct / 2
    exact (mul_eq_zero.1 h0).resolve_left hz1a
  have hkb : kst (k, b) = 0 := by
    have := hc b
    rw [hki'] at this
    have h0 : z1 b * kst (k, b) = 0 := by
      linear_combination this / 2 - c / 2 * he1 - c / 2 * he2 + hct / 2
    exact (mul_eq_zero.1 h0).resolve_left hz1b

  have hsr := (SR he (Ne.symm hij) hjk hik hz1L (mem_Kr.1 hkst).1).2.1
  rw [S5] at hsr
  simp only [hki', hka, hkb, hz1t, hz1p, hz1q] at hsr
  have h2 : 2 * z1 a ^ 2 = 0 := by linear_combination hsr - (z1 b - z1 a) * hz1ab
  exact hz1a (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h2 / 2))

end PEqualNP.Outside.L_gct_350.T1

namespace PEqualNP.Outside.L_gct_350.T3

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem third : ∀ i j : Fin 3, ∃ q : Fin 3, q ≠ i ∧ q ≠ j := by decide

theorem Sr_perp {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {i j : Fin 3} (hij : i ≠ j)
    {w : Fin 5 → ℂ} (hw : w ∈ Sr L i) {x : Fin 5 → ℂ} (hx : x ∈ Sr L j) :
    ∑ l, w l * x l = 0 := by
  obtain ⟨q, hqi, hqj⟩ : ∃ q : Fin 3, q ≠ i ∧ q ≠ j := third i j
  have hxL : single j x ∈ L := hx
  have hwL : single i w ∈ L := hw
  have := (SR he (Ne.symm hij) (Ne.symm hqj) (Ne.symm hqi) hxL hwL).2.1
  simp only [single_same, single_ne hqi, add_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)

theorem supp2 {z : Fin 5 → ℂ} (hz0 : z ≠ 0) (hs : ∑ l, z l = 0) {a b : Fin 5}
    (hoff : ∀ l, l ≠ a → l ≠ b → z l = 0) : a ≠ b ∧ z a ≠ 0 ∧ z b ≠ 0 := by
  obtain ⟨c, d, hcd, hc, hd⟩ := two_supp z hz0 hs
  have hc' : c = a ∨ c = b := by
    by_contra h; push_neg at h; exact hc (hoff c h.1 h.2)
  have hd' : d = a ∨ d = b := by
    by_contra h; push_neg at h; exact hd (hoff d h.1 h.2)
  rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
  · exact absurd rfl hcd
  · exact ⟨hcd, hc, hd⟩
  · exact ⟨Ne.symm hcd, hd, hc⟩
  · exact absurd rfl hcd

theorem lemmaP02 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk2 : finrank ℂ (Kr L i) = 2)
    (h0 : finrank ℂ ((Kr L i).map (rowMap k)) = 0) :
    finrank ℂ (Sr L j) = 2 ∧ ∀ x ∈ Kr L i, ∀ l, x (k, l) = 0 := by
  have d := proj_dim L hik hij (Ne.symm hjk)
  refine ⟨by omega, ?_⟩
  intro x hx l
  have hb := Submodule.finrank_eq_zero.1 h0
  have : rowMap k x ∈ (Kr L i).map (rowMap k) := Submodule.mem_map_of_mem hx
  rw [hb, Submodule.mem_bot] at this
  exact congrFun this l

theorem lemmaP11 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk2 : finrank ℂ (Kr L i) = 2)
    {z : Fin 5 → ℂ} (hz : z ∈ Sr L j) (hz0 : z ≠ 0) {y : Fin 5 → ℂ} (hy : y ∈ Sr L k)
    (hy0 : y ≠ 0) :
    (∀ l, z l = 0 ∨ y l = 0) ∧ ∃ a b, a ≠ b ∧
      (((∀ l, l ≠ a → l ≠ b → z l = 0) ∧ y a = 0 ∧ y b = 0) ∨
       ((∀ l, l ≠ a → l ≠ b → y l = 0) ∧ z a = 0 ∧ z b = 0)) := by
  have hd := disj_rho4 he hdim hij hik hjk hk2 hz hy
  refine ⟨hd, ?_⟩
  rcases comb_two (fun l => decide (z l = 0)) with ⟨a, b, h⟩ | ⟨a, b, h⟩
  · have hoff : ∀ l, l ≠ a → l ≠ b → z l = 0 := fun l h1 h2 => by simpa using h l h1 h2
    obtain ⟨hab, ha, hb⟩ := supp2 hz0 (Sr_sum he hz) hoff
    exact ⟨a, b, hab, Or.inl ⟨hoff, (hd a).resolve_left ha, (hd b).resolve_left hb⟩⟩
  · have hoff : ∀ l, l ≠ a → l ≠ b → y l = 0 := fun l h1 h2 =>
      (hd l).resolve_left (by simpa using h l h1 h2)
    obtain ⟨hab, ha, hb⟩ := supp2 hy0 (Sr_sum he hy) hoff
    exact ⟨a, b, hab, Or.inr ⟨hoff, (hd a).resolve_right ha, (hd b).resolve_right hb⟩⟩

theorem perp_one_dim (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ))
    (hL : ∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60) (k : Fin 3) :
    finrank ℂ (dotForm.orthogonal (Ur L k ⊔ Submodule.span ℂ {fun _ => (1 : ℂ)}))
      + finrank ℂ (Ur L k) = 4 := by
  set one : Fin 5 → ℂ := fun _ => 1
  have hone : one ≠ 0 := by intro h; have := congrFun h 0; simp [one] at this
  have hnot : one ∉ Ur L k := by
    rintro ⟨t, ht, hti⟩
    exact no_row_one L hL t ht k (fun l => congrFun hti l)
  have hdisj : Ur L k ⊓ Submodule.span ℂ {one} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hone).2 hnot)
  have hX := Submodule.finrank_sup_add_finrank_inf_eq (Ur L k) (Submodule.span ℂ {one})
  rw [hdisj, finrank_bot, finrank_span_singleton hone] at hX
  have hY := dot_perp_dim (Ur L k ⊔ Submodule.span ℂ {one})
  omega

theorem mem_perp_one {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {k : Fin 3} {q : Fin 5 → ℂ}
    (hU : ∀ v ∈ L, ∑ l, v (k, l) * q l = 0) (h1 : ∑ l, q l = 0) :
    q ∈ dotForm.orthogonal (Ur L k ⊔ Submodule.span ℂ {fun _ => (1 : ℂ)}) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro x hx
  obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
  show dotForm (u + c) q = 0
  rw [map_add, LinearMap.add_apply]
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hc
  rw [map_smul, LinearMap.smul_apply]
  obtain ⟨v, hv, rfl⟩ := hu
  have e1 : dotForm (rowMap k v) q = 0 := hU v hv
  have e2 : dotForm (fun _ => (1 : ℂ)) q = 0 := by
    rw [dotForm_apply]; simpa using h1
  rw [e1, e2, smul_zero, add_zero]

theorem of_mem_perp_one {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {k : Fin 3} {q : Fin 5 → ℂ}
    (hq : q ∈ dotForm.orthogonal (Ur L k ⊔ Submodule.span ℂ {fun _ => (1 : ℂ)})) :
    (∀ v ∈ L, ∑ l, v (k, l) * q l = 0) ∧ ∑ l, q l = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hq
  constructor
  · intro v hv
    have h : dotForm (rowMap k v) q = 0 :=
      hq (rowMap k v) (Submodule.mem_sup_left (Submodule.mem_map_of_mem hv))
    exact h
  · have h : dotForm (fun _ => (1 : ℂ)) q = 0 :=
      hq (fun _ => (1 : ℂ)) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    rw [dotForm_apply] at h
    simpa using h

theorem closeB011_core {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 2) (hkj : finrank ℂ (Kr L j) = 4) (hkk : finrank ℂ (Kr L k) = 4)
    {z : Fin 5 → ℂ} (hz : z ∈ Sr L j) (hz0 : z ≠ 0) {a b : Fin 5}
    (hzoff : ∀ l, l ≠ a → l ≠ b → z l = 0)
    {y : Fin 5 → ℂ} (hy : y ∈ Sr L k) (hy0 : y ≠ 0) (hya : y a = 0) (hyb : y b = 0) : False := by
  have hL := (hyp_iff L).2 he
  have hzs := Sr_sum he hz
  obtain ⟨hab, hza, -⟩ := supp2 hz0 hzs hzoff
  have hzb : z b = -z a := by
    have h := hzs
    rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
      (fun c _ hc => hzoff c hc.1 hc.2)] at h
    linear_combination h

  have dkj := proj_dim L hjk (Ne.symm hij) (Ne.symm hik)
  have hUk : finrank ℂ (Ur L k) = 2 := by have := rho_add_k L k; omega
  have hY := perp_one_dim L hL k
  set Y := dotForm.orthogonal (Ur L k ⊔ Submodule.span ℂ {fun _ => (1 : ℂ)})
  have hsub : (Kr L j).map (rowMap k) ≤ Ur L k := Submodule.map_mono inf_le_left
  have hUeq : (Kr L j).map (rowMap k) = Ur L k :=
    Submodule.eq_of_le_of_finrank_eq hsub (by omega)
  have hSY : Sr L i ≤ Y := by
    intro w hw
    apply mem_perp_one _ (Sr_sum he hw)
    intro v hv
    have hu : rowMap k v ∈ (Kr L j).map (rowMap k) := by
      rw [hUeq]; exact Submodule.mem_map_of_mem hv
    obtain ⟨v', hv', hvv⟩ := hu
    have s := (SR he hij hik hjk hw (mem_Kr.1 hv').1).2.1
    simp only [(mem_Kr.1 hv').2, zero_add] at s
    have hk : ∀ l, v (k, l) = v' (k, l) := fun l => (congrFun hvv l).symm
    simp only [hk]
    rw [← s]; exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
  have hSeq : Sr L i = Y := Submodule.eq_of_le_of_finrank_eq hSY (by omega)

  have hwab : ∀ w ∈ Sr L i, w a = 0 ∧ w b = 0 := by
    intro w hw
    have hws := Sr_sum he hw
    have hwz := Sr_perp he hij hw hz
    rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
      (fun c _ hc => by rw [hzoff c hc.1 hc.2, mul_zero])] at hwz
    rw [hzb] at hwz
    have hwab' : w b = w a := by
      have : z a * (w a - w b) = 0 := by linear_combination hwz
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hza)).symm

    have hxL : single j z + single i w ∈ L := L.add_mem hz hw
    have hx0 : ∀ l, (single j z + single i w) (k, l) = 0 := fun l => by
      simp [single_ne (Ne.symm hjk), single_ne (Ne.symm hik)]
    have hQ : ∀ l, Qf (fun m => (single j z + single i w) (j, m))
        (fun m => (single j z + single i w) (i, m)) l = 2 * (w a * z l) := by
      intro l
      have e1 : (fun m => (single j z + single i w) (j, m)) = z := by
        funext m; simp [single_same, single_ne (Ne.symm hij)]
      have e2 : (fun m => (single j z + single i w) (i, m)) = w := by
        funext m; simp [single_same, single_ne hij]
      rw [e1, e2]
      have hzw : ∑ m, z m * w m = 0 := by
        rw [← Sr_perp he hij hw hz]
        exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
      simp only [Qf, hzs, hws, hzw]
      by_cases hla : l = a
      · subst hla; ring
      by_cases hlb : l = b
      · subst hlb; rw [hwab']; ring
      rw [hzoff l hla hlb]; ring
    have t5 : ∀ v ∈ L, ∑ l, v (k, l) * (w a * z l) = 0 := by
      intro v hv
      have := T5 he (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij) hxL hx0 hv
      simp only [hQ] at this
      have h2 : ∑ l, v (k, l) * (2 * (w a * z l)) = 2 * ∑ l, v (k, l) * (w a * z l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by ring)
      rw [h2] at this
      linear_combination this / 2
    have t5one : ∑ l, w a * z l = 0 := by
      rw [← Finset.mul_sum, hzs, mul_zero]
    have hq : (fun l => w a * z l) ∈ Sr L i := by
      rw [hSeq]; exact mem_perp_one t5 t5one
    have hperp := Sr_perp he hij hq hz
    rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
      (fun c _ hc => by rw [hzoff c hc.1 hc.2, mul_zero])] at hperp
    rw [hzb] at hperp
    have : w a * (2 * z a ^ 2) = 0 := by linear_combination hperp
    have hwa : w a = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exfalso; apply hza; have : z a ^ 2 = 0 := by linear_combination h / 2
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    exact ⟨hwa, by rw [hwab', hwa]⟩

  apply hy0
  apply F9 (Sr L i) hsi.ge hab (fun w hw => ⟨Sr_sum he hw, (hwab w hw).1, (hwab w hw).2⟩)
    (Sr_sum he hy) hya hyb
  intro w hw
  have := Sr_perp he hik hw hy
  rw [← this]; exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)

theorem closeB011 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 2) (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1)
    (hki : finrank ℂ (Kr L i) = 2) (hkj : finrank ℂ (Kr L j) = 4) (hkk : finrank ℂ (Kr L k) = 4) :
    False := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Sr L j, z ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro hb; rw [hb, finrank_bot] at hsj; omega)
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ Sr L k, y ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro hb; rw [hb, finrank_bot] at hsk; omega)
  obtain ⟨-, a, b, -, h | h⟩ := lemmaP11 he hdim hij hik hjk hki hz hz0 hy hy0
  · exact closeB011_core he hdim hij hik hjk hsi hkj hkk hz hz0 h.1 hy hy0 h.2.1 h.2.2
  · exact closeB011_core he hdim hik hij (Ne.symm hjk) hsi hkk hkj hy hy0 h.1 hz hz0 h.2.1 h.2.2

end PEqualNP.Outside.L_gct_350.T3

namespace PEqualNP.Outside.L_gct_350.T3

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem exists_ker (U : Submodule ℂ (Fin 5 → ℂ)) (h2 : 2 ≤ finrank ℂ U) (m : Fin 5) :
    ∃ q ∈ U, q ≠ 0 ∧ q m = 0 := by
  let ψ : U →ₗ[ℂ] ℂ :=
    { toFun := fun x => (x : Fin 5 → ℂ) m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hr : finrank ℂ (LinearMap.range ψ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range ψ)
    simpa using this
  have hker : 0 < finrank ℂ (LinearMap.ker ψ) := by omega
  have hne : LinearMap.ker ψ ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hker; omega
  obtain ⟨⟨x, hxU⟩, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x, hxU, fun h => hx0 (Subtype.ext h), hxker⟩

theorem live_two {w : Fin 5 → ℂ} (hw : w ≠ 0) (hs : ∑ l, w l = 0) {c d m n o : Fin 5}
    (hcov : ∀ l, l = c ∨ l = d ∨ l = m ∨ l = n ∨ l = o)
    (hc : w c = 0) (hd : w d = 0) (hm : w m = 0) : w n ≠ 0 ∧ w o ≠ 0 := by
  have hoff : ∀ l, l ≠ n → l ≠ o → w l = 0 := by
    intro l h1 h2
    rcases hcov l with h | h | h | h | h
    · rw [h, hc]
    · rw [h, hd]
    · rw [h, hm]
    · exact absurd h h1
    · exact absurd h h2
  exact (supp2 hw hs hoff).2

theorem HP0 (U U' : Submodule ℂ (Fin 5 → ℂ)) (h2 : 2 ≤ finrank ℂ U) (h2' : 2 ≤ finrank ℂ U')
    (hs : ∀ u ∈ U, ∑ l, u l = 0) (hs' : ∀ u ∈ U', ∑ l, u l = 0)
    (h0 : ∀ u ∈ U, ∀ u' ∈ U', ∀ l, u l * u' l = 0) : False := by
  obtain ⟨p, hp, hp0, -⟩ := exists_ker U h2 0
  obtain ⟨c, d, hcd, hpc, hpd⟩ := two_supp p hp0 (hs p hp)
  have hUc : ∀ u' ∈ U', u' c = 0 := fun u' hu' =>
    (mul_eq_zero.1 (h0 p hp u' hu' c)).resolve_left hpc
  have hUd : ∀ u' ∈ U', u' d = 0 := fun u' hu' =>
    (mul_eq_zero.1 (h0 p hp u' hu' d)).resolve_left hpd
  obtain ⟨a, b, e, hab, hae, hbe, hac, had, hbc, hbd, hec, hed, hcov⟩ := rest3 c d hcd
  have hcov' : ∀ l, l = c ∨ l = d ∨ l = a ∨ l = b ∨ l = e := by
    intro l; rcases hcov l with h | h | h | h | h <;> simp [h]
  have hcov'' : ∀ l, l = c ∨ l = d ∨ l = b ∨ l = a ∨ l = e := by
    intro l; rcases hcov l with h | h | h | h | h <;> simp [h]

  obtain ⟨q, hq, hq0, hqa⟩ := exists_ker U' h2' a
  obtain ⟨hqb, hqe⟩ := live_two hq0 (hs' q hq) hcov' (hUc q hq) (hUd q hq) hqa
  obtain ⟨r, hr, hr0, hrb⟩ := exists_ker U' h2' b
  obtain ⟨hra, -⟩ := live_two hr0 (hs' r hr) hcov'' (hUc r hr) (hUd r hr) hrb
  have := dim_le1_of_three U hs hab hae hbe (fun u hu =>
    ⟨(mul_eq_zero.1 (h0 u hu r hr a)).resolve_right hra,
     (mul_eq_zero.1 (h0 u hu q hq b)).resolve_right hqb,
     (mul_eq_zero.1 (h0 u hu q hq e)).resolve_right hqe⟩)
  omega

theorem lemmaHP (U U' : Submodule ℂ (Fin 5 → ℂ)) (h2 : 2 ≤ finrank ℂ U) (h2' : 2 ≤ finrank ℂ U')
    (hs : ∀ u ∈ U, ∑ l, u l = 0) (hs' : ∀ u ∈ U', ∑ l, u l = 0) {η : Fin 5 → ℂ}
    (hη : ∑ l, η l = 0) (hprod : ∀ u ∈ U, ∀ u' ∈ U', ∃ c : ℂ, ∀ l, u l * u' l = c * η l) :
    False := by
  by_cases hall : ∀ u ∈ U, ∀ u' ∈ U', ∀ l, u l * u' l = 0
  · exact HP0 U U' h2 h2' hs hs' hall
  push_neg at hall
  obtain ⟨u0, hu0, u0', hu0', l0, hl0⟩ := hall
  obtain ⟨c0, hc0⟩ := hprod u0 hu0 u0' hu0'
  have hη0 : η ≠ 0 := by
    intro h; apply hl0; rw [hc0 l0, h, Pi.zero_apply, mul_zero]
  obtain ⟨a, b, hab, ha, hb⟩ := two_supp η hη0 hη

  have key : ∀ u ∈ U, ∀ u' ∈ U', ∀ l, u l * u' l * η a = u a * u' a * η l := by
    intro u hu u' hu' l
    obtain ⟨c, hc⟩ := hprod u hu u' hu'
    rw [hc l, hc a]; ring
  have hc0' : c0 ≠ 0 := by
    intro h; apply hl0; rw [hc0 l0, h, zero_mul]
  have hu0b : u0 b * u0' b ≠ 0 := by
    rw [hc0 b]; exact mul_ne_zero hc0' hb
  have hu0a : u0 a * u0' a ≠ 0 := by
    rw [hc0 a]; exact mul_ne_zero hc0' ha

  have zb : ∀ u ∈ U, u a = 0 → u b = 0 := by
    intro u hu hua
    have := key u hu u0' hu0' b
    rw [hua, zero_mul, zero_mul] at this
    have h1 : u0' b ≠ 0 := right_ne_zero_of_mul hu0b
    rcases mul_eq_zero.1 this with h | h
    · exact (mul_eq_zero.1 h).resolve_right h1
    · exact absurd h ha
  have zb' : ∀ u' ∈ U', u' a = 0 → u' b = 0 := by
    intro u' hu' hua
    have := key u0 hu0 u' hu' b
    rw [hua, mul_zero, zero_mul] at this
    have h1 : u0 b ≠ 0 := left_ne_zero_of_mul hu0b
    rcases mul_eq_zero.1 this with h | h
    · exact (mul_eq_zero.1 h).resolve_left h1
    · exact absurd h ha

  obtain ⟨p, hp, hp0, hpa⟩ := exists_ker U h2 a
  have hpb := zb p hp hpa
  obtain ⟨c, d, hcd, hpc, hpd⟩ := two_supp p hp0 (hs p hp)
  have kill : ∀ u' ∈ U', ∀ l, p l ≠ 0 → u' l = 0 := by
    intro u' hu' l hl
    have := key p hp u' hu' l
    rw [hpa, zero_mul, zero_mul] at this
    rcases mul_eq_zero.1 this with h | h
    · exact (mul_eq_zero.1 h).resolve_left hl
    · exact absurd h ha
  have hca : c ≠ a := fun h => hpc (by rw [h]; exact hpa)
  have hcb : c ≠ b := fun h => hpc (by rw [h]; exact hpb)
  have hda : d ≠ a := fun h => hpd (by rw [h]; exact hpa)
  have hdb : d ≠ b := fun h => hpd (by rw [h]; exact hpb)

  obtain ⟨p', hp', hp'0, hp'a⟩ := exists_ker U' h2' a
  have hp'b := zb' p' hp' hp'a
  have hp'c := kill p' hp' c hpc
  have hp'd := kill p' hp' d hpd
  obtain ⟨e, f, hef, hcov⟩ := rest2 a b c hab (Ne.symm hca) (Ne.symm hcb)
  have hcov' : ∀ l, l = a ∨ l = b ∨ l = c ∨ l = e ∨ l = f := hcov
  obtain ⟨he', hf'⟩ := live_two hp'0 (hs' p' hp') hcov' hp'a hp'b hp'c
  rcases hcov d with h | h | h | h | h
  · exact hda h
  · exact hdb h
  · exact hcd h.symm
  · exact he' (by rw [← h]; exact hp'd)
  · exact hf' (by rw [← h]; exact hp'd)

theorem single_of_rows {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Fin 3 × Fin 5 → ℂ} (hx : x ∈ L)
    (hi : ∀ l, x (i, l) = 0) (hj : ∀ l, x (j, l) = 0) :
    (fun l => x (k, l)) ∈ Sr L k ∧ single k (fun l => x (k, l)) = x := by
  have hxs : single k (fun l => x (k, l)) = x := by
    funext ⟨p, l⟩
    by_cases hp : p = k
    · subst hp; simp [single]
    · rw [single_ne hp]
      rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      fin_cases p <;> first | exact absurd rfl hp | exact (hi l).symm | exact (hj l).symm
  refine ⟨?_, hxs⟩
  show single k (fun l => x (k, l)) ∈ L
  rw [hxs]; exact hx

theorem eta_line {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i : Fin 3} (hki : finrank ℂ (Kr L i) = 3) :
    ∃ η : Fin 5 → ℂ, ∑ l, η l = 0 ∧ ∀ q : Fin 5 → ℂ, (∀ v ∈ L, ∑ l, v (i, l) * q l = 0) →
      ∑ l, q l = 0 → ∃ c : ℂ, ∀ l, q l = c * η l := by
  have hL := (hyp_iff L).2 he
  have hY := perp_one_dim L hL i
  have hU : finrank ℂ (Ur L i) = 3 := by have := rho_add_k L i; omega
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 (show finrank ℂ (dotForm.orthogonal
    (Ur L i ⊔ Submodule.span ℂ {fun _ => (1 : ℂ)})) = 1 by omega)
  refine ⟨(v : Fin 5 → ℂ), (of_mem_perp_one v.2).2, ?_⟩
  intro q hq1 hq2
  obtain ⟨c, hc⟩ := hv ⟨q, mem_perp_one hq1 hq2⟩
  refine ⟨c, fun l => ?_⟩
  have := congrArg (fun w : (dotForm.orthogonal
    (Ur L i ⊔ Submodule.span ℂ {fun _ => (1 : ℂ)})) => (w : Fin 5 → ℂ) l) hc
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this
  exact this.symm

theorem caseI_line {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {η : Fin 5 → ℂ}
    (hline : ∀ q : Fin 5 → ℂ, (∀ v ∈ L, ∑ l, v (i, l) * q l = 0) →
      ∑ l, q l = 0 → ∃ c : ℂ, ∀ l, q l = c * η l)
    {v : Fin 3 × Fin 5 → ℂ} (hv : v ∈ Kr L i) (hA : rs v j = 0) :
    ∃ c : ℂ, ∀ l, v (j, l) * v (k, l) = c * η l := by
  obtain ⟨hvL, hv0⟩ := mem_Kr.1 hv
  obtain ⟨e1', e2'⟩ := e12_K he hij hik hjk hvL hv0
  have hB : rs v k = 0 := by linear_combination e1' - hA
  have hD : dot v j k = 0 := by rw [hA, hB] at e2'; linear_combination -e2'
  have hQ : ∀ l, Qf (fun m => v (j, m)) (fun m => v (k, m)) l = 2 * (v (j, l) * v (k, l)) := by
    intro l; rw [Qf_eq, hA, hB, hD]; ring
  obtain ⟨c, hc⟩ := hline (fun l => 2 * (v (j, l) * v (k, l)))
    (fun t ht => by
      have := T5 he hij hik hjk hvL hv0 ht
      simp only [hQ] at this; exact this)
    (by
      have := T5_one he hij hik hjk hvL hv0
      simp only [hQ] at this; exact this)
  exact ⟨c / 2, fun l => by have := hc l; linear_combination this / 2⟩

theorem indep_row {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {z z' : Fin 5 → ℂ} (hz0 : z ≠ 0) (hz : z ∈ Sr L j)
    (hSk : ∀ w ∈ Sr L k, ∃ c : ℂ, w = c • z') {g : Fin 3 × Fin 5 → ℂ} (hg : g ∈ Kr L i)
    (hgT : ∀ a b : ℂ, g ≠ a • single j z + b • single k z') :
    LinearIndependent ℂ ![z, fun l => g (j, l)] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.1 hst).resolve_right hz0, rfl⟩
  · exfalso
    have hzL : single j z ∈ L := hz
    set w := g + (s / t) • single j z with hw
    have hwL : w ∈ L := L.add_mem (mem_Kr.1 hg).1 (L.smul_mem _ hzL)
    have hwi : ∀ l, w (i, l) = 0 := fun l => by
      simp [hw, (mem_Kr.1 hg).2 l, single_ne hij]
    have hwj : ∀ l, w (j, l) = 0 := fun l => by
      have := congrFun hst l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, single_same]
      field_simp
      linear_combination this
    obtain ⟨hwk, hws⟩ := single_of_rows hij hik hjk hwL hwi hwj
    obtain ⟨c, hc⟩ := hSk _ hwk
    apply hgT (-(s / t)) c
    have : w = c • single k z' := by
      rw [← hws, hc]
      exact (singleMap k).map_smul c z'
    rw [← this, hw, neg_smul]; abel

theorem notI {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hki : finrank ℂ (Kr L i) = 3)
    (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1)
    (hI : ∀ v ∈ Kr L i, rs v j = 0) : False := by
  obtain ⟨η, hη, hline⟩ := eta_line he hdim hki
  have hP : ∀ v ∈ Kr L i, ∃ c : ℂ, ∀ l, v (j, l) * v (k, l) = c * η l :=
    fun v hv => caseI_line he hij hik hjk hline hv (hI v hv)
  have hIk : ∀ v ∈ Kr L i, rs v k = 0 := by
    intro v hv
    obtain ⟨e1', -⟩ := e12_K he hij hik hjk (mem_Kr.1 hv).1 (mem_Kr.1 hv).2
    linear_combination e1' - hI v hv
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Sr L j, z ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro hb; rw [hb, finrank_bot] at hsj; omega)
  obtain ⟨z', hz', hz'0⟩ : ∃ z ∈ Sr L k, z ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro hb; rw [hb, finrank_bot] at hsk; omega)
  have hS1 : ∀ {r : Fin 3} {u : Fin 5 → ℂ}, finrank ℂ (Sr L r) = 1 → u ∈ Sr L r → u ≠ 0 →
      ∀ w ∈ Sr L r, ∃ c : ℂ, w = c • u := by
    intro r u h1 hu hu0 w hw
    have hle : Submodule.span ℂ {u} ≤ Sr L r := (Submodule.span_singleton_le_iff_mem _ _).2 hu
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hu0, h1])
    rw [← heq] at hw
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨c, hc.symm⟩
  have hzK : single j z ∈ Kr L i := mem_Kr.2 ⟨hz, single_ne hij z⟩
  have hz'K : single k z' ∈ Kr L i := mem_Kr.2 ⟨hz', single_ne hik z'⟩

  set T := Submodule.span ℂ (Set.range ![single j z, single k z'])
  have hT : finrank ℂ T ≤ 2 := by
    have := finrank_range_le_card (R := ℂ) ![single j z, single k z']
    rw [Fintype.card_fin] at this
    exact this
  have hTle : T ≤ Kr L i := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    fin_cases r
    · exact hzK
    · exact hz'K
  have hlt : T < Kr L i := lt_of_le_of_ne hTle (fun h => by rw [h] at hT; omega)
  obtain ⟨g, hg, hgT⟩ := IsConcreteLE.exists_of_lt hlt
  have hgT' : ∀ a b : ℂ, g ≠ a • single j z + b • single k z' := by
    rintro a b rfl
    apply hgT
    exact T.add_mem (T.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
      (T.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
  have hgT'' : ∀ a b : ℂ, g ≠ a • single k z' + b • single j z := by
    intro a b h; exact hgT' b a (by rw [h, add_comm])
  have hind := indep_row hij hik hjk hz0 hz (hS1 hsk hz' hz'0) hg hgT'
  have hind' := indep_row hik hij (Ne.symm hjk) hz'0 hz' (hS1 hsj hz hz0) hg hgT''
  set x : Fin 5 → ℂ := fun l => g (j, l)
  set y : Fin 5 → ℂ := fun l => g (k, l)
  set U := Submodule.span ℂ (Set.range ![z, x])
  set U' := Submodule.span ℂ (Set.range ![z', y])
  have hU2 : finrank ℂ U = 2 := by rw [finrank_span_eq_card hind]; simp
  have hU2' : finrank ℂ U' = 2 := by rw [finrank_span_eq_card hind']; simp
  have sz := Sr_sum he hz
  have sz' := Sr_sum he hz'
  have sx : ∑ l, x l = 0 := hI g hg
  have sy : ∑ l, y l = 0 := hIk g hg
  have memU : ∀ {a b u : Fin 5 → ℂ}, u ∈ Submodule.span ℂ (Set.range ![a, b]) →
      ∃ c d : ℂ, ∀ l, u l = c * a l + d * b l := by
    intro a b u hu
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
    refine ⟨c 0, c 1, fun l => ?_⟩
    rw [← hc]
    simp [Fin.sum_univ_two]
  have hsU : ∀ {a b : Fin 5 → ℂ}, ∑ l, a l = 0 → ∑ l, b l = 0 →
      ∀ u ∈ Submodule.span ℂ (Set.range ![a, b]), ∑ l, u l = 0 := by
    intro a b ha hb u hu
    obtain ⟨c, d, hcd⟩ := memU hu
    simp only [hcd, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb, mul_zero, add_zero]

  have rj : ∀ (a : Fin 3 × Fin 5 → ℂ) l, (single j z + a) (j, l) = z l + a (j, l) := by
    intro a l; simp [single_same]
  have rk : ∀ (a : Fin 3 × Fin 5 → ℂ) l, (single j z + a) (k, l) = a (k, l) := by
    intro a l; simp [single_ne (Ne.symm hjk)]
  have rj' : ∀ (a : Fin 3 × Fin 5 → ℂ) l, (a + single k z') (j, l) = a (j, l) := by
    intro a l; simp [single_ne hjk]
  have rk' : ∀ (a : Fin 3 × Fin 5 → ℂ) l, (a + single k z') (k, l) = a (k, l) + z' l := by
    intro a l; simp [single_same]
  obtain ⟨C4, h4⟩ := hP g hg
  obtain ⟨C1, h1⟩ := hP _ (Submodule.add_mem _ hzK hz'K)
  obtain ⟨Ca, ha⟩ := hP _ (Submodule.add_mem _ hzK hg)
  obtain ⟨Cb, hb⟩ := hP _ (Submodule.add_mem _ hg hz'K)
  have f1 : ∀ l, z l * z' l = C1 * η l := by
    intro l; have := h1 l
    rw [rj, rk] at this
    simp only [single_same, single_ne hij, single_ne (Ne.symm hjk), single_ne hjk] at this
    simpa using this
  have f2 : ∀ l, z l * y l = (Ca - C4) * η l := by
    intro l
    have e := ha l
    rw [rj, rk] at e
    linear_combination e - h4 l
  have f3 : ∀ l, x l * z' l = (Cb - C4) * η l := by
    intro l
    have e := hb l
    rw [rj', rk'] at e
    linear_combination e - h4 l
  have f4 : ∀ l, x l * y l = C4 * η l := h4
  apply lemmaHP U U' hU2.ge hU2'.ge (hsU sz sx) (hsU sz' sy) hη
  intro u hu u' hu'
  obtain ⟨c0, c1, hc⟩ := memU hu
  obtain ⟨d0, d1, hd⟩ := memU hu'
  refine ⟨c0 * d0 * C1 + c0 * d1 * (Ca - C4) + c1 * d0 * (Cb - C4) + c1 * d1 * C4, fun l => ?_⟩
  rw [hc l, hd l]
  linear_combination c0 * d0 * f1 l + c0 * d1 * f2 l + c1 * d0 * f3 l + c1 * d1 * f4 l

theorem closeHPI {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hki : finrank ℂ (Kr L i) = 3)
    (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1) (hkk : finrank ℂ (Kr L k) = 2)
    (hle : Kr L i ≤ Kr L j ⊔ Kr L k) : False := by
  have hQ := Q_zero_rho4 he hdim (Ne.symm hik) (Ne.symm hjk) hij hkk
  obtain ⟨hAB, -, -⟩ := lemma2n he (Ne.symm hik) (Ne.symm hjk) hij le_rfl hQ hkk.ge
  apply notI he hdim hij hik hjk hki hsj hsk
  intro v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hle hv)
  rw [rs_add]
  have h1 : rs a j = 0 := by simp [rs, (mem_Kr.1 ha).2]
  rw [h1, zero_add]
  exact (hAB b hb).2

end PEqualNP.Outside.L_gct_350.T3

namespace PEqualNP.Outside.L_gct_350.T3

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem map_add_ker (K : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : (Fin 3 × Fin 5 → ℂ) →ₗ[ℂ] V) :
    finrank ℂ (K.map f) + finrank ℂ (K ⊓ LinearMap.ker f : Submodule ℂ (Fin 3 × Fin 5 → ℂ))
      = finrank ℂ K := by
  let g := f ∘ₗ K.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  have hr : LinearMap.range g = K.map f := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hk : finrank ℂ (LinearMap.ker g) =
      finrank ℂ (K ⊓ LinearMap.ker f : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) := by
    have heq := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective K.subtype K.injective_subtype (LinearMap.ker g))
    have hm : (LinearMap.ker g).map K.subtype = K ⊓ LinearMap.ker f := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply, Submodule.mem_inf]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
      · rintro ⟨hx, hx0⟩; exact ⟨⟨x, hx⟩, hx0, rfl⟩
    rw [heq, hm]
  rw [hr, hk] at hrn
  exact hrn

def sgFull (j k : Fin 3) : (Fin 3 × Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) where
  toFun t := fun l => t (j, l) + t (k, l)
  map_add' a b := by funext l; simp only [Pi.add_apply]; ring
  map_smul' c a := by funext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem sgFull_apply (j k : Fin 3) (t : Fin 3 × Fin 5 → ℂ) (l : Fin 5) :
    sgFull j k t l = t (j, l) + t (k, l) := rfl

theorem eq_zero_of_rows {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {v : Fin 3 × Fin 5 → ℂ} (hi : ∀ l, v (i, l) = 0) (hj : ∀ l, v (j, l) = 0)
    (hk : ∀ l, v (k, l) = 0) : v = 0 := by
  funext ⟨p, l⟩
  rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  fin_cases p <;> first | exact hi l | exact hj l | exact hk l

theorem sq_line (N : Submodule ℂ (Fin 5 → ℂ)) {η : Fin 5 → ℂ}
    (h : ∀ a ∈ N, ∃ c : ℂ, ∀ l, a l * a l = c * η l) : finrank ℂ N ≤ 1 := by
  by_cases hη : η = 0
  · have : N = ⊥ := by
      rw [eq_bot_iff]; intro a ha
      obtain ⟨c, hc⟩ := h a ha
      rw [Submodule.mem_bot]; funext l
      have := hc l; rw [hη, Pi.zero_apply, mul_zero] at this
      exact mul_self_eq_zero.1 this
    rw [this, finrank_bot]; norm_num
  obtain ⟨m, hm⟩ : ∃ m, η m ≠ 0 := by
    by_contra hc; push_neg at hc; exact hη (funext hc)

  have key : ∀ a ∈ N, ∀ l, a l * a l * η m = a m * a m * η l := by
    intro a ha l
    obtain ⟨c, hc⟩ := h a ha
    rw [hc l, hc m]; ring
  by_cases hall : ∀ a ∈ N, a m = 0
  · have : N = ⊥ := by
      rw [eq_bot_iff]; intro a ha
      rw [Submodule.mem_bot]; funext l
      have := key a ha l
      rw [hall a ha, mul_zero, zero_mul] at this
      exact mul_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hm)
    rw [this, finrank_bot]; norm_num
  push_neg at hall
  obtain ⟨a0, ha0, ha0m⟩ := hall
  apply le_one_of_mul N a0
  intro a ha
  refine ⟨a m / a0 m, ?_⟩
  set a' := a - (a m / a0 m) • a0
  have ha' : a' ∈ N := N.sub_mem ha (N.smul_mem _ ha0)
  have ha'm : a' m = 0 := by
    simp only [a', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  have : a' = 0 := by
    funext l
    have := key a' ha' l
    rw [ha'm, mul_zero, zero_mul] at this
    exact mul_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hm)
  rw [← sub_eq_zero]; exact this

theorem three_supp {n : Fin 5 → ℂ} (hn : n ≠ 0) (hs : ∑ l, n l = 0) (hq : ∑ l, n l * n l = 0) :
    ∃ c d e, c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ n c ≠ 0 ∧ n d ≠ 0 ∧ n e ≠ 0 := by
  obtain ⟨c, d, hcd, hc, hd⟩ := two_supp n hn hs
  by_contra hcon
  push_neg at hcon
  have hoff : ∀ e, e ≠ c → e ≠ d → n e = 0 := by
    intro e h1 h2
    by_contra h3
    exact h3 (hcon c d e hcd (Ne.symm h1) (Ne.symm h2) hc hd)
  have h1 := hs
  rw [Finset.sum_eq_add_of_mem c d (Finset.mem_univ _) (Finset.mem_univ _) hcd
    (fun e _ he => hoff e he.1 he.2)] at h1
  have h2 := hq
  rw [Finset.sum_eq_add_of_mem c d (Finset.mem_univ _) (Finset.mem_univ _) hcd
    (fun e _ he => by rw [hoff e he.1 he.2, mul_zero])] at h2
  have : n d = -n c := by linear_combination h1
  rw [this] at h2
  apply hc
  have : n c * n c = 0 := by linear_combination h2 / 2
  exact mul_self_eq_zero.1 this

theorem lemmaM3j {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hki : finrank ℂ (Kr L i) = 3)
    (hsi : finrank ℂ (Sr L i) = 2) (hI : ∀ v ∈ Kr L i, rs v j = 0) :
    Sr L j ≠ ⊥ := by
  obtain ⟨η, -, hline⟩ := eta_line he hdim hki
  have hP : ∀ v ∈ Kr L i, ∃ c : ℂ, ∀ l, v (j, l) * v (k, l) = c * η l :=
    fun v hv => caseI_line he hij hik hjk hline hv (hI v hv)
  have hIk : ∀ v ∈ Kr L i, rs v k = 0 := by
    intro v hv
    obtain ⟨e1', -⟩ := e12_K he hij hik hjk (mem_Kr.1 hv).1 (mem_Kr.1 hv).2
    linear_combination e1' - hI v hv
  have hdot : ∀ v ∈ Kr L i, ∑ l, v (j, l) * v (k, l) = 0 := by
    intro v hv
    obtain ⟨-, e2'⟩ := e12_K he hij hik hjk (mem_Kr.1 hv).1 (mem_Kr.1 hv).2
    rw [hI v hv, hIk v hv] at e2'
    simp only [dot] at e2'
    linear_combination -e2'

  set one : Fin 5 → ℂ := fun _ => 1
  have hone : one ≠ 0 := by intro h; have := congrFun h 0; simp [one] at this
  have hnot : one ∉ Sr L i := by
    intro h; have := Sr_sum he h; simp [one] at this
  have hdisj : Sr L i ⊓ Submodule.span ℂ {one} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hone).2 hnot)
  have hX := Submodule.finrank_sup_add_finrank_inf_eq (Sr L i) (Submodule.span ℂ {one})
  rw [hdisj, finrank_bot, finrank_span_singleton hone, hsi] at hX
  have hW := dot_perp_dim (Sr L i ⊔ Submodule.span ℂ {one})
  set W := dotForm.orthogonal (Sr L i ⊔ Submodule.span ℂ {one})
  set Wσ := (Kr L i).map (sgFull j k)
  have hWσW : Wσ ≤ W := by
    rintro _ ⟨v, hv, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
    show dotForm (u + c) (sgFull j k v) = 0
    rw [map_add, LinearMap.add_apply]
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hc
    rw [map_smul, LinearMap.smul_apply, dotForm_apply, dotForm_apply]
    have h1 : ∑ l, u l * sgFull j k v l = 0 := by
      have := (SR he hij hik hjk hu (mem_Kr.1 hv).1).2.1
      rw [← this]; rfl
    have h2 : ∑ l, one l * sgFull j k v l = 0 := by
      simp only [one, one_mul, sgFull_apply, Finset.sum_add_distrib]
      have a := hI v hv; have b := hIk v hv
      simp only [rs] at a b; rw [a, b, add_zero]
    rw [h1, h2, smul_zero, add_zero]
  have hWσ2 : finrank ℂ Wσ ≤ 2 := by have := Submodule.finrank_mono hWσW; omega

  set N := (Kr L i ⊓ LinearMap.ker (sgFull j k) : Submodule ℂ (Fin 3 × Fin 5 → ℂ))
  have hrn : finrank ℂ Wσ + finrank ℂ N = 3 := by
    have := map_add_ker (Kr L i) (sgFull j k); rw [hki] at this; exact this
  have memN : ∀ v ∈ N, v ∈ Kr L i ∧ ∀ l, v (k, l) = -v (j, l) := by
    intro v hv
    refine ⟨hv.1, fun l => ?_⟩
    have := congrFun (LinearMap.mem_ker.1 hv.2) l
    rw [sgFull_apply, Pi.zero_apply] at this
    linear_combination this
  have hN1 : finrank ℂ N ≤ 1 := by
    have hrn2 := map_add_ker N (rowMap j)
    have hbot : (N ⊓ LinearMap.ker (rowMap j) : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      obtain ⟨hvK, hvk⟩ := memN v hv.1
      have hj : ∀ l, v (j, l) = 0 := fun l => congrFun (LinearMap.mem_ker.1 hv.2) l
      rw [Submodule.mem_bot]
      exact eq_zero_of_rows hij hik hjk (mem_Kr.1 hvK).2 hj (fun l => by rw [hvk, hj, neg_zero])
    rw [hbot, finrank_bot, add_zero] at hrn2
    have := sq_line (N.map (rowMap j)) (η := η) (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨hvK, hvk⟩ := memN v hv
      obtain ⟨c, hc⟩ := hP v hvK
      refine ⟨-c, fun l => ?_⟩
      have := hc l
      rw [hvk] at this
      show v (j, l) * v (j, l) = -c * η l
      linear_combination -this)
    omega
  have hNeq : finrank ℂ N = 1 := by omega
  have hWσ : finrank ℂ Wσ = 2 := by omega

  obtain ⟨vn, hvnN, hvn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show N ≠ ⊥ by intro hb; rw [hb, finrank_bot] at hNeq; omega)
  obtain ⟨hvnK, hvnk⟩ := memN vn hvnN
  set n : Fin 5 → ℂ := fun l => vn (j, l) with hndef
  have hn0 : n ≠ 0 := by
    intro h
    apply hvn0
    have hj : ∀ l, vn (j, l) = 0 := fun l => congrFun h l
    exact eq_zero_of_rows hij hik hjk (mem_Kr.1 hvnK).2 hj (fun l => by rw [hvnk, hj, neg_zero])
  have hns : ∑ l, n l = 0 := hI vn hvnK
  have hnn : ∑ l, n l * n l = 0 := by
    have := hdot vn hvnK
    simp only [hvnk] at this
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    rw [← this]; exact Finset.sum_congr rfl (fun l _ => by simp [hndef])
  obtain ⟨cn, hcn⟩ := hP vn hvnK
  have hcn' : ∀ l, n l * n l = -cn * η l := by
    intro l; have := hcn l; rw [hvnk] at this
    show vn (j, l) * vn (j, l) = -cn * η l
    linear_combination -this
  have hcn0 : cn ≠ 0 := by
    intro h; apply hn0; funext l
    have := hcn' l; rw [h, neg_zero, zero_mul] at this
    exact mul_self_eq_zero.1 this

  have hP1 : ∀ v ∈ Kr L i, ∃ c : ℂ, ∀ l, v (j, l) * v (k, l) = c * (n l * n l) := by
    intro v hv
    obtain ⟨c, hc⟩ := hP v hv
    refine ⟨-c / cn, fun l => ?_⟩
    rw [hc l, hcn' l]; field_simp

  have hP2 : ∀ v ∈ Kr L i, ∃ d : ℂ, ∀ l, n l ≠ 0 → v (k, l) - v (j, l) = d * n l := by
    intro v hv
    obtain ⟨c0, h0⟩ := hP1 v hv
    obtain ⟨c1, h1⟩ := hP1 (v + vn) (Submodule.add_mem _ hv hvnK)
    refine ⟨c1 - c0 + 1, fun l hl => ?_⟩
    have e := h1 l
    simp only [Pi.add_apply, hvnk] at e
    have e' : n l * ((v (k, l) - v (j, l)) - (c1 - c0 + 1) * n l) = 0 := by
      simp only [hndef] at *; linear_combination e - h0 l
    exact sub_eq_zero.1 ((mul_eq_zero.1 e').resolve_left hl)

  have hκ : ∀ v ∈ Kr L i, ∃ κ : ℂ, ∀ l, n l ≠ 0 →
      (v (j, l) + v (k, l)) * (v (j, l) + v (k, l)) = κ * (n l * n l) := by
    intro v hv
    obtain ⟨c0, h0⟩ := hP1 v hv
    obtain ⟨d, hd⟩ := hP2 v hv
    refine ⟨d * d + 4 * c0, fun l hl => ?_⟩
    have := hd l hl
    linear_combination (v (k, l) - v (j, l) + d * n l) * this + 4 * h0 l

  obtain ⟨c, d, e, hcd, hce, hde, hnc, hnd, hne⟩ := three_supp hn0 hns hnn

  have hdich : ∀ l, n l ≠ 0 → (∀ w ∈ Wσ, w l * n c - w c * n l = 0) ∨
      (∀ w ∈ Wσ, w l * n c + w c * n l = 0) := by
    intro l hl
    exact prod_zero_on Wσ (fun w => w l * n c - w c * n l) (fun w => w l * n c + w c * n l)
      (fun a b => by simp only [Pi.add_apply]; ring) (fun a b => by simp only [Pi.add_apply]; ring)
      (by
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨κ, hκv⟩ := hκ v hv
        have h1 := hκv l hl
        have h2 := hκv c hnc
        simp only [sgFull_apply]
        linear_combination (n c * n c) * h1 - (n l * n l) * h2)
  have hsign : ∀ l, n l ≠ 0 → ∀ w ∈ Wσ, w c = 0 → w l = 0 := by
    intro l hl w hw hwc
    rcases hdich l hl with h | h
    · have := h w hw; rw [hwc, zero_mul, sub_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hnc
    · have := h w hw; rw [hwc, zero_mul, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hnc
  have hWσs : ∀ w ∈ Wσ, ∑ l, w l = 0 := by
    rintro _ ⟨v, hv, rfl⟩
    simp only [sgFull_apply, Finset.sum_add_distrib]
    have a := hI v hv; have b := hIk v hv
    simp only [rs] at a b; rw [a, b, add_zero]

  obtain ⟨r, hr, hr0, hrc⟩ := exists_ker Wσ hWσ.ge c
  have hrT : ∀ l, n l ≠ 0 → r l = 0 := fun l hl => hsign l hl r hr hrc
  have hrs : ∑ l, r l = 0 := hWσs r hr
  obtain ⟨p, q, hpq, hcov⟩ := rest2 c d e hcd hce hde
  have hcov' : ∀ l, l = c ∨ l = d ∨ l = e ∨ l = p ∨ l = q := hcov
  obtain ⟨hrp, hrq⟩ := live_two hr0 hrs hcov' (hrT c hnc) (hrT d hnd) (hrT e hne)
  have hnp : n p = 0 := by by_contra h; exact hrp (hrT p h)
  have hnq : n q = 0 := by by_contra h; exact hrq (hrT q h)

  obtain ⟨vr, hvr, hvrr⟩ := hr
  obtain ⟨dr, hdr⟩ := hP2 vr hvr
  set v' := vr + (dr / 2) • vn with hv'def
  have hv'K : v' ∈ Kr L i := Submodule.add_mem _ hvr (Submodule.smul_mem _ _ hvnK)
  have rj : ∀ l, v' (j, l) = vr (j, l) + dr / 2 * n l := fun l => rfl
  have rk : ∀ l, v' (k, l) = vr (k, l) - dr / 2 * n l := fun l => by
    simp only [hv'def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvnk]; ring
  have hsr : ∀ l, vr (j, l) + vr (k, l) = r l := fun l => by rw [← hvrr]; rfl
  have zT : ∀ l, n l ≠ 0 → v' (j, l) = 0 ∧ v' (k, l) = 0 := by
    intro l hl
    have h1 := hsr l; rw [hrT l hl] at h1
    have h2 := hdr l hl
    rw [rj, rk]
    exact ⟨by linear_combination (1/2 : ℂ) * h1 - (1/2 : ℂ) * h2, by linear_combination (1/2 : ℂ) * h1 + (1/2 : ℂ) * h2⟩
  have zj : ∀ l, l ≠ p → l ≠ q → v' (j, l) = 0 := by
    intro l h1 h2
    rcases hcov' l with h | h | h | h | h
    · rw [h]; exact (zT c hnc).1
    · rw [h]; exact (zT d hnd).1
    · rw [h]; exact (zT e hne).1
    · exact absurd h h1
    · exact absurd h h2
  have zk : ∀ l, l ≠ p → l ≠ q → v' (k, l) = 0 := by
    intro l h1 h2
    rcases hcov' l with h | h | h | h | h
    · rw [h]; exact (zT c hnc).2
    · rw [h]; exact (zT d hnd).2
    · rw [h]; exact (zT e hne).2
    · exact absurd h h1
    · exact absurd h h2
  have sj : v' (j, q) = -v' (j, p) := by
    have := hI v' hv'K; simp only [rs] at this
    rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun l _ hl => zj l hl.1 hl.2)] at this
    linear_combination this
  have sk : v' (k, q) = -v' (k, p) := by
    have := hIk v' hv'K; simp only [rs] at this
    rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun l _ hl => zk l hl.1 hl.2)] at this
    linear_combination this
  have hdv : v' (j, p) * v' (k, p) = 0 := by
    have := hdot v' hv'K
    rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun l _ hl => by rw [zj l hl.1 hl.2, zero_mul])] at this
    rw [sj, sk] at this
    linear_combination this / 2
  have hsp : v' (j, p) + v' (k, p) = r p := by
    rw [rj, rk, hnp, ← hsr p]; ring
  rcases mul_eq_zero.1 hdv with h | h
  ·
    have hjz : ∀ l, v' (j, l) = 0 := by
      intro l
      by_cases hlp : l = p
      · rw [hlp, h]
      by_cases hlq : l = q
      · rw [hlq, sj, h, neg_zero]
      exact zj l hlp hlq
    have hkp : v' (k, p) ≠ 0 := by
      intro h0; apply hrp; rw [← hsp, h, h0, add_zero]
    have hkq : v' (k, q) ≠ 0 := by rw [sk]; exact neg_ne_zero.2 hkp

    have colj : ∀ v ∈ Kr L i, ∀ m, n m = 0 → v' (k, m) ≠ 0 → v (j, m) = 0 := by
      intro v hv m hnm hkm
      obtain ⟨c1, h1⟩ := hP1 (v + v') (Submodule.add_mem _ hv hv'K)
      obtain ⟨c0, h0⟩ := hP1 v hv
      have e1 := h1 m
      have e0 := h0 m
      simp only [Pi.add_apply, hjz m, add_zero, hnm, mul_zero] at e1
      simp only [hnm, mul_zero] at e0
      have : v (j, m) * v' (k, m) = 0 := by linear_combination e1 - e0
      exact (mul_eq_zero.1 this).resolve_right hkm
    have hpj : ∀ v ∈ Kr L i, v (j, p) = 0 := fun v hv => colj v hv p hnp hkp
    have hqj : ∀ v ∈ Kr L i, v (j, q) = 0 := fun v hv => colj v hv q hnq hkq

    obtain ⟨w0, hw0, hw0c⟩ : ∃ w ∈ Wσ, w c ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have := dim_le1_of_three Wσ hWσs hcd hce hde (fun w hw =>
        ⟨hcon w hw, hsign d hnd w hw (hcon w hw), hsign e hne w hw (hcon w hw)⟩)
      omega
    have Rd := (hdich d hnd).imp (fun h' => h' w0 hw0) (fun h' => h' w0 hw0)
    have Re := (hdich e hne).imp (fun h' => h' w0 hw0) (fun h' => h' w0 hw0)
    obtain ⟨vw, hvw, hvww⟩ := hw0
    have hσw : ∀ l, vw (j, l) + vw (k, l) = w0 l := fun l => by rw [← hvww]; rfl
    obtain ⟨dw, hdw⟩ := hP2 vw hvw
    have hsum3 : ∀ f : Fin 5 → ℂ, f p = 0 → f q = 0 → ∑ l, f l = f c + f d + f e := by
      intro f hp hq
      rw [← Finset.sum_subset (Finset.subset_univ {c, d, e})]
      · rw [Finset.sum_insert (by simp [hcd, hce]), Finset.sum_insert (by simp [hde]),
          Finset.sum_singleton, add_assoc]
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        rcases hcov' m with h' | h' | h' | h' | h'
        · exact absurd h' hm.1
        · exact absurd h' hm.2.1
        · exact absurd h' hm.2.2
        · rw [h', hp]
        · rw [h', hq]
    have hN : n c + n d + n e = 0 := by rw [← hsum3 n hnp hnq]; exact hns
    have hSj : vw (j, c) + vw (j, d) + vw (j, e) = 0 := by
      rw [← hsum3 (fun l => vw (j, l)) (hpj vw hvw) (hqj vw hvw)]; exact hI vw hvw
    have ac : 2 * vw (j, c) = w0 c - dw * n c := by linear_combination hσw c - hdw c hnc
    have ad : 2 * vw (j, d) = w0 d - dw * n d := by linear_combination hσw d - hdw d hnd
    have ae : 2 * vw (j, e) = w0 e - dw * n e := by linear_combination hσw e - hdw e hne
    have hE : w0 c + w0 d + w0 e = 0 := by
      linear_combination 2 * hSj - ac - ad - ae + dw * hN

    have Fd : w0 d * n c - w0 c * n d = 0 := by
      rcases Rd with h1 | h1
      · exact h1
      · exfalso
        rcases Re with h2 | h2
        · have h3 : w0 c * (2 * n d) = 0 := by
            linear_combination w0 c * hN - n c * hE + h1 + h2
          rcases mul_eq_zero.1 h3 with h4 | h4
          · exact hw0c h4
          · exact hnd (by linear_combination h4 / 2)
        · have h3 : w0 c * (2 * n c) = 0 := by
            linear_combination w0 c * hN + n c * hE - h1 - h2
          rcases mul_eq_zero.1 h3 with h4 | h4
          · exact hw0c h4
          · exact hnc (by linear_combination h4 / 2)
    have Fe : w0 e * n c - w0 c * n e = 0 := by
      rcases Re with h2 | h2
      · exact h2
      · exfalso
        have h3 : w0 c * (2 * n e) = 0 := by
          linear_combination w0 c * hN - n c * hE + Fd + h2
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact hw0c h4
        · exact hne (by linear_combination h4 / 2)
    set t := n c / w0 c with ht
    have tc : t * w0 c = n c := by rw [ht]; field_simp
    have td : t * w0 d = n d := by
      rw [ht]; field_simp; linear_combination Fd
    have te : t * w0 e = n e := by
      rw [ht]; field_simp; linear_combination Fe

    set v3 := t • vw + ((t * dw + 1) / 2) • vn with hv3def
    have hv3K : v3 ∈ Kr L i :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hvw) (Submodule.smul_mem _ _ hvnK)
    have r3j : ∀ l, v3 (j, l) = t * vw (j, l) + (t * dw + 1) / 2 * n l := fun l => rfl
    have r3k : ∀ l, v3 (k, l) = t * vw (k, l) - (t * dw + 1) / 2 * n l := fun l => by
      simp only [hv3def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvnk]; ring
    have bk : ∀ l, n l ≠ 0 → 2 * vw (k, l) = w0 l + dw * n l := fun l hl => by
      linear_combination hσw l + hdw l hl
    have v3j : ∀ l, v3 (j, l) = n l := by
      intro l
      rw [r3j]
      rcases hcov' l with h' | h' | h' | h' | h'
      · rw [h']; linear_combination (t / 2) * ac + (1 / 2 : ℂ) * tc
      · rw [h']; linear_combination (t / 2) * ad + (1 / 2 : ℂ) * td
      · rw [h']; linear_combination (t / 2) * ae + (1 / 2 : ℂ) * te
      · rw [h', hpj vw hvw, hnp]; ring
      · rw [h', hqj vw hvw, hnq]; ring
    have v3k : ∀ l, l ≠ p → l ≠ q → v3 (k, l) = 0 := by
      intro l h1 h2
      rw [r3k]
      rcases hcov' l with h' | h' | h' | h' | h'
      · rw [h']; linear_combination (t / 2) * bk c hnc + (1 / 2 : ℂ) * tc
      · rw [h']; linear_combination (t / 2) * bk d hnd + (1 / 2 : ℂ) * td
      · rw [h']; linear_combination (t / 2) * bk e hne + (1 / 2 : ℂ) * te
      · exact absurd h' h1
      · exact absurd h' h2
    have s3k : v3 (k, q) = -v3 (k, p) := by
      have := hIk v3 hv3K; simp only [rs] at this
      rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
        (fun l _ hl => v3k l hl.1 hl.2)] at this
      linear_combination this

    set v4 := v3 - (v3 (k, p) / v' (k, p)) • v' with hv4def
    have hv4K : v4 ∈ Kr L i := Submodule.sub_mem _ hv3K (Submodule.smul_mem _ _ hv'K)
    have v4j : ∀ l, v4 (j, l) = n l := fun l => by
      simp only [hv4def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hjz l, mul_zero, sub_zero, v3j l]
    have v4k : ∀ l, v4 (k, l) = 0 := by
      intro l
      simp only [hv4def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlp : l = p
      · rw [hlp]; field_simp; ring
      by_cases hlq : l = q
      · rw [hlq, s3k, sk]; field_simp; ring
      rw [v3k l hlp hlq, zk l hlp hlq]; ring
    refine Sr_ne_bot_of hij hik hjk (mem_Kr.1 hv4K).1 ?_ (mem_Kr.1 hv4K).2 v4k
    intro h0
    apply hn0
    funext l
    rw [← v4j l, h0]; rfl
  · have hkz : ∀ l, v' (k, l) = 0 := by
      intro l
      by_cases hlp : l = p
      · rw [hlp, h]
      by_cases hlq : l = q
      · rw [hlq, sk, h, neg_zero]
      exact zk l hlp hlq
    refine Sr_ne_bot_of hij hik hjk (mem_Kr.1 hv'K).1 ?_ (mem_Kr.1 hv'K).2 hkz
    intro h0
    apply hrp
    rw [← hsp, h, add_zero, h0]; rfl

theorem lemmaM3 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hki : finrank ℂ (Kr L i) = 3)
    (hsi : finrank ℂ (Sr L i) = 2) (hI : ∀ v ∈ Kr L i, rs v j = 0) :
    Sr L j ≠ ⊥ ∧ Sr L k ≠ ⊥ := by
  refine ⟨lemmaM3j he hdim hij hik hjk hki hsi hI, lemmaM3j he hdim hik hij (Ne.symm hjk) hki hsi ?_⟩
  intro v hv
  obtain ⟨e1', -⟩ := e12_K he hij hik hjk (mem_Kr.1 hv).1 (mem_Kr.1 hv).2
  linear_combination e1' - hI v hv

def C1Stmt : Prop :=
  ∀ {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)}, Sol L → finrank ℂ L = 6 →
    ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → finrank ℂ (Kr L i) = 3 →
      finrank ℂ (Sr L j) + finrank ℂ (Sr L k) ≤ 1 → ∀ x ∈ Kr L i, rs x j = 0 ∧ rs x k = 0

theorem closeM3 (hC1 : C1Stmt) {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L)
    (hdim : finrank ℂ L = 6) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hki : finrank ℂ (Kr L i) = 3) (hsi : finrank ℂ (Sr L i) = 2) (hsj : finrank ℂ (Sr L j) = 0)
    (hsk : finrank ℂ (Sr L k) ≤ 1) : False := by
  have hI := hC1 he hdim hij hik hjk hki (by omega)
  exact lemmaM3j he hdim hij hik hjk hki hsi (fun v hv => (hI v hv).1)
    (Submodule.finrank_eq_zero.1 hsj)

end PEqualNP.Outside.L_gct_350.T3

namespace PEqualNP.Outside.L_gct_350.T1

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem caseII_eta {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk3 : finrank ℂ (Kr L i) = 3)
    (hII : ∃ x ∈ Kr L i, rs x j ≠ 0) :
    ∃ eta : Fin 5 → ℂ, eta ≠ 0 ∧ ∑ l, eta l = 0 ∧ (∀ u ∈ Ur L i, ∑ l, u l * eta l = 0) ∧
      ∃ L00 : ℂ, (∀ z ∈ Sr L j, ∀ l, z l ≠ 0 → L00 * eta l = 1 / 2) ∧
        (∀ z ∈ Sr L k, ∀ l, z l ≠ 0 → L00 * eta l = 1 / 2) := by
  obtain ⟨x1, hx1, hA1⟩ := hII
  obtain ⟨x0, hx0, hA0, -, hmu0, hcol, -, eta, heta0, hetas, hetaU, L00, q0⟩ :=
    caseII_bundle he hdim hij hik hjk hk3 hx1 hA1
  refine ⟨eta, heta0, hetas, hetaU, L00, ?_, ?_⟩
  · intro z hz l hzl
    have hyL : single j z ∈ L := hz
    have hyK : single j z ∈ Kr L i := mem_Kr.2 ⟨hyL, single_ne hij z⟩
    have hAy : rs (single j z) j = 0 := by
      simp only [rs, single_same]; exact (SR he (Ne.symm hij) hjk hik hyL hyL).1
    have hm := hmu0 _ hyK hAy l
    rw [single_same, single_ne (Ne.symm hjk)] at hm
    have hx0k : x0 (k, l) = -1/2 := by
      have : (1 + 2 * x0 (k, l)) * z l = 0 := by linear_combination hm
      have := (mul_eq_zero.1 this).resolve_right hzl
      linear_combination this / 2
    have := q0 l
    rw [hx0k] at this
    linear_combination -this
  · intro z hz l hzl
    have hyL : single k z ∈ L := hz
    have hyK : single k z ∈ Kr L i := mem_Kr.2 ⟨hyL, single_ne hik z⟩
    have hAy : rs (single k z) j = 0 := by simp [rs, single_ne hjk]
    have hm := hmu0 _ hyK hAy l
    rw [single_same, single_ne hjk] at hm
    have hx0j : x0 (j, l) = 1/2 := by
      have : (2 * x0 (j, l) - 1) * z l = 0 := by linear_combination hm
      have := (mul_eq_zero.1 this).resolve_right hzl
      linear_combination this / 2
    have := q0 l
    rw [hx0j] at this
    linear_combination -this

theorem no_s022 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 0) (hsj : finrank ℂ (Sr L j) = 2) (hsk : finrank ℂ (Sr L k) = 2)
    (hkj : finrank ℂ (Kr L j) = 3) : False := by

  have hII : ∃ x ∈ Kr L j, rs x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact T3.lemmaM3j he hdim (Ne.symm hij) hjk hik hkj hsj h (Submodule.finrank_eq_zero.1 hsi)
  obtain ⟨eta, heta0, hetas, hetaU, L00, -, hpin⟩ :=
    caseII_eta he hdim (Ne.symm hij) hjk hik hkj hII

  have hSjU : ∀ z ∈ Sr L j, z ∈ Ur L j := fun z hz =>
    ⟨single j z, hz, by funext l; exact single_same j z l⟩
  have hperp : ∀ z ∈ Sr L j, ∀ z' ∈ Sr L k, ∑ l, z l * z' l = 0 := by
    intro z hz z' hz'
    have := (SR he (Ne.symm hij) hjk hik (hz : single j z ∈ L) (hz' : single k z' ∈ L)).2.1
    rw [← this]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [singleMap_apply, single_ne hik, single_same, zero_add]

  set one : Fin 5 → ℂ := fun _ => 1 with hone_def
  have hone : one ≠ 0 := by intro h; have := congrFun h 0; simp [one] at this
  have hnot : one ∉ Sr L j := by
    intro h
    have := Sr_sum he h
    simp [one] at this
  have hdisj : Sr L j ⊓ Submodule.span ℂ {one} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hone).2 hnot)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Sr L j) (Submodule.span ℂ {one})
  rw [hdisj, finrank_bot, finrank_span_singleton hone, hsj] at hsum
  have hp := dot_perp_dim (Sr L j ⊔ Submodule.span ℂ {one})
  set H := dotForm.orthogonal (Sr L j ⊔ Submodule.span ℂ {one}) with hHdef
  have hH2 : finrank ℂ H = 2 := by omega
  have memH : ∀ v : Fin 5 → ℂ, ∑ l, v l = 0 → (∀ z ∈ Sr L j, ∑ l, z l * v l = 0) → v ∈ H := by
    intro v hv1 hvS
    rw [hHdef, LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hn
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    show dotForm (a + c • one) v = 0
    simp only [dotForm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one, mul_one, add_mul,
      Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hv1, mul_zero, add_zero]
    exact hvS a ha
  have hSkH : Sr L k ≤ H := fun z' hz' =>
    memH z' (Sr_sum he hz') (fun z hz => hperp z hz z' hz')
  have hetaH : eta ∈ H := memH eta hetas (fun z hz => hetaU z (hSjU z hz))

  have hetaS : eta ∈ Sr L k := by
    by_contra hn
    have hle : Sr L k ⊔ Submodule.span ℂ {eta} ≤ H :=
      sup_le hSkH (Submodule.span_singleton_le_iff_mem _ _ |>.2 hetaH)
    have hdisj' : Sr L k ⊓ Submodule.span ℂ {eta} = ⊥ :=
      disjoint_iff.1 ((Submodule.disjoint_span_singleton' heta0).2 hn)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Sr L k) (Submodule.span ℂ {eta})
    rw [hdisj', finrank_bot, finrank_span_singleton heta0, hsk] at h1
    have := Submodule.finrank_mono hle
    omega

  obtain ⟨l1, l2, h1, h2, h12⟩ := two_vals eta heta0 hetas
  have e1 := hpin eta hetaS l1 h1
  have e2 := hpin eta hetaS l2 h2
  have hL : L00 * (eta l1 - eta l2) = 0 := by linear_combination e1 - e2
  have hL0 : L00 = 0 := (mul_eq_zero.1 hL).resolve_right (sub_ne_zero.2 h12)
  rw [hL0, zero_mul] at e1
  norm_num at e1

end PEqualNP.Outside.L_gct_350.T1

namespace PEqualNP.Outside.L_gct_350.T1

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem dim_le1_of_inj (P : Submodule ℂ (Fin 5 → ℂ)) (a : Fin 5)
    (h : ∀ w ∈ P, w a = 0 → w = 0) : finrank ℂ P ≤ 1 := by
  let ψ : P →ₗ[ℂ] ℂ :=
    { toFun := fun w => (w : Fin 5 → ℂ) a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    exact Subtype.ext (h w w.2 hw)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

theorem const3 (P : Submodule ℂ (Fin 5 → ℂ)) (h2 : 2 ≤ finrank ℂ P) {t1 t2 t3 p q : Fin 5}
    (h1 : t1 ≠ t2) (h2' : t1 ≠ t3) (h3 : t1 ≠ p) (h4 : t1 ≠ q) (h5 : t2 ≠ t3) (h6 : t2 ≠ p)
    (h7 : t2 ≠ q) (h8 : t3 ≠ p) (h9 : t3 ≠ q) (h10 : p ≠ q)
    (hP : ∀ w ∈ P, ∑ l, w l = 0 ∧ w p = 0 ∧ w q = 0) (v : Fin 5 → ℂ)
    (hv : ∀ w ∈ P, ∑ l, w l * v l = 0) : v t1 = v t3 ∧ v t2 = v t3 := by
  have S5 : ∀ f : Fin 5 → ℂ, ∑ l, f l = f t1 + f t2 + f t3 + f p + f q := fun f =>
    sum5 f h1 h2' h3 h4 h5 h6 h7 h8 h9 h10
  have key : ∀ w ∈ P, (v t1 - v t3) * w t1 + (v t2 - v t3) * w t2 = 0 := by
    intro w hw
    obtain ⟨hs, hp, hq⟩ := hP w hw
    have e := hv w hw
    rw [S5] at hs e
    rw [hp, hq] at hs e
    linear_combination e - v t3 * hs
  have hzero : ∀ w ∈ P, w t1 = 0 → w t2 = 0 → w = 0 := by
    intro w hw e1 e2
    obtain ⟨hs, hp, hq⟩ := hP w hw
    rw [S5, e1, e2, hp, hq] at hs
    funext l
    simp only [Pi.zero_apply]
    rcases five_cover t1 t2 t3 p q l h1 h2' h3 h4 h5 h6 h7 h8 h9 h10 with h | h | h | h | h <;>
      rw [h]
    · exact e1
    · exact e2
    · linear_combination hs
    · exact hp
    · exact hq
  by_contra hne
  by_cases hb : v t2 - v t3 = 0
  · have ha : v t1 - v t3 ≠ 0 := by
      intro ha; apply hne; exact ⟨by linear_combination ha, by linear_combination hb⟩
    have := dim_le1_of_inj P t2 (fun w hw e2 => hzero w hw (by
      have := key w hw
      rw [hb, e2, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left ha) e2)
    omega
  · have := dim_le1_of_inj P t1 (fun w hw e1 => hzero w hw e1 (by
      have := key w hw
      rw [e1, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_left hb))
    omega

theorem no_b011c1 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 0) (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1)
    (hkj : finrank ℂ (Kr L j) = 3) (hkk : finrank ℂ (Kr L k) = 2)
    (hle : Kr L k ≤ Kr L i ⊔ Kr L j) : False := by
  have hSi : Sr L i = ⊥ := Submodule.finrank_eq_zero.1 hsi
  obtain ⟨z2, hz2, hz20⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => by rw [h, finrank_bot] at hsk; omega : Sr L k ≠ ⊥)
  have hz2L : single k z2 ∈ L := hz2
  have hs2 : ∑ l, z2 l = 0 := Sr_sum he hz2

  have hQk := Q_zero_rho4 he hdim (Ne.symm hik) (Ne.symm hjk) hij hkk
  obtain ⟨hABk, -, -⟩ := lemma2n he (Ne.symm hik) (Ne.symm hjk) hij le_rfl hQk (by omega)
  have hPj : finrank ℂ ((Kr L k).map (rowMap j)) = 2 := by
    have := proj_dim L (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij); omega
  have hPi : finrank ℂ ((Kr L k).map (rowMap i)) = 1 := by
    have := proj_dim L (Ne.symm hik) (Ne.symm hjk) hij; omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => by rw [h, finrank_bot] at hPi; omega : (Kr L k).map (rowMap i) ≠ ⊥)
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.1 hu
  have hgi : ∃ l, g (i, l) ≠ 0 := by
    by_contra h; push_neg at h; exact hu0 (funext h)
  obtain ⟨p, q, hpq, hProw, hPj0⟩ := lemmaP12 he hdim (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij)
    hkk (by omega) hg hgi
  have hgsum : g (i, p) + g (i, q) = 0 := by
    have := (hABk g hg).1
    simp only [rs] at this
    rwa [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun c _ hc => hProw g hg c hc.1 hc.2)] at this
  have hgp : g (i, p) ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := hgi
    apply hl
    by_cases hlp : l = p
    · rw [hlp]; exact h0
    by_cases hlq : l = q
    · rw [hlq]; linear_combination hgsum - h0
    exact hProw g hg l hlp hlq

  obtain ⟨t1, t2, t3, h12, h13, h23, h1p, h1q, h2p, h2q, h3p, h3q, -⟩ := rest3 p q hpq
  have S5 : ∀ f : Fin 5 → ℂ, ∑ l, f l = f t1 + f t2 + f t3 + f p + f q := fun f =>
    sum5 f h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq

  obtain ⟨a0, ha0, b, hb, hab⟩ := Submodule.mem_sup.1 (hle hg)
  have hbi : ∀ l, b (i, l) = g (i, l) := by
    intro l
    have := congrFun hab (i, l)
    simp only [Pi.add_apply, (mem_Kr.1 ha0).2 l, zero_add] at this
    exact this

  have hz2perp : ∀ w ∈ (Kr L k).map (rowMap j), ∑ l, w l * z2 l = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a', ha', b', hb', hab'⟩ := Submodule.mem_sup.1 (hle hx)
    have := (SR he (Ne.symm hik) (Ne.symm hjk) hij hz2L (mem_Kr.1 ha').1).2.1
    rw [← this]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have e := congrFun hab' (j, l)
    simp only [Pi.add_apply, (mem_Kr.1 hb').2 l, add_zero] at e
    show x (j, l) * z2 l = z2 l * (a' (i, l) + a' (j, l))
    rw [(mem_Kr.1 ha').2 l, ← e]; ring
  have hPprop : ∀ w ∈ (Kr L k).map (rowMap j), ∑ l, w l = 0 ∧ w p = 0 ∧ w q = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hABk x hx).2, (hPj0 x hx).1, (hPj0 x hx).2⟩
  obtain ⟨hz1c, hz2c⟩ := const3 _ (by omega) h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq hPprop z2
    hz2perp

  have hz2pq : z2 p = z2 q := by
    have := (SR he (Ne.symm hik) (Ne.symm hjk) hij hz2L (mem_Kr.1 hb).1).2.1
    simp only [(mem_Kr.1 hb).2, add_zero, hbi] at this
    rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun c _ hc => by rw [hProw g hg c hc.1 hc.2, mul_zero])] at this
    have h : (z2 p - z2 q) * g (i, p) = 0 := by linear_combination this - z2 q * hgsum
    linear_combination (mul_eq_zero.1 h).resolve_right hgp
  have hz2t : z2 t3 ≠ 0 := by
    intro h0
    apply hz20
    have hp0 : z2 p = 0 := by
      have := hs2
      rw [S5, hz1c, hz2c, h0, hz2pq] at this
      linear_combination this / 2 + hz2pq
    funext l
    simp only [Pi.zero_apply]
    rcases five_cover t1 t2 t3 p q l h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq with h | h | h | h | h <;>
      rw [h]
    · rw [hz1c, h0]
    · rw [hz2c, h0]
    · exact h0
    · exact hp0
    · rw [← hz2pq, hp0]
  have hz2nz : ∀ l, z2 l ≠ 0 := by
    have hp0 : z2 p ≠ 0 := by
      intro hp0
      apply hz2t
      have := hs2
      rw [S5, hz1c, hz2c, hp0, ← hz2pq, hp0] at this
      linear_combination this / 3
    intro l
    rcases five_cover t1 t2 t3 p q l h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq with h | h | h | h | h <;>
      rw [h]
    · rw [hz1c]; exact hz2t
    · rw [hz2c]; exact hz2t
    · exact hz2t
    · exact hp0
    · rw [← hz2pq]; exact hp0

  have hI := C1 he hdim (Ne.symm hij) hjk hik hkj (by omega)
  obtain ⟨eta, heta⟩ := rho3_eta he hdim hkj
  have hline := rho3_line he hdim (Ne.symm hij) hjk hik hkj heta
  have hetaU := heta.2.2.1
  have hQj : ∀ x ∈ Kr L j, ∃ c : ℂ, ∀ l, 2 * x (i, l) * x (k, l) = c * eta l := by
    intro x hx
    obtain ⟨c, hc⟩ := hline x hx
    refine ⟨c, fun l => ?_⟩
    have := hc l
    rw [Qf_K he (Ne.symm hij) hjk hik hx l, (hI x hx).1] at this
    linear_combination this
  have hz2K : single k z2 ∈ Kr L j := mem_Kr.2 ⟨hz2L, single_ne hjk z2⟩
  have hpol : ∀ x ∈ Kr L j, ∃ d : ℂ, ∀ l, x (i, l) * z2 l = d * eta l := by
    intro x hx
    obtain ⟨c1, hc1⟩ := hQj x hx
    obtain ⟨c2, hc2⟩ := hQj _ (add_mem hx hz2K)
    refine ⟨(c2 - c1) / 2, fun l => ?_⟩
    have e2 := hc2 l
    have e1 := hc1 l
    simp only [Pi.add_apply, single_ne hik, single_same, add_zero] at e2
    linear_combination e2 / 2 - e1 / 2

  obtain ⟨he1, he2⟩ := const3 _ (by omega) h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq hPprop eta
    (by rintro _ ⟨x, hx, rfl⟩; exact hetaU _ ⟨x, (mem_Kr.1 hx).1, rfl⟩)
  have hXdim : finrank ℂ ((Kr L j).map (rowMap i)) = 2 := by
    have := proj_dim L (Ne.symm hij) hjk hik; omega
  by_cases hT : eta t3 = 0
  ·
    have hvan : ∀ x ∈ Kr L j, ∀ l, eta l = 0 → x (i, l) = 0 := by
      intro x hx l hl
      obtain ⟨d, hd⟩ := hpol x hx
      have := hd l
      rw [hl, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (hz2nz l)
    have := dim_le1_of_three ((Kr L j).map (rowMap i))
      (by rintro _ ⟨x, hx, rfl⟩; exact (hI x hx).1) h12 h13 h23
      (by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨hvan x hx t1 (by rw [he1, hT]), hvan x hx t2 (by rw [he2, hT]), hvan x hx t3 hT⟩)
    omega
  ·
    obtain ⟨d, hd⟩ := hpol b hb
    obtain ⟨c, hc⟩ := hQj b hb
    have hep : eta p ≠ 0 := by
      intro h0
      have := hd p
      rw [h0, mul_zero, hbi] at this
      exact hgp ((mul_eq_zero.1 this).resolve_right (hz2nz p))
    have heq : eta q ≠ 0 := by
      intro h0
      have := hd q
      rw [h0, mul_zero, hbi] at this
      have hgq := (mul_eq_zero.1 this).resolve_right (hz2nz q)
      exact hgp (by linear_combination hgsum - hgq)
    have hetanz : ∀ l, eta l ≠ 0 := by
      intro l
      rcases five_cover t1 t2 t3 p q l h12 h13 h1p h1q h23 h2p h2q h3p h3q hpq with h | h | h | h | h <;>
        rw [h]
      · rw [he1]; exact hT
      · rw [he2]; exact hT
      · exact hT
      · exact hep
      · exact heq
    have hd0 : d ≠ 0 := by
      intro h0
      have := hd p
      rw [h0, zero_mul, hbi] at this
      exact hgp ((mul_eq_zero.1 this).resolve_right (hz2nz p))

    have hrowk : ∀ l, b (k, l) = c / (2 * d) * z2 l := by
      intro l
      have e1 := hc l
      have e2 := hd l
      have h : eta l * (2 * d * b (k, l) - c * z2 l) = 0 := by
        linear_combination z2 l * e1 - 2 * b (k, l) * e2
      have h' := (mul_eq_zero.1 h).resolve_left (hetanz l)
      rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero hd0)]
      linear_combination h'
    set y : Fin 3 × Fin 5 → ℂ := b - (c / (2 * d)) • single k z2 with hy
    have hyL : y ∈ L := sub_mem (mem_Kr.1 hb).1 (Submodule.smul_mem _ _ hz2L)
    have hyj : ∀ l, y (j, l) = 0 := by
      intro l
      simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, (mem_Kr.1 hb).2 l,
        single_ne hjk, mul_zero, sub_zero]
    have hyk : ∀ l, y (k, l) = 0 := by
      intro l
      simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, single_same, hrowk l, sub_self]
    have hy0 : y = 0 := by
      by_contra hne
      exact Sr_ne_bot_of (Ne.symm hij) hjk hik hyL hne hyj hyk hSi
    have := congrFun hy0 (i, p)
    simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, single_ne hik, mul_zero, sub_zero,
      Pi.zero_apply, hbi] at this
    exact hgp this

end PEqualNP.Outside.L_gct_350.T1

namespace PEqualNP.Outside.L_gct_350.T1

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem single_of_rows {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {y : Fin 3 × Fin 5 → ℂ} (hj : ∀ l, y (j, l) = 0) (hk : ∀ l, y (k, l) = 0) :
    single i (fun l => y (i, l)) = y := by
  funext ⟨p, l⟩
  rcases fin3 hij hik hjk p with rfl | rfl | rfl
  · exact single_same _ _ l
  · rw [single_ne (Ne.symm hij), hj l]
  · rw [single_ne (Ne.symm hik), hk l]

theorem meet {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hkj : finrank ℂ (Kr L j) = 3) (hsj : finrank ℂ (Sr L j) = 2)
    (hsum : finrank ℂ (Sr L i) + finrank ℂ (Sr L k) = 3) :
    ∃ n : Fin 5 → ℂ, n ≠ 0 ∧ n ∈ Sr L i ∧ n ∈ Sr L k := by

  have hinf : ((Kr L j ⊓ Kr L k) ⊓ (Kr L j ⊓ Kr L i) : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨hxj, hxk⟩, -, hxi⟩
    rw [Submodule.mem_bot]
    exact ext3 hij hik hjk (mem_Kr.1 hxi).2 (mem_Kr.1 hxj).2 (mem_Kr.1 hxk).2
  have hS := Submodule.finrank_sup_add_finrank_inf_eq (Kr L j ⊓ Kr L k) (Kr L j ⊓ Kr L i)
  rw [hinf, finrank_bot, finrank_KK hij hik hjk, finrank_KK (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij)]
    at hS
  have hSeq : (Kr L j ⊓ Kr L k) ⊔ (Kr L j ⊓ Kr L i) = Kr L j :=
    Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left) (by omega)

  set one : Fin 5 → ℂ := fun _ => 1 with hone_def
  have hone : one ≠ 0 := by intro h; have := congrFun h 0; simp [one] at this
  have hnot : one ∉ Sr L j := by
    intro h
    have := Sr_sum he h
    simp [one] at this
  have hdisj : Sr L j ⊓ Submodule.span ℂ {one} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hone).2 hnot)
  have hsum1 := Submodule.finrank_sup_add_finrank_inf_eq (Sr L j) (Submodule.span ℂ {one})
  rw [hdisj, finrank_bot, finrank_span_singleton hone, hsj] at hsum1
  have hp := dot_perp_dim (Sr L j ⊔ Submodule.span ℂ {one})
  set H := dotForm.orthogonal (Sr L j ⊔ Submodule.span ℂ {one}) with hHdef
  have hH2 : finrank ℂ H = 2 := by omega

  let φ : Kr L j →ₗ[ℂ] (Fin 5 → ℂ) :=
    { toFun := fun x => fun l => (x : Fin 3 × Fin 5 → ℂ) (i, l) + (x : Fin 3 × Fin 5 → ℂ) (k, l)
      map_add' := fun x y => by funext l; simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c x => by
        funext l; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hrange : LinearMap.range φ ≤ H := by
    rintro _ ⟨x, rfl⟩
    rw [hHdef, LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hn
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    have hxL := (mem_Kr.1 x.2).1
    have h1 := (SR he (Ne.symm hij) hjk hik ha hxL).2.1
    have h2 := (he _ hxL).1
    rw [e1_row hij hik hjk] at h2
    have hxj : rs (x : Fin 3 × Fin 5 → ℂ) j = 0 := by simp [rs, (mem_Kr.1 x.2).2]
    show dotForm (a + c • one) (φ x) = 0
    simp only [dotForm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one, mul_one, add_mul,
      Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    have h3 : ∑ l, φ x l = 0 := by
      show ∑ l, ((x : Fin 3 × Fin 5 → ℂ) (i, l) + (x : Fin 3 × Fin 5 → ℂ) (k, l)) = 0
      rw [Finset.sum_add_distrib]
      simp only [rs] at h2 hxj
      linear_combination h2 - hxj
    rw [h3, mul_zero, add_zero]
    exact h1
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hr := Submodule.finrank_mono hrange
  have hker : LinearMap.ker φ ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hrn
    omega
  obtain ⟨⟨x, hxK⟩, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hφ : ∀ l, x (i, l) + x (k, l) = 0 := fun l => congrFun hxker l

  rw [← hSeq] at hxK
  obtain ⟨y, ⟨hyj, hyk⟩, y', ⟨hy'j, hy'i⟩, hxy⟩ := Submodule.mem_sup.1 hxK
  have hyL := (mem_Kr.1 hyj).1
  have hy'L := (mem_Kr.1 hy'i).1
  refine ⟨fun l => y (i, l), ?_, ?_, ?_⟩
  · intro h0
    apply hx0
    apply Subtype.ext
    show x = 0
    have hy0 : y = 0 := ext3 hij hik hjk (fun l => congrFun h0 l) (mem_Kr.1 hyj).2 (mem_Kr.1 hyk).2
    have hy'0 : y' = 0 := by
      apply ext3 hij hik hjk (mem_Kr.1 hy'i).2 (mem_Kr.1 hy'j).2
      intro l
      have e := hφ l
      rw [← hxy] at e
      simp only [Pi.add_apply, (mem_Kr.1 hy'i).2 l, add_zero, (mem_Kr.1 hyk).2 l, zero_add] at e
      have := congrFun h0 l
      simp only [Pi.zero_apply] at this
      linear_combination e - this
    rw [← hxy, hy0, hy'0, add_zero]
  · show single i (fun l => y (i, l)) ∈ L
    rw [single_of_rows hij hik hjk (mem_Kr.1 hyj).2 (mem_Kr.1 hyk).2]
    exact hyL
  · have hy'k : single k (fun l => y' (k, l)) = y' :=
      single_of_rows (Ne.symm hik) (Ne.symm hjk) hij (mem_Kr.1 hy'i).2
        (mem_Kr.1 hy'j).2
    have hmem : (fun l => y' (k, l)) ∈ Sr L k := by
      show single k (fun l => y' (k, l)) ∈ L
      rw [hy'k]; exact hy'L
    have heq : (fun l => y (i, l)) = -(fun l => y' (k, l)) := by
      funext l
      have e := hφ l
      rw [← hxy] at e
      simp only [Pi.add_apply, (mem_Kr.1 hy'i).2 l, add_zero, (mem_Kr.1 hyk).2 l, zero_add] at e
      simp only [Pi.neg_apply]
      linear_combination e
    rw [heq]
    exact neg_mem hmem

theorem no_s122 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 1) (hsj : finrank ℂ (Sr L j) = 2) (hsk : finrank ℂ (Sr L k) = 2)
    (hkj : finrank ℂ (Kr L j) = 3) (hkk : finrank ℂ (Kr L k) = 3) : False := by
  obtain ⟨n, hn0, hni, hnk⟩ := meet he hij hik hjk hkj hsj (by omega)
  obtain ⟨n', hn'0, hn'i, hn'j⟩ := meet he hik hij (Ne.symm hjk) hkk hsk (by omega)

  have hline : ∀ w ∈ Sr L i, ∃ c : ℂ, w = c • n := by
    intro w hw
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨n, hni⟩ : Sr L i)
      (fun h => hn0 (congrArg Subtype.val h))).1 hsi ⟨w, hw⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  obtain ⟨c, hc⟩ := hline n' hn'i
  have hc0 : c ≠ 0 := by rintro rfl; apply hn'0; rw [hc, zero_smul]
  have hnj : n ∈ Sr L j := by
    have : n = c⁻¹ • n' := by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [this]; exact Submodule.smul_mem _ _ hn'j

  have hperp : ∀ u ∈ Ur L j, ∑ l, u l * n l = 0 := by
    rintro _ ⟨v, hv, rfl⟩
    have h1 := (SR he hij hik hjk hni hv).2.1
    have h2 := (SR he (Ne.symm hik) (Ne.symm hjk) hij hnk hv).2.1
    have h3 := (SR he (Ne.symm hij) hjk hik hnj hv).2.1
    show ∑ l, v (j, l) * n l = 0
    have e : ∑ l, v (j, l) * n l = ((∑ l, n l * (v (j, l) + v (k, l))) + ∑ l, n l * (v (i, l) + v (j, l))
        - ∑ l, n l * (v (i, l) + v (k, l))) / 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [e, h1, h2, h3]; ring
  obtain ⟨eta, heta⟩ := rho3_eta he hdim hkj
  obtain ⟨d, hd⟩ := heta.2.2.2 n (Sr_sum he hni) (fun u hu => by
    rw [← hperp u hu])
  have hd0 : d ≠ 0 := by rintro rfl; apply hn0; rw [hd, zero_smul]

  have hxK : single i n + single k n ∈ Kr L j :=
    mem_Kr.2 ⟨add_mem hni hnk, fun l => by simp [single_ne (Ne.symm hij), single_ne hjk]⟩
  obtain ⟨lam, hlam⟩ := rho3_line he hdim (Ne.symm hij) hjk hik hkj heta _ hxK
  have hQ : ∀ l, 2 * n l * n l = lam * eta l := by
    intro l
    have := hlam l
    rw [Qf_K he (Ne.symm hij) hjk hik hxK l] at this
    have hrs : rs (single i n + single k n) i = 0 := by
      rw [rs_add]
      simp only [rs, single_same, single_ne hik, Finset.sum_const_zero, add_zero]
      exact Sr_sum he hni
    rw [hrs] at this
    simp only [Pi.add_apply, single_same, single_ne hik, single_ne (Ne.symm hik), add_zero,
      zero_add] at this
    linear_combination this
  obtain ⟨l1, l2, h1, h2, h12⟩ := two_vals eta heta.1 heta.2.1
  have e1 := hQ l1
  have e2 := hQ l2
  have hn1 : n l1 = d * eta l1 := by rw [hd]; rfl
  have hn2 : n l2 = d * eta l2 := by rw [hd]; rfl
  rw [hn1] at e1
  rw [hn2] at e2
  have f1 : eta l1 * (2 * d ^ 2 * eta l1 - lam) = 0 := by linear_combination e1
  have f2 : eta l2 * (2 * d ^ 2 * eta l2 - lam) = 0 := by linear_combination e2
  have g1 := (mul_eq_zero.1 f1).resolve_left h1
  have g2 := (mul_eq_zero.1 f2).resolve_left h2
  have : (2 * d ^ 2) * (eta l1 - eta l2) = 0 := by linear_combination g1 - g2
  rcases mul_eq_zero.1 this with h | h
  · exact hd0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h / 2))
  · exact h12 (by linear_combination h)

end PEqualNP.Outside.L_gct_350.T1

namespace PEqualNP.Outside.L_gct_350.T2.LemmaC

open Module

theorem span_eq_left_of_witness (S₁ S₂ : Submodule ℂ (Fin 5 → ℂ))
    (h₁ : Module.finrank ℂ S₁ = 2)
    (hP : Module.finrank ℂ (Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y}) ≤ 2)
    (hw : ∃ y ∈ S₂, ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ S₁, ∀ l, x l ≠ 0 → y l = c) :
    Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} = S₁ := by
  obtain ⟨y, hy, c, hc, hyc⟩ := hw
  have hle : S₁ ≤ Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} := by
    intro x hx
    have hxy : x * y = c • x := by
      funext l
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h : x l = 0
      · simp [h]
      · rw [hyc x hx l h, mul_comm]
    have hmem : x * y ∈ Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} :=
      Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
    rw [hxy] at hmem
    have := Submodule.smul_mem _ c⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

theorem lemmaC_of_witness : ∀ (S₁ S₂ : Submodule ℂ (Fin 5 → ℂ)),
  Module.finrank ℂ S₁ = 2 → Module.finrank ℂ S₂ = 2 →
  (∀ x ∈ S₁, ∑ i, x i = 0) → (∀ y ∈ S₂, ∑ i, y i = 0) →
  (∀ x ∈ S₁, ∀ y ∈ S₂, ∑ i, x i * y i = 0) →
  Module.finrank ℂ (Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y}) ≤ 2 →
  (∃ y ∈ S₂, ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ S₁, ∀ l, x l ≠ 0 → y l = c) →
  Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} = S₁ ∨
  Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} = S₂ := by
  intro S₁ S₂ h₁ _ _ _ _ hP hw
  exact Or.inl (span_eq_left_of_witness S₁ S₂ h₁ hP hw)

def Φ (i j : Fin 5) : (Fin 5 → ℂ) →ₗ[ℂ] ℂ × ℂ × ℂ where
  toFun v := (v i, v j, ∑ l, v l)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum]

theorem exists_third (i j : Fin 5) : ∃ k, k ≠ i ∧ k ≠ j := by
  revert i j; decide

theorem Φ_surj (i j : Fin 5) (hij : i ≠ j) : Function.Surjective (Φ i j) := by
  obtain ⟨k, hki, hkj⟩ := exists_third i j
  rintro ⟨p, q, r⟩
  refine ⟨Pi.single i p + Pi.single j q + Pi.single k (r - p - q), ?_⟩
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_add_distrib,
    Finset.sum_pi_single', Finset.mem_univ, ite_true]
  simp [Pi.single_apply, hij, hij.symm, hki, hkj, hki.symm, hkj.symm]

theorem finrank_ker_Φ (i j : Fin 5) (hij : i ≠ j) :
    Module.finrank ℂ (LinearMap.ker (Φ i j)) ≤ 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Φ i j)
  rw [LinearMap.range_eq_top.mpr (Φ_surj i j hij), finrank_top] at h
  simp at h
  omega

theorem lemmaC_of_two_zeros : ∀ (S₁ S₂ : Submodule ℂ (Fin 5 → ℂ)),
  Module.finrank ℂ S₁ = 2 → Module.finrank ℂ S₂ = 2 →
  (∀ x ∈ S₁, ∑ i, x i = 0) → (∀ y ∈ S₂, ∑ i, y i = 0) →
  (∀ x ∈ S₁, ∀ y ∈ S₂, ∑ i, x i * y i = 0) →
  Module.finrank ℂ (Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y}) ≤ 2 →
  (∃ i j : Fin 5, i ≠ j ∧ ∀ x ∈ S₁, x i = 0 ∧ x j = 0) →
  Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} = S₁ ∨
  Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} = S₂ := by
  intro S₁ S₂ h₁ h₂ hs₁ hs₂ horth hP hz
  obtain ⟨i, j, hij, hZ⟩ := hz
  obtain ⟨k, hki, hkj⟩ := exists_third i j

  have hS₁le : S₁ ≤ LinearMap.ker (Φ i j) := by
    intro x hx
    simp only [LinearMap.mem_ker, Φ, LinearMap.coe_mk, AddHom.coe_mk, (hZ x hx).1, (hZ x hx).2,
      hs₁ x hx, Prod.mk_zero_zero]
  have hS₁eq : S₁ = LinearMap.ker (Φ i j) :=
    Submodule.eq_of_le_of_finrank_le hS₁le (by rw [h₁]; exact finrank_ker_Φ i j hij)

  have hconst : ∀ y ∈ S₂, ∀ a, a ≠ i → a ≠ j → y a = y k := by
    intro y hy a hai haj
    have hmem : (Pi.single a 1 - Pi.single k 1 : Fin 5 → ℂ) ∈ S₁ := by
      rw [hS₁eq]
      simp only [LinearMap.mem_ker, Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
        Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]
      simp [Pi.single_apply, hai.symm, haj.symm, hki.symm, hkj.symm]
    have h := horth _ hmem y hy
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact sub_eq_zero.mp h

  have hex : ∃ y ∈ S₂, y k ≠ 0 := by
    by_contra hne
    push Not at hne
    have hle : S₂ ≤ Submodule.span ℂ {(Pi.single i 1 - Pi.single j 1 : Fin 5 → ℂ)} := by
      intro y hy
      have hoff : ∀ a, a ≠ i → a ≠ j → y a = 0 := fun a hai haj => by
        rw [hconst y hy a hai haj, hne y hy]
      have hsum : y i + y j = 0 := by
        rw [← hs₂ y hy, Finset.sum_eq_add_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij]
        intro c _ hc
        exact hoff c hc.1 hc.2
      rw [Submodule.mem_span_singleton]
      refine ⟨y i, ?_⟩
      funext l
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
      by_cases hli : l = i
      · subst hli; simp [hij]
      · by_cases hlj : l = j
        · subst hlj; simp [hli]; linear_combination -hsum
        · simp [hli, hlj, hoff l hli hlj]
    have h2 := finrank_span_le_card (R := ℂ) ({(Pi.single i 1 - Pi.single j 1 : Fin 5 → ℂ)} : Set (Fin 5 → ℂ))
    have := (Submodule.finrank_mono hle : Module.finrank ℂ S₂ ≤ _)
    simp at h2
    omega
  obtain ⟨y, hy, hyk⟩ := hex
  left
  refine span_eq_left_of_witness S₁ S₂ h₁ hP ⟨y, hy, y k, hyk, ?_⟩
  intro x hx l hl
  have hli : l ≠ i := fun h => hl (h ▸ (hZ x hx).1)
  have hlj : l ≠ j := fun h => hl (h ▸ (hZ x hx).2)
  exact hconst y hy l hli hlj

theorem lemmaC_of_supported_in_zeros : ∀ (S₁ S₂ : Submodule ℂ (Fin 5 → ℂ)),
  Module.finrank ℂ S₁ = 2 → Module.finrank ℂ S₂ = 2 →
  (∀ x ∈ S₁, ∑ i, x i = 0) → (∀ y ∈ S₂, ∑ i, y i = 0) →
  (∀ x ∈ S₁, ∀ y ∈ S₂, ∑ i, x i * y i = 0) →
  Module.finrank ℂ (Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y}) ≤ 2 →
  (∃ y ∈ S₂, y ≠ 0 ∧ ∀ l, y l ≠ 0 → ∀ x ∈ S₁, x l = 0) →
  Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} = S₁ ∨
  Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} = S₂ := by
  intro S₁ S₂ h₁ h₂ hs₁ hs₂ horth hP hy
  obtain ⟨y, hyS, hy0, hsupp⟩ := hy
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ y j ≠ 0 := by
    by_contra h
    push Not at h
    have hsum := hs₂ y hyS
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun b _ hb => h b hb)] at hsum
    exact hi hsum
  exact lemmaC_of_two_zeros S₁ S₂ h₁ h₂ hs₁ hs₂ horth hP
    ⟨i, j, hji.symm, fun x hx => ⟨hsupp i hi x hx, hsupp j hj x hx⟩⟩

def Ψ (p p' q q' : Fin 5) : (Fin 5 → ℂ) →ₗ[ℂ] ℂ × ℂ × ℂ where
  toFun v := (v p - v p', v q - v q', ∑ l, v l)
  map_add' v w := by simp [Finset.sum_add_distrib]; constructor <;> ring
  map_smul' c v := by simp [Finset.mul_sum, mul_sub]

theorem exists_fifth (p p' q q' : Fin 5) : ∃ o, o ≠ p ∧ o ≠ p' ∧ o ≠ q ∧ o ≠ q' := by
  revert p p' q q'; decide

theorem univ_eq_five (p p' q q' o : Fin 5) (h1 : p ≠ p') (h2 : p ≠ q) (h3 : p ≠ q')
    (h4 : p' ≠ q) (h5 : p' ≠ q') (h6 : q ≠ q') (ho1 : o ≠ p) (ho2 : o ≠ p') (ho3 : o ≠ q)
    (ho4 : o ≠ q') : (Finset.univ : Finset (Fin 5)) = {p, p', q, q', o} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp
  all_goals simp [h1, h2, h3, h4, h5, h6, ho1, ho2, ho3, ho4, h1.symm, h2.symm,
        h3.symm, h4.symm, h5.symm, h6.symm, ho1.symm, ho2.symm, ho3.symm, ho4.symm]

theorem lemmaC_of_two_differences : ∀ (S₁ S₂ : Submodule ℂ (Fin 5 → ℂ)),
  Module.finrank ℂ S₁ = 2 → Module.finrank ℂ S₂ = 2 →
  (∀ x ∈ S₁, ∑ i, x i = 0) → (∀ y ∈ S₂, ∑ i, y i = 0) →
  (∀ x ∈ S₁, ∀ y ∈ S₂, ∑ i, x i * y i = 0) →
  Module.finrank ℂ (Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y}) ≤ 2 →
  (∃ p p' q q' : Fin 5, p ≠ p' ∧ p ≠ q ∧ p ≠ q' ∧ p' ≠ q ∧ p' ≠ q' ∧ q ≠ q' ∧
    (Pi.single p 1 - Pi.single p' 1 : Fin 5 → ℂ) ∈ S₁ ∧
    (Pi.single q 1 - Pi.single q' 1 : Fin 5 → ℂ) ∈ S₁) →
  Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} = S₁ ∨
  Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} = S₂ := by
  intro S₁ S₂ h₁ h₂ hs₁ hs₂ horth hP hB
  obtain ⟨p, p', q, q', h1, h2, h3, h4, h5, h6, hp, hq⟩ := hB
  obtain ⟨o, ho1, ho2, ho3, ho4⟩ := exists_fifth p p' q q'
  have hu : (Finset.univ : Finset (Fin 5)) = {p, p', q, q', o} :=
    univ_eq_five p p' q q' o h1 h2 h3 h4 h5 h6 ho1 ho2 ho3 ho4
  have hsurj : Function.Surjective (Ψ p p' q q') := by
    rintro ⟨r, s, t⟩
    refine ⟨Pi.single p r + Pi.single q s + Pi.single o (t - r - s), ?_⟩
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_add_distrib,
      Finset.sum_pi_single', Finset.mem_univ, ite_true]
    simp [Pi.single_apply, h1, h2, h3, h4, h5, h6, ho1, ho2, ho3, ho4, h1.symm, h2.symm,
      h3.symm, h4.symm, h5.symm, h6.symm, ho1.symm, ho2.symm, ho3.symm, ho4.symm]
  have hker : Module.finrank ℂ (LinearMap.ker (Ψ p p' q q')) ≤ 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (Ψ p p' q q')
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
    simp at h
    omega

  have hS₂le : S₂ ≤ LinearMap.ker (Ψ p p' q q') := by
    intro y hy
    have ep := horth _ hp y hy
    have eq := horth _ hq y hy
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ep eq
    simp only [LinearMap.mem_ker, Ψ, LinearMap.coe_mk, AddHom.coe_mk, ep, eq, hs₂ y hy,
      Prod.mk_zero_zero]
  have hS₂eq : S₂ = LinearMap.ker (Ψ p p' q q') :=
    Submodule.eq_of_le_of_finrank_le hS₂le (by rw [h₂]; exact hker)

  set w : Fin 5 → ℂ := Pi.single p 1 + Pi.single p' 1 + Pi.single q 1 + Pi.single q' 1
    - Pi.single o 4 with hw
  have hwS : w ∈ S₂ := by
    rw [hS₂eq, hw]
    simp only [LinearMap.mem_ker, Ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_pi_single', Finset.mem_univ, ite_true]
    simp [Pi.single_apply, h1, h2, h3, h4, h5, h6, ho1, ho2, ho3, ho4, h1.symm, h2.symm,
      h3.symm, h4.symm, h5.symm, h6.symm, ho1.symm, ho2.symm, ho3.symm, ho4.symm]
    norm_num

  have hxo : ∀ x ∈ S₁, x o = 0 := by
    intro x hx
    have e1 := horth x hx w hwS
    have e2 := hs₁ x hx
    rw [hw] at e1
    simp only [Pi.add_apply, Pi.sub_apply, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e1
    have e3 : ∑ l, x l = x p + x p' + x q + x q' + x o := by
      rw [hu, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
        Finset.sum_singleton]
      · ring
      all_goals simp [h1, h2, h3, h4, h5, h6, ho1, ho2, ho3, ho4, h1.symm, h2.symm,
        h3.symm, h4.symm, h5.symm, h6.symm, ho1.symm, ho2.symm, ho3.symm, ho4.symm]
    linear_combination (-(1:ℂ)/5) * e1 + (1/5) * e2 - (1/5) * e3
  left
  refine span_eq_left_of_witness S₁ S₂ h₁ hP ⟨w, hwS, 1, one_ne_zero, ?_⟩
  intro x hx l hl
  have hlo : l ≠ o := fun h => hl (h ▸ hxo x hx)
  have hl5 : l ∈ ({p, p', q, q', o} : Finset (Fin 5)) := hu ▸ Finset.mem_univ l
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl5
  rw [hw]
  rcases hl5 with rfl | rfl | rfl | rfl | rfl
  · simp [Pi.single_apply, h1, h2, h3, h4, h5, h6, ho1, ho2, ho3, ho4, h1.symm, h2.symm,
      h3.symm, h4.symm, h5.symm, h6.symm, ho1.symm, ho2.symm, ho3.symm, ho4.symm]
  · simp [Pi.single_apply, h1, h2, h3, h4, h5, h6, ho1, ho2, ho3, ho4, h1.symm, h2.symm,
      h3.symm, h4.symm, h5.symm, h6.symm, ho1.symm, ho2.symm, ho3.symm, ho4.symm]
  · simp [Pi.single_apply, h1, h2, h3, h4, h5, h6, ho1, ho2, ho3, ho4, h1.symm, h2.symm,
      h3.symm, h4.symm, h5.symm, h6.symm, ho1.symm, ho2.symm, ho3.symm, ho4.symm]
  · simp [Pi.single_apply, h1, h2, h3, h4, h5, h6, ho1, ho2, ho3, ho4, h1.symm, h2.symm,
      h3.symm, h4.symm, h5.symm, h6.symm, ho1.symm, ho2.symm, ho3.symm, ho4.symm]
  · exact absurd rfl hlo

section Full

theorem sum_five (w : Fin 5 → ℂ) (p p' q q' o : Fin 5) (h1 : p ≠ p') (h2 : p ≠ q) (h3 : p ≠ q')
    (h4 : p' ≠ q) (h5 : p' ≠ q') (h6 : q ≠ q') (ho1 : o ≠ p) (ho2 : o ≠ p') (ho3 : o ≠ q)
    (ho4 : o ≠ q') : ∑ l, w l = w p + w p' + w q + w q' + w o := by
  rw [univ_eq_five p p' q q' o h1 h2 h3 h4 h5 h6 ho1 ho2 ho3 ho4, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  all_goals simp [h1, h2, h3, h4, h5, h6, ho1, ho2, ho3, ho4, h1.symm, h2.symm,
        h3.symm, h4.symm, h5.symm, h6.symm, ho1.symm, ho2.symm, ho3.symm, ho4.symm]

theorem eq_diff (w : Fin 5 → ℂ) (p p' q q' o : Fin 5) (h1 : p ≠ p') (h2 : p ≠ q) (h3 : p ≠ q')
    (h4 : p' ≠ q) (h5 : p' ≠ q') (h6 : q ≠ q') (ho1 : o ≠ p) (ho2 : o ≠ p') (ho3 : o ≠ q)
    (ho4 : o ≠ q') (hs : ∑ l, w l = 0) (hq : w q = 0) (hq' : w q' = 0) (ho : w o = 0) :
    w p' = -w p ∧ w = w p • (Pi.single p 1 - Pi.single p' 1 : Fin 5 → ℂ) := by
  have hsum := sum_five w p p' q q' o h1 h2 h3 h4 h5 h6 ho1 ho2 ho3 ho4
  have e : w p' = -w p := by linear_combination hs - hsum - hq - hq' - ho
  refine ⟨e, ?_⟩
  have hu := univ_eq_five p p' q q' o h1 h2 h3 h4 h5 h6 ho1 ho2 ho3 ho4
  funext l
  have hl5 : l ∈ ({p, p', q, q', o} : Finset (Fin 5)) := hu ▸ Finset.mem_univ l
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl5
  rcases hl5 with rfl | rfl | rfl | rfl | rfl
  all_goals simp [Pi.single_apply, h1, h2, h3, h4, h5, h6, ho1, ho2, ho3, ho4, h1.symm, h2.symm,
      h3.symm, h4.symm, h5.symm, h6.symm, ho1.symm, ho2.symm, ho3.symm, ho4.symm, e, hq, hq', ho]

theorem two_support (w : Fin 5 → ℂ) (hw : w ≠ 0) (hs : ∑ l, w l = 0) :
    ∃ i j, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ w j ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun b _ hb => h b hb)] at hs
    exact hi hs
  exact ⟨i, j, hji.symm, hi, hj⟩

theorem exists_zero_product (S₁ S₂ : Submodule ℂ (Fin 5 → ℂ))
    (h₁ : Module.finrank ℂ S₁ = 2) (h₂ : Module.finrank ℂ S₂ = 2)
    (hP : Module.finrank ℂ (Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y}) ≤ 2) :
    ∃ x ∈ S₁, x ≠ 0 ∧ ∃ y ∈ S₂, y ≠ 0 ∧ x * y = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ S₁, x ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro h; rw [h, finrank_bot] at h₁; omega)
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ S₂, y ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro h; rw [h, finrank_bot] at h₂; omega)
  apply hcon x hx hx0 y hy hy0
  funext l
  obtain ⟨w, hw, hw0, hwl⟩ : ∃ w ∈ S₂, w ≠ 0 ∧ w l = 0 := by
    let e : S₂ →ₗ[ℂ] ℂ := (LinearMap.proj l).comp S₂.subtype
    have h := LinearMap.finrank_range_add_finrank_ker e
    have hr : Module.finrank ℂ (LinearMap.range e) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range e)
    have hk : LinearMap.ker e ≠ ⊥ := by
      intro hk; rw [hk, finrank_bot] at h; omega
    obtain ⟨⟨w, hw⟩, hwk, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    refine ⟨w, hw, fun h => hw0 (Subtype.ext h), ?_⟩
    simpa [e] using hwk
  let D : S₁ →ₗ[ℂ] (Fin 5 → ℂ) := (LinearMap.mulRight ℂ w).comp S₁.subtype
  have hDinj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    by_contra hm0
    exact hcon m m.2 (fun h => hm0 (Subtype.ext h)) w hw hw0 (by simpa [D] using hm)
  have hrange : LinearMap.range D = Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro z ⟨m, rfl⟩
      exact Submodule.subset_span ⟨m, m.2, w, hw, rfl⟩
    · rw [LinearMap.finrank_range_of_inj hDinj, h₁]; exact hP
  have hmem : x * y ∈ LinearMap.range D := hrange ▸ Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
  obtain ⟨m, hm⟩ := hmem
  have := congr_fun hm l
  simp only [D, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LinearMap.mulRight_apply, Pi.mul_apply, hwl, mul_zero] at this
  simp only [Pi.mul_apply, Pi.zero_apply]
  exact this.symm

theorem step3 (x₀ x₁ y₀ y₁ : Fin 5 → ℂ) (h00 : x₀ * y₀ = 0) (h11 : x₁ * y₁ = 0)
    (hu : x₀ * y₁ ≠ 0) (hv : x₁ * y₀ ≠ 0)
    (sx₀ : ∑ l, x₀ l = 0) (sx₁ : ∑ l, x₁ l = 0) (sy₀ : ∑ l, y₀ l = 0) (sy₁ : ∑ l, y₁ l = 0)
    (o01 : ∑ l, x₀ l * y₁ l = 0) (o10 : ∑ l, x₁ l * y₀ l = 0) :
    ∃ p p' q q' : Fin 5, p ≠ p' ∧ p ≠ q ∧ p ≠ q' ∧ p' ≠ q ∧ p' ≠ q' ∧ q ≠ q' ∧
      ((∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ x₀ = a • (Pi.single p 1 - Pi.single p' 1 : Fin 5 → ℂ) ∧
          x₁ = b • (Pi.single q 1 - Pi.single q' 1 : Fin 5 → ℂ)) ∨
       (∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ y₁ = a • (Pi.single p 1 - Pi.single p' 1 : Fin 5 → ℂ) ∧
          y₀ = b • (Pi.single q 1 - Pi.single q' 1 : Fin 5 → ℂ))) := by
  have c00 : ∀ l, x₀ l * y₀ l = 0 := fun l => by simpa using congr_fun h00 l
  have c11 : ∀ l, x₁ l * y₁ l = 0 := fun l => by simpa using congr_fun h11 l
  obtain ⟨p, p', h1, hp, hp'⟩ := two_support (x₀ * y₁) hu (by simpa using o01)
  obtain ⟨q, q', h6, hq, hq'⟩ := two_support (x₁ * y₀) hv (by simpa using o10)
  simp only [Pi.mul_apply, ne_eq, mul_eq_zero, not_or] at hp hp' hq hq'

  have y₀p : y₀ p = 0 := by have := c00 p; simp_all
  have y₀p' : y₀ p' = 0 := by have := c00 p'; simp_all
  have x₁p : x₁ p = 0 := by have := c11 p; simp_all
  have x₁p' : x₁ p' = 0 := by have := c11 p'; simp_all
  have x₀q : x₀ q = 0 := by have := c00 q; simp_all
  have x₀q' : x₀ q' = 0 := by have := c00 q'; simp_all
  have y₁q : y₁ q = 0 := by have := c11 q; simp_all
  have y₁q' : y₁ q' = 0 := by have := c11 q'; simp_all
  have h2 : p ≠ q := fun h => hp.1 (h ▸ x₀q)
  have h3 : p ≠ q' := fun h => hp.1 (h ▸ x₀q')
  have h4 : p' ≠ q := fun h => hp'.1 (h ▸ x₀q)
  have h5 : p' ≠ q' := fun h => hp'.1 (h ▸ x₀q')
  obtain ⟨o, ho1, ho2, ho3, ho4⟩ := exists_fifth p p' q q'
  refine ⟨p, p', q, q', h1, h2, h3, h4, h5, h6, ?_⟩
  rcases mul_eq_zero.mp (c00 o) with a | a <;> rcases mul_eq_zero.mp (c11 o) with b | b
  ·
    left
    obtain ⟨_, ex₀⟩ := eq_diff x₀ p p' q q' o h1 h2 h3 h4 h5 h6 ho1 ho2 ho3 ho4 sx₀ x₀q x₀q' a
    obtain ⟨_, ex₁⟩ := eq_diff x₁ q q' p p' o h6 h2.symm h4.symm h3.symm h5.symm h1 ho3 ho4 ho1
      ho2 sx₁ x₁p x₁p' b
    exact ⟨x₀ p, x₁ q, hp.1, hq.1, ex₀, ex₁⟩
  ·
    exfalso
    obtain ⟨e1, _⟩ := eq_diff x₀ p p' q q' o h1 h2 h3 h4 h5 h6 ho1 ho2 ho3 ho4 sx₀ x₀q x₀q' a
    obtain ⟨e2, _⟩ := eq_diff y₁ p p' q q' o h1 h2 h3 h4 h5 h6 ho1 ho2 ho3 ho4 sy₁ y₁q y₁q' b
    have s := sum_five (fun l => x₀ l * y₁ l) p p' q q' o h1 h2 h3 h4 h5 h6 ho1 ho2 ho3 ho4
    have : (2 : ℂ) * (x₀ p * y₁ p) = 0 := by
      linear_combination o01 - s - y₁ p' * e1 + x₀ p * e2 - y₁ q * x₀q - y₁ q' * x₀q' - y₁ o * a
    simp only [mul_eq_zero, two_ne_zero, false_or] at this
    tauto
  ·
    exfalso
    obtain ⟨e1, _⟩ := eq_diff x₁ q q' p p' o h6 h2.symm h4.symm h3.symm h5.symm h1 ho3 ho4 ho1
      ho2 sx₁ x₁p x₁p' b
    obtain ⟨e2, _⟩ := eq_diff y₀ q q' p p' o h6 h2.symm h4.symm h3.symm h5.symm h1 ho3 ho4 ho1
      ho2 sy₀ y₀p y₀p' a
    have s := sum_five (fun l => x₁ l * y₀ l) q q' p p' o h6 h2.symm h4.symm h3.symm h5.symm h1
      ho3 ho4 ho1 ho2
    have : (2 : ℂ) * (x₁ q * y₀ q) = 0 := by
      linear_combination o10 - s - y₀ q' * e1 + x₁ q * e2 - y₀ p * x₁p - y₀ p' * x₁p' - y₀ o * b
    simp only [mul_eq_zero, two_ne_zero, false_or] at this
    tauto
  ·
    right
    obtain ⟨_, ey₁⟩ := eq_diff y₁ p p' q q' o h1 h2 h3 h4 h5 h6 ho1 ho2 ho3 ho4 sy₁ y₁q y₁q' b
    obtain ⟨_, ey₀⟩ := eq_diff y₀ q q' p p' o h6 h2.symm h4.symm h3.symm h5.symm h1 ho3 ho4 ho1
      ho2 sy₀ y₀p y₀p' a
    exact ⟨y₁ p, y₀ q, hp.2, hq.2, ey₁, ey₀⟩

theorem span_swap (S₁ S₂ : Submodule ℂ (Fin 5 → ℂ)) :
    Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} =
    Submodule.span ℂ {z | ∃ y ∈ S₂, ∃ x ∈ S₁, z = y * x} := by
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨y, hy, x, hx, mul_comm _ _⟩
  · rintro ⟨y, hy, x, hx, rfl⟩; exact ⟨x, hx, y, hy, mul_comm _ _⟩

theorem lemmaC : ∀ (S₁ S₂ : Submodule ℂ (Fin 5 → ℂ)),
  Module.finrank ℂ S₁ = 2 → Module.finrank ℂ S₂ = 2 →
  (∀ x ∈ S₁, ∑ i, x i = 0) → (∀ y ∈ S₂, ∑ i, y i = 0) →
  (∀ x ∈ S₁, ∀ y ∈ S₂, ∑ i, x i * y i = 0) →
  Module.finrank ℂ (Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y}) ≤ 2 →
  Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} = S₁ ∨
  Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} = S₂ := by
  intro S₁ S₂ h₁ h₂ hs₁ hs₂ horth hP
  have hswap := span_swap S₁ S₂
  have horth' : ∀ y ∈ S₂, ∀ x ∈ S₁, ∑ i, y i * x i = 0 := fun y hy x hx => by
    simpa [mul_comm] using horth x hx y hy
  have hP' : Module.finrank ℂ (Submodule.span ℂ {z | ∃ y ∈ S₂, ∃ x ∈ S₁, z = y * x}) ≤ 2 :=
    hswap ▸ hP
  have sym : (Submodule.span ℂ {z | ∃ y ∈ S₂, ∃ x ∈ S₁, z = y * x} = S₂ ∨
      Submodule.span ℂ {z | ∃ y ∈ S₂, ∃ x ∈ S₁, z = y * x} = S₁) →
      (Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} = S₁ ∨
      Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} = S₂) := by
    rintro (h | h)
    · right; rw [hswap]; exact h
    · left; rw [hswap]; exact h
  obtain ⟨x₀, hx₀, hx₀0, y₀, hy₀, hy₀0, h00⟩ := exists_zero_product S₁ S₂ h₁ h₂ hP
  have hc00 : ∀ l, x₀ l * y₀ l = 0 := fun l => by simpa using congr_fun h00 l
  by_cases ha : ∀ y ∈ S₂, x₀ * y = 0
  · apply sym
    refine lemmaC_of_supported_in_zeros S₂ S₁ h₂ h₁ hs₂ hs₁ horth' hP' ⟨x₀, hx₀, hx₀0, ?_⟩
    intro l hl y hy
    have := congr_fun (ha y hy) l
    simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at this
    tauto
  by_cases hb : ∀ x ∈ S₁, x * y₀ = 0
  · refine lemmaC_of_supported_in_zeros S₁ S₂ h₁ h₂ hs₁ hs₂ horth hP ⟨y₀, hy₀, hy₀0, ?_⟩
    intro l hl x hx
    have := congr_fun (hb x hx) l
    simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at this
    tauto
  push Not at ha hb
  obtain ⟨y₁, hy₁, hu⟩ := ha
  obtain ⟨x₁, hx₁, hv⟩ := hb
  have hli : LinearIndependent ℂ ![x₀ * y₁, x₁ * y₀] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    obtain ⟨i, hi⟩ : ∃ i, (x₀ * y₁) i ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    obtain ⟨j, hj⟩ : ∃ j, (x₁ * y₀) j ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    have ei := congr_fun hst i
    have ej := congr_fun hst j
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ei ej hi hj
    have yi : y₀ i = 0 := (mul_eq_zero.mp (hc00 i)).resolve_left (left_ne_zero_of_mul hi)
    have xj : x₀ j = 0 := (mul_eq_zero.mp (hc00 j)).resolve_right (right_ne_zero_of_mul hj)
    rw [yi, mul_zero, mul_zero, add_zero] at ei
    rw [xj, zero_mul, mul_zero, zero_add] at ej
    exact ⟨(mul_eq_zero.mp ei).resolve_right hi, (mul_eq_zero.mp ej).resolve_right hj⟩
  have hspan : Submodule.span ℂ (Set.range ![x₀ * y₁, x₁ * y₀]) =
      Submodule.span ℂ {z | ∃ x ∈ S₁, ∃ y ∈ S₂, z = x * y} := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le]
      rintro z ⟨k, rfl⟩
      fin_cases k
      · exact Submodule.subset_span ⟨x₀, hx₀, y₁, hy₁, rfl⟩
      · exact Submodule.subset_span ⟨x₁, hx₁, y₀, hy₀, rfl⟩
    · rw [finrank_span_eq_card hli]; simpa using hP
  have hm : x₁ * y₁ ∈ Submodule.span ℂ (Set.range ![x₀ * y₁, x₁ * y₀]) :=
    hspan ▸ Submodule.subset_span ⟨x₁, hx₁, y₁, hy₁, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hm
  obtain ⟨c, hc⟩ := hm
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  obtain ⟨x₂, hx₂def⟩ : ∃ z, z = x₁ - c 0 • x₀ := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂def⟩ : ∃ z, z = y₁ - c 1 • y₀ := ⟨_, rfl⟩
  have hx₂ : x₂ ∈ S₁ := hx₂def ▸ S₁.sub_mem hx₁ (S₁.smul_mem _ hx₀)
  have hy₂ : y₂ ∈ S₂ := hy₂def ▸ S₂.sub_mem hy₁ (S₂.smul_mem _ hy₀)
  have h11 : x₂ * y₂ = 0 := by
    funext l
    have e := congr_fun hc l
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at e
    simp only [hx₂def, hy₂def, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    linear_combination -e + c 0 * c 1 * hc00 l
  have hu' : x₀ * y₂ = x₀ * y₁ := by
    funext l
    simp only [hy₂def, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(c 1) * hc00 l
  have hv' : x₂ * y₀ = x₁ * y₀ := by
    funext l
    simp only [hx₂def, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(c 0) * hc00 l
  obtain ⟨p, p', q, q', h1, h2, h3, h4, h5, h6, hcase⟩ :=
    step3 x₀ x₂ y₀ y₂ h00 h11 (hu' ▸ hu) (hv' ▸ hv) (hs₁ _ hx₀) (hs₁ _ hx₂) (hs₂ _ hy₀)
      (hs₂ _ hy₂) (horth _ hx₀ _ hy₂) (horth _ hx₂ _ hy₀)
  rcases hcase with ⟨a, b, ha, hb, ex₀, ex₂⟩ | ⟨a, b, ha, hb, ey₂, ey₀⟩
  · refine lemmaC_of_two_differences S₁ S₂ h₁ h₂ hs₁ hs₂ horth hP
      ⟨p, p', q, q', h1, h2, h3, h4, h5, h6, ?_, ?_⟩
    · have := S₁.smul_mem a⁻¹ hx₀
      rwa [ex₀, smul_smul, inv_mul_cancel₀ ha, one_smul] at this
    · have := S₁.smul_mem b⁻¹ hx₂
      rwa [ex₂, smul_smul, inv_mul_cancel₀ hb, one_smul] at this
  · apply sym
    refine lemmaC_of_two_differences S₂ S₁ h₂ h₁ hs₂ hs₁ horth' hP'
      ⟨p, p', q, q', h1, h2, h3, h4, h5, h6, ?_, ?_⟩
    · have := S₂.smul_mem a⁻¹ hy₂
      rwa [ey₂, smul_smul, inv_mul_cancel₀ ha, one_smul] at this
    · have := S₂.smul_mem b⁻¹ hy₀
      rwa [ey₀, smul_smul, inv_mul_cancel₀ hb, one_smul] at this

end Full

end PEqualNP.Outside.L_gct_350.T2.LemmaC

namespace PEqualNP.Outside.L_gct_350.T2

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Found PEqualNP.Outside.L_gct_350.D35K444 Finset Module

theorem prod_mem_Hr {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x y : Fin 5 → ℂ} (hx : x ∈ Sr L j)
    (hy : y ∈ Sr L k) : ∑ l, x l * y l = 0 ∧ x * y ∈ Hr L i := by
  have hx' : single j x ∈ L := hx
  have hy' : single k y ∈ L := hy
  have hsx := Sr_sum he hx
  have hsy := Sr_sum he hy
  have horth : ∑ l, x l * y l = 0 := by
    have := (SR he hij.symm hjk hik hx' hy').2.1
    rw [← this]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp [single, hik]
  refine ⟨horth, ?_⟩
  have hK : single j x + single k y ∈ Kr L i := by
    refine mem_Kr.2 ⟨L.add_mem hx' hy', fun l => ?_⟩
    simp [single, hij, hik]
  have hQ := Q_mem_Hr he hij hik hjk hK
  have heq : (fun l => Qf (fun m => (single j x + single k y) (j, m))
      (fun m => (single j x + single k y) (k, m)) l) = (2 : ℂ) • (x * y) := by
    funext l
    simp only [Qf, Pi.add_apply, single, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, if_true,
      hjk, hjk.symm, if_false, add_zero, zero_add]
    rw [hsx, hsy, horth]; ring
  rw [heq] at hQ
  have := (Hr L i).smul_mem (2 : ℂ)⁻¹ hQ
  rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this

theorem no_s022_d2 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsj : finrank ℂ (Sr L j) = 2) (hsk : finrank ℂ (Sr L k) = 2)
    (hkj : finrank ℂ (Kr L j) = 2) (hkk : finrank ℂ (Kr L k) = 2) : False := by
  set P := Submodule.span ℂ {z | ∃ x ∈ Sr L j, ∃ y ∈ Sr L k, z = x * y} with hPdef
  have hPle : P ≤ Hr L i := by
    rw [Submodule.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact (prod_mem_Hr he hij hik hjk hx hy).2
  have hP2 : finrank ℂ P ≤ 2 := by
    have h1 := Submodule.finrank_mono hPle
    have h2 := finrank_Hr he hdim i
    have h3 := k_le4 he hij hik hjk
    omega
  have hC := LemmaC.lemmaC (Sr L j) (Sr L k) hsj hsk (fun x hx => Sr_sum he hx)
    (fun y hy => Sr_sum he hy) (fun x hx y hy => (prod_mem_Hr he hij hik hjk hx hy).1) hP2
  rcases hC with hC | hC
  · have hne : Sr L j ≠ ⊥ := by intro h; rw [h, finrank_bot] at hsj; omega
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hzH : z ∈ Hr L i := hPle ((le_of_eq hC.symm : _ ≤ P) hz)
    exact lemmaK he hdim hjk.symm hik.symm hij.symm hkk hz hz0 (mem_Hr.1 hzH).2
  · have hne : Sr L k ≠ ⊥ := by intro h; rw [h, finrank_bot] at hsk; omega
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hzH : z ∈ Hr L i := hPle ((le_of_eq hC.symm : _ ≤ P) hz)
    exact lemmaK he hdim hjk hij.symm hik.symm hkj hz hz0 (mem_Hr.1 hzH).2

end PEqualNP.Outside.L_gct_350.T2

namespace PEqualNP.Outside.L_gct_350.T2

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Found PEqualNP.Outside.L_gct_350.D35K444 Finset Module

theorem two_left (w z : Fin 5 → ℂ) {p q l : Fin 5} (hpq : p ≠ q) (hpl : p ≠ l) (hql : q ≠ l)
    (hw : w p = 0 ∧ w q = 0 ∧ w l = 0) (hz : z p = 0 ∧ z q = 0 ∧ z l = 0)
    (sw : ∑ m, w m = 0) (sz : ∑ m, z m = 0) (horth : ∑ m, w m * z m = 0) (hz0 : z ≠ 0) :
    w = 0 := by
  obtain ⟨a, b, hab, hcov⟩ := rest2 p q l hpq hpl hql
  have off : ∀ v : Fin 5 → ℂ, (v p = 0 ∧ v q = 0 ∧ v l = 0) → ∀ m, m ≠ a → m ≠ b → v m = 0 := by
    intro v hv m hma hmb
    rcases hcov m with h | h | h | h | h
    · rw [h]; exact hv.1
    · rw [h]; exact hv.2.1
    · rw [h]; exact hv.2.2
    · exact absurd h hma
    · exact absurd h hmb
  have s2 : ∀ v : Fin 5 → ℂ, (∀ m, m ≠ a → m ≠ b → v m = 0) → ∑ m, v m = v a + v b := fun v hv =>
    Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
      (fun c _ hc => hv c hc.1 hc.2)
  have hwo := off w hw
  have hzo := off z hz
  rw [s2 w hwo] at sw
  rw [s2 z hzo] at sz
  rw [s2 (fun m => w m * z m) (fun m hma hmb => by simp [hwo m hma hmb])] at horth
  have hza : z a ≠ 0 := by
    intro h0
    apply hz0
    funext m
    by_cases hma : m = a
    · rw [hma, h0]; rfl
    · by_cases hmb : m = b
      · rw [hmb]; show z b = 0; linear_combination sz - h0
      · exact hzo m hma hmb
  have hwa : w a = 0 := by
    have : 2 * (w a * z a) = 0 := by
      have hb : w b = -w a := by linear_combination sw
      have hzb : z b = -z a := by linear_combination sz
      rw [hb, hzb] at horth; linear_combination horth
    rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left two_ne_zero) with h | h
    · exact h
    · exact absurd h hza
  funext m
  by_cases hma : m = a
  · rw [hma, hwa]; rfl
  · by_cases hmb : m = b
    · rw [hmb]; show w b = 0; linear_combination sw - hwa
    · exact hwo m hma hmb

theorem z_in_H {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hkk : finrank ℂ (Kr L k) = 2) (hsk : finrank ℂ (Sr L k) = 2) (hkj : finrank ℂ (Kr L j) = 3)
    {z0 : Fin 5 → ℂ} (hz0 : z0 ∈ Sr L i) (n0 : z0 ≠ 0) {z1 : Fin 5 → ℂ} (hz1 : z1 ∈ Sr L j)
    (n1 : z1 ≠ 0) : z0 ∈ Hr L j := by
  have hdisj : ∀ l, z0 l = 0 ∨ z1 l = 0 :=
    disj_rho4 he hdim hik.symm hjk.symm hij hkk hz0 hz1
  have hE : ∀ w ∈ Sr L k, z0 * w ∈ Hr L j := fun w hw =>
    (prod_mem_Hr he hij.symm hjk hik hz0 hw).2
  have horth1 : ∀ w ∈ Sr L k, ∑ l, z1 l * w l = 0 := fun w hw =>
    (prod_mem_Hr he hij hik hjk hz1 hw).1
  have hH1 : finrank ℂ (Hr L j) = 1 := by have := finrank_Hr he hdim j; omega
  have hs0 := Sr_sum he hz0
  have hs1 := Sr_sum he hz1
  obtain ⟨p, q, hpq, hp, hq⟩ := two_supp z0 n0 hs0
  have hz1p : z1 p = 0 := (hdisj p).resolve_left hp
  have hz1q : z1 q = 0 := (hdisj q).resolve_left hq
  have hSk2 : 2 ≤ finrank ℂ (Sr L k) := by omega
  by_cases hall : ∀ w ∈ Sr L k, z0 * w = 0
  · exfalso
    have hvan : ∀ w ∈ Sr L k, ∀ l, z0 l ≠ 0 → w l = 0 := by
      intro w hw l hl
      have := congrFun (hall w hw) l
      simp only [Pi.mul_apply, Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left hl
    exact n1 (F9 (Sr L k) hSk2 hpq (fun w hw => ⟨Sr_sum he hw, hvan w hw p hp, hvan w hw q hq⟩)
      hs1 hz1p hz1q horth1)
  push_neg at hall
  obtain ⟨w0, hw0, hne⟩ := hall
  have hηH := hE w0 hw0
  have hspan : Submodule.span ℂ {z0 * w0} = Hr L j := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact hηH
    · rw [finrank_span_singleton hne, hH1]
  by_cases h3 : ∃ l, l ≠ p ∧ l ≠ q ∧ z0 l ≠ 0
  · exfalso
    obtain ⟨l, hlp, hlq, hl⟩ := h3
    have hz1l : z1 l = 0 := (hdisj l).resolve_left hl
    have hnle : ¬ (Sr L k ≤ Submodule.span ℂ {w0}) := by
      intro h
      have h1 := Submodule.finrank_mono h
      have h2 := finrank_span_le_card (R := ℂ) ({w0} : Set (Fin 5 → ℂ))
      simp at h2
      omega
    obtain ⟨w1, hw1, hw1n⟩ := SetLike.not_le_iff_exists.1 hnle
    have hm : z0 * w1 ∈ Submodule.span ℂ {z0 * w0} := by rw [hspan]; exact hE w1 hw1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
    have hw : w1 - c • w0 ∈ Sr L k := Submodule.sub_mem _ hw1 (Submodule.smul_mem _ c hw0)
    have hwn : w1 - c • w0 ≠ 0 := by
      intro h
      apply hw1n
      rw [sub_eq_zero] at h
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hwv : ∀ m, z0 m ≠ 0 → (w1 - c • w0) m = 0 := by
      intro m hm0
      have := congrFun hc m
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at this
      have h2 : z0 m * ((w1 - c • w0) m) = 0 := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -this
      exact (mul_eq_zero.1 h2).resolve_left hm0
    apply hwn
    refine two_left (w1 - c • w0) z1 hpq hlp.symm hlq.symm ⟨hwv p hp, hwv q hq, hwv l hl⟩
      ⟨hz1p, hz1q, hz1l⟩ (Sr_sum he hw) hs1 ?_ n1
    rw [← horth1 _ hw]
    exact Finset.sum_congr rfl (fun m _ => mul_comm _ _)
  · push_neg at h3

    set η := z0 * w0 with hη
    have hηoff : ∀ m, m ≠ p → m ≠ q → η m = 0 := by
      intro m hmp hmq; simp [hη, h3 m hmp hmq]
    have s2 : ∀ v : Fin 5 → ℂ, (∀ m, m ≠ p → m ≠ q → v m = 0) → ∑ m, v m = v p + v q :=
      fun v hv => Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
        (fun c _ hc => hv c hc.1 hc.2)
    have hηs : η p + η q = 0 := by rw [← s2 η hηoff]; exact (mem_Hr.1 hηH).1
    have hzs : z0 p + z0 q = 0 := by rw [← s2 z0 h3]; exact hs0
    have hηp : η p ≠ 0 := by
      intro h0
      apply hne
      funext m
      by_cases hmp : m = p
      · rw [hmp]; exact h0
      · by_cases hmq : m = q
        · rw [hmq]; show η q = 0; linear_combination hηs - h0
        · exact hηoff m hmp hmq
    have heq : z0 = (z0 p / η p) • η := by
      funext m
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hmp : m = p
      · rw [hmp]; field_simp
      · by_cases hmq : m = q
        · rw [hmq]
          have e1 : z0 q = -z0 p := by linear_combination hzs
          have e2 : η q = -η p := by linear_combination hηs
          rw [e1, e2]; field_simp
        · rw [h3 m hmp hmq, hηoff m hmp hmq, mul_zero]
    rw [heq]
    exact Submodule.smul_mem _ _ hηH

theorem no_s112E {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : Sr L i ≠ ⊥) (hsj : Sr L j ≠ ⊥) (hsk : finrank ℂ (Sr L k) = 2)
    (hkj : finrank ℂ (Kr L j) = 3) (hkk : finrank ℂ (Kr L k) = 2) : False := by
  obtain ⟨z0, hz0, n0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsi
  obtain ⟨z1, hz1, n1⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsj
  have h := z_in_H he hdim hij hik hjk hkk hsk hkj hz0 n0 hz1 n1
  exact lemmaK he hdim hik.symm hjk.symm hij hkk hz0 n0 (mem_Hr.1 h).2

end PEqualNP.Outside.L_gct_350.T2

namespace PEqualNP.Outside.L_gct_350.T2

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Found PEqualNP.Outside.L_gct_350.D35K444 Finset Module

theorem polar_mem_Hr {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {v : Fin 3 × Fin 5 → ℂ} (hv : v ∈ Kr L j)
    {z : Fin 5 → ℂ} (hz : z ∈ Sr L k) (haz : ∑ m, v (i, m) * z m = 0) :
    (fun l => z l * (2 * v (i, l) - ∑ m, v (i, m))) ∈ Hr L j := by
  have hz' : single k z ∈ L := hz
  have hzs := Sr_sum he hz
  have hv2 : v + single k z ∈ Kr L j := by
    obtain ⟨hvL, hv0⟩ := mem_Kr.1 hv
    refine mem_Kr.2 ⟨L.add_mem hvL hz', fun l => ?_⟩
    simp [single, hv0, hjk]
  have h1 := Q_mem_Hr he hij.symm hjk hik hv
  have h2 := Q_mem_Hr he hij.symm hjk hik hv2
  have hD := Submodule.sub_mem _ h2 h1
  convert hD using 1
  funext l
  simp only [Pi.sub_apply, Pi.add_apply, Qf, single, hik, ↓reduceIte, add_zero, mul_add,
    Finset.sum_add_distrib]
  rw [hzs, haz]
  ring

theorem no_s011_b130 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 0) (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1)
    (hki : finrank ℂ (Kr L i) = 2) (hkj : finrank ℂ (Kr L j) = 4) (hkk : finrank ℂ (Kr L k) = 2) :
    False := by

  have hne1 : Sr L j ≠ ⊥ := by intro h; rw [h, finrank_bot] at hsj; omega
  have hne2 : Sr L k ≠ ⊥ := by intro h; rw [h, finrank_bot] at hsk; omega
  obtain ⟨z1, hz1, n1⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne1
  obtain ⟨z2, hz2, n2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne2
  have hz1' : single j z1 ∈ L := hz1
  have hz2' : single k z2 ∈ L := hz2
  have hs1 := Sr_sum he hz1
  have hs2 := Sr_sum he hz2
  have hdisj : ∀ l, z1 l = 0 ∨ z2 l = 0 := disj_rho4 he hdim hij hik hjk hki hz1 hz2
  have h12 : ∑ l, z1 l * z2 l = 0 := (prod_mem_Hr he hij hik hjk hz1 hz2).1

  obtain ⟨g, hg, hgi⟩ : ∃ g ∈ Kr L k, ∃ l, g (i, l) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hle : Kr L k ≤ Kr L k ⊓ Kr L i := fun x hx =>
      ⟨hx, (mem_Kr.2 ⟨(mem_Kr.1 hx).1, hcon x hx⟩)⟩
    have h1 := Submodule.finrank_mono hle
    have h2 : finrank ℂ (Kr L k ⊓ Kr L i : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = finrank ℂ (Sr L j) :=
      finrank_KK hjk hij.symm hik.symm
    omega
  have hgL := (mem_Kr.1 hg).1
  have hgk := (mem_Kr.1 hg).2

  have hPj : 2 ≤ finrank ℂ ((Kr L k).map (rowMap j)) := by
    have := proj_dim L hjk.symm hik.symm hij.symm
    omega
  obtain ⟨p, q, hpq, hoff, hjpq⟩ := lemmaP12 he hdim hjk.symm hik.symm hij.symm hkk hPj hg hgi
  have hQ := Q_zero_rho4 he hdim hik.symm hjk.symm hij hkk
  obtain ⟨hAB, -, -⟩ := lemma2n he hik.symm hjk.symm hij le_rfl hQ hkk.ge
  have s2 : ∀ w : Fin 5 → ℂ, (∀ m, m ≠ p → m ≠ q → w m = 0) → ∑ m, w m = w p + w q :=
    fun w hw => Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun c _ hc => hw c hc.1 hc.2)

  have hUj : ∀ v ∈ L, ∃ x ∈ Kr L k, ∀ l, x (j, l) = v (j, l) := by
    have hle : (Kr L k).map (rowMap j) ≤ Ur L j := Submodule.map_mono inf_le_left
    have hr := rho_add_k L j
    have hd := proj_dim L hjk.symm hik.symm hij.symm
    have heq : (Kr L k).map (rowMap j) = Ur L j :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    intro v hv
    have : rowMap j v ∈ (Kr L k).map (rowMap j) := by rw [heq]; exact ⟨v, hv, rfl⟩
    obtain ⟨x, hx, hxv⟩ := this
    exact ⟨x, hx, fun l => congrFun hxv l⟩

  have hA : z2 p ≠ z2 q := by
    intro hpq2
    apply lemmaK he hdim hik hij hjk.symm hki hz2 n2
    intro v hv
    obtain ⟨x, hx, hxv⟩ := hUj v hv
    have hsr := (SR he hik.symm hjk.symm hij hz2' (mem_Kr.1 hx).1).2.1
    have hxi : ∑ l, z2 l * x (i, l) = 0 := by
      rw [s2 (fun l => z2 l * x (i, l)) (fun m hmp hmq => by simp [hoff x hx m hmp hmq])]
      have hsum := (hAB x hx).1
      simp only [rs] at hsum
      rw [s2 (fun l => x (i, l)) (fun m hmp hmq => hoff x hx m hmp hmq)] at hsum
      rw [← hpq2]
      linear_combination z2 p * hsum
    have : ∑ l, z2 l * v (j, l) = ∑ l, z2 l * x (j, l) :=
      Finset.sum_congr rfl (fun l _ => by rw [hxv l])
    rw [this]
    have e : ∑ l, z2 l * (x (i, l) + x (j, l)) = ∑ l, z2 l * x (i, l) + ∑ l, z2 l * x (j, l) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [e, hxi] at hsr
    linear_combination hsr

  set F := ∑ l, z2 l * g (j, l) with hF
  have hgsum : g (i, p) + g (i, q) = 0 := by
    have := (hAB g hg).1
    simp only [rs] at this
    rwa [s2 (fun l => g (i, l)) (fun m hmp hmq => hoff g hg m hmp hmq)] at this
  have hgp : g (i, p) ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := hgi
    apply hl
    by_cases hlp : l = p
    · rw [hlp, h0]
    · by_cases hlq : l = q
      · rw [hlq]; linear_combination hgsum - h0
      · exact hoff g hg l hlp hlq
  have hFval : F = -((z2 p - z2 q) * g (i, p)) := by
    have hsr := (SR he hik.symm hjk.symm hij hz2' hgL).2.1
    have e : ∑ l, z2 l * (g (i, l) + g (j, l)) = ∑ l, z2 l * g (i, l) + F := by
      rw [hF, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [e, s2 (fun l => z2 l * g (i, l)) (fun m hmp hmq => by simp [hoff g hg m hmp hmq])] at hsr
    have hq' : g (i, q) = -g (i, p) := by linear_combination hgsum
    rw [hq'] at hsr
    linear_combination hsr
  have hF0 : F ≠ 0 := by
    rw [hFval]
    exact neg_ne_zero.2 (mul_ne_zero (sub_ne_zero.2 hA) hgp)

  obtain ⟨t, htp, htq, ht⟩ : ∃ t, t ≠ p ∧ t ≠ q ∧ z2 t ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hF0
    rw [hF, s2 (fun l => z2 l * g (j, l)) (fun m hmp hmq => by simp [hcon m hmp hmq])]
    simp [(hjpq g hg).1, (hjpq g hg).2]

  have hz1K : single j z1 ∈ Kr L k := mem_Kr.2 ⟨hz1', fun l => by simp [single, hjk.symm]⟩
  have hz1p : z1 p = 0 := by have := (hjpq _ hz1K).1; simpa [single] using this
  have hz1q : z1 q = 0 := by have := (hjpq _ hz1K).2; simpa [single] using this
  have hz1t : z1 t = 0 := (hdisj t).resolve_right ht
  have hz1sq : ∑ l, z1 l * z1 l ≠ 0 := by
    intro h0
    exact n1 (two_left z1 z1 hpq htp.symm htq.symm ⟨hz1p, hz1q, hz1t⟩ ⟨hz1p, hz1q, hz1t⟩ hs1 hs1 h0 n1)

  set h : Fin 5 → ℂ := fun l => 2 * z2 l * g (j, l) - F with hh
  have hX3 : finrank ℂ ((Kr L j).map (rowMap i)) = 3 := by
    have := proj_dim L hij.symm hjk hik
    omega
  have hzX : ∀ v ∈ Kr L j, ∑ l, z2 l * v (i, l) = 0 := by
    intro v hv
    have hsr := (SR he hik.symm hjk.symm hij hz2' (mem_Kr.1 hv).1).2.1
    rw [← hsr]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [(mem_Kr.1 hv).2 l, add_zero]
  have hhX : ∀ v ∈ Kr L j, ∑ l, h l * v (i, l) = 0 := by
    intro v hv
    have haz : ∑ m, v (i, m) * z2 m = 0 := by
      rw [← hzX v hv]; exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
    have hpol := (mem_Hr.1 (polar_mem_Hr he hij hik hjk hv hz2 haz)).2 g hgL
    simp only [hh, hF, Fin.sum_univ_five] at hpol ⊢
    linear_combination hpol
  have hli : LinearIndependent ℂ ![z2, h] := by
    rw [LinearIndependent.pair_iff]
    intro s r hsr
    obtain ⟨a, ha⟩ : ∃ a, z1 a ≠ 0 := by
      by_contra hcon; push_neg at hcon; exact n1 (funext hcon)
    have hz2a : z2 a = 0 := (hdisj a).resolve_left ha
    have hra : r = 0 := by
      have := congrFun hsr a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hh, hz2a] at this
      have : r * F = 0 := by linear_combination -this
      exact (mul_eq_zero.1 this).resolve_right hF0
    subst hra
    refine ⟨?_, rfl⟩
    have := congrFun hsr t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right ht
  set Y := dotForm.orthogonal (Submodule.span ℂ (Set.range ![z2, h])) with hY
  have hY3 : finrank ℂ Y = 3 := by
    have h1 := dot_perp_dim (Submodule.span ℂ (Set.range ![z2, h]))
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h2
    rw [hY]; omega
  have memY : ∀ w : Fin 5 → ℂ, ∑ l, z2 l * w l = 0 → ∑ l, h l * w l = 0 → w ∈ Y := by
    intro w h1 h2
    rw [hY, LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, dotForm_apply, h1, h2,
      smul_eq_mul, mul_zero, add_zero]
  have hXY : (Kr L j).map (rowMap i) ≤ Y := by
    rintro _ ⟨v, hv, rfl⟩
    exact memY _ (hzX v hv) (hhX v hv)
  have hXeq : (Kr L j).map (rowMap i) = Y :=
    Submodule.eq_of_le_of_finrank_eq hXY (by rw [hX3, hY3])

  have hz1Y : z1 ∈ Y := by
    apply memY
    · rw [← h12]; exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
    · have e : ∀ l, h l * z1 l = 2 * g (j, l) * (z1 l * z2 l) - F * z1 l := by
        intro l; simp only [hh]; ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, mul_zero, sub_zero]
      apply Finset.sum_eq_zero
      intro l _
      rcases hdisj l with h0 | h0 <;> simp [h0]
  rw [← hXeq] at hz1Y
  obtain ⟨m, hm, hmz⟩ := hz1Y
  have hmi : ∀ l, m (i, l) = z1 l := fun l => congrFun hmz l
  obtain ⟨hmL, hm0⟩ := mem_Kr.1 hm

  have hsr := (SR he hij.symm hjk hik hz1' hmL).2.1
  obtain ⟨-, he2⟩ := e12_K he hij.symm hjk hik hmL hm0
  have hrsi : rs m i = 0 := by simp only [rs, hmi]; exact hs1
  rw [hrsi, zero_mul, zero_sub, neg_eq_zero] at he2
  simp only [dot, hmi] at he2
  apply hz1sq
  have e3 : ∑ l, z1 l * (m (i, l) + m (k, l)) = ∑ l, z1 l * z1 l + ∑ l, z1 l * m (k, l) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun l _ => by rw [hmi l]; ring)
  rw [e3, he2, add_zero] at hsr
  exact hsr

end PEqualNP.Outside.L_gct_350.T2

namespace PEqualNP.Outside.L_gct_350.T2

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Found PEqualNP.Outside.L_gct_350.D35K444 Finset Module

def C1for (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) : Prop :=
  ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → finrank ℂ (Kr L i) = 3 →
    finrank ℂ (Sr L j) + finrank ℂ (Sr L k) ≤ 1 → ∀ x ∈ Kr L i, rs x j = 0 ∧ rs x k = 0

theorem rows3 {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := by
  rcases cases3 hij hik hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> intro r <;> fin_cases r <;> simp

theorem zero_sums_of {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ∀ x ∈ Kr L i, rs x j = 0 ∧ rs x k = 0) (hj : ∀ x ∈ Kr L j, rs x i = 0 ∧ rs x k = 0)
    (hk : ∀ x ∈ Kr L k, rs x i = 0 ∧ rs x j = 0) : ∀ r, ∀ x ∈ Kr L r, ∀ r', rs x r' = 0 := by
  have hr := rows3 hij hik hjk
  have hself : ∀ r, ∀ x ∈ Kr L r, rs x r = 0 := by
    intro r x hx; simp [rs, (mem_Kr.1 hx).2]
  intro r x hx r'
  rcases hr r with rfl | rfl | rfl <;> rcases hr r' with rfl | rfl | rfl <;>
    first
    | exact hself _ x hx
    | exact (hi x hx).1 | exact (hi x hx).2
    | exact (hj x hx).1 | exact (hj x hx).2
    | exact (hk x hx).1 | exact (hk x hx).2

theorem sums_k2 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk2 : finrank ℂ (Kr L i) = 2) :
    ∀ x ∈ Kr L i, rs x j = 0 ∧ rs x k = 0 := by
  have hQ := Q_zero_rho4 he hdim hij hik hjk hk2
  exact (lemma2n he hij hik hjk le_rfl hQ hk2.ge).1

theorem no_s001_b201_c1 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (hC1 : C1for L) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 0) (hsj : finrank ℂ (Sr L j) = 0) (hsk : finrank ℂ (Sr L k) = 1)
    (hki : finrank ℂ (Kr L i) = 3) (hkj : finrank ℂ (Kr L j) = 2) (hkk : finrank ℂ (Kr L k) = 3) :
    False := by
  have hsig : sig L = 6 := by
    have h1 := (sandwich L hij.symm hjk hik).2
    have h2 := sig_le L
    omega
  have hi := hC1 hij hik hjk hki (by omega)
  have hj := sums_k2 he hdim hij.symm hjk hik hkj
  have hk : ∀ x ∈ Kr L k, rs x i = 0 ∧ rs x j = 0 := hC1 hik.symm hjk.symm hij hkk (by omega)
  have hZ := zr_of_K hdim hsig (zero_sums_of hij hik hjk hi hj hk)
  have := zr3_S he hdim hZ hik hij hjk.symm hki hkk
  apply this
  exact Submodule.finrank_eq_zero.1 hsj

end PEqualNP.Outside.L_gct_350.T2

namespace PEqualNP.Outside.L_gct_350.T2

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Found PEqualNP.Outside.L_gct_350.D35K444 Finset Module

theorem constT (W : Submodule ℂ (Fin 5 → ℂ)) (hW2 : 2 ≤ finrank ℂ W) {p q : Fin 5} (hpq : p ≠ q)
    (hWle : ∀ w ∈ W, w p = 0 ∧ w q = 0 ∧ ∑ m, w m = 0) {η : Fin 5 → ℂ}
    (hηW : ∀ w ∈ W, ∑ m, η m * w m = 0) :
    ∀ l a, l ≠ p → l ≠ q → a ≠ p → a ≠ q → η l = η a := by
  have hle : W ≤ LinearMap.ker (LemmaC.Φ p q) := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hWle w hw
    rw [LinearMap.mem_ker]
    show (w p, w q, ∑ l, w l) = (0 : ℂ × ℂ × ℂ)
    rw [h1, h2, h3]; rfl
  have heq : W = LinearMap.ker (LemmaC.Φ p q) :=
    Submodule.eq_of_le_of_finrank_le hle (by have := LemmaC.finrank_ker_Φ p q hpq; omega)
  intro l a hlp hlq hap haq
  set e : Fin 5 → ℂ := fun m => (if m = l then 1 else 0) - (if m = a then 1 else 0) with he
  have hmem : e ∈ W := by
    rw [heq, LinearMap.mem_ker]
    show (e p, e q, ∑ m, e m) = (0 : ℂ × ℂ × ℂ)
    have hs : ∑ m, e m = 0 := by
      simp only [he, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
    rw [hs]
    simp [he, hlp.symm, hlq.symm, hap.symm, haq.symm]
  have := hηW e hmem
  simp only [he, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at this
  linear_combination this

theorem setq : ∀ p q p' q' : Fin 5, p ≠ q → p' ≠ q' → (p = p' ∨ p = q') → (q = p' ∨ q = q') →
    ∀ l, (l = p' ∨ l = q') → (l = p ∨ l = q) := by decide

theorem no_s001_b311 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    (hC1 : C1for L) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 0) (hsj : finrank ℂ (Sr L j) = 0) (hsk : finrank ℂ (Sr L k) = 1)
    (hki : finrank ℂ (Kr L i) = 2) (hkj : finrank ℂ (Kr L j) = 2) (hkk : finrank ℂ (Kr L k) = 3)
    (hsig : sig L = 6) : False := by

  have hi := sums_k2 he hdim hij hik hjk hki
  have hj := sums_k2 he hdim hij.symm hjk hik hkj
  have hk : ∀ x ∈ Kr L k, rs x i = 0 ∧ rs x j = 0 := hC1 hik.symm hjk.symm hij hkk (by omega)
  have hZ := zr_of_K hdim hsig (zero_sums_of hij hik hjk hi hj hk)

  have hH := finrank_Hr he hdim k
  have hHne : Hr L k ≠ ⊥ := by intro h; rw [h, finrank_bot] at hH; omega
  obtain ⟨η, hη, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hHne
  obtain ⟨-, hηU⟩ := mem_Hr.1 hη
  obtain ⟨hη1, hη2, -⟩ := zr_facts he hdim hZ hik.symm hjk.symm hij hη

  have hSne : Sr L k ≠ ⊥ := by intro h; rw [h, finrank_bot] at hsk; omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
  have hz' : single k z ∈ L := hz
  have hzKi : single k z ∈ Kr L i := mem_Kr.2 ⟨hz', fun l => by simp [single, hik]⟩
  have hzKj : single k z ∈ Kr L j := mem_Kr.2 ⟨hz', fun l => by simp [single, hjk]⟩

  obtain ⟨g, hg, hgj⟩ : ∃ g ∈ Kr L i, ∃ l, g (j, l) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hle : Kr L i ≤ Kr L i ⊓ Kr L j := fun x hx =>
      ⟨hx, (mem_Kr.2 ⟨(mem_Kr.1 hx).1, hcon x hx⟩)⟩
    have h1 := Submodule.finrank_mono hle
    have h2 := finrank_KK (L := L) hik.symm hjk.symm hij
    omega
  obtain ⟨g', hg', hg'i⟩ : ∃ g ∈ Kr L j, ∃ l, g (i, l) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hle : Kr L j ≤ Kr L j ⊓ Kr L i := fun x hx =>
      ⟨hx, (mem_Kr.2 ⟨(mem_Kr.1 hx).1, hcon x hx⟩)⟩
    have h1 := Submodule.finrank_mono hle
    have h2 := finrank_KK (L := L) hjk.symm hik.symm hij.symm
    omega
  have hPi : 2 ≤ finrank ℂ ((Kr L i).map (rowMap k)) := by
    have := proj_dim L hik hij hjk.symm; omega
  have hPj : 2 ≤ finrank ℂ ((Kr L j).map (rowMap k)) := by
    have := proj_dim L hjk hij.symm hik.symm; omega
  obtain ⟨p, q, hpq, hoff, hkpq⟩ := lemmaP12 he hdim hik hij hjk.symm hki hPi hg hgj
  obtain ⟨p', q', hpq', hoff', hkpq'⟩ := lemmaP12 he hdim hjk hij.symm hik.symm hkj hPj hg' hg'i
  have s2 : ∀ (a b : Fin 5), a ≠ b → ∀ w : Fin 5 → ℂ, (∀ m, m ≠ a → m ≠ b → w m = 0) →
      ∑ m, w m = w a + w b :=
    fun a b hab w hw => Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
      (fun c _ hc => hw c hc.1 hc.2)
  by_cases hT : (p = p' ∨ p = q') ∧ (q = p' ∨ q = q')
  ·
    have hin := setq p q p' q' hpq hpq' hT.1 hT.2
    have hoff'' : ∀ l, l ≠ p → l ≠ q → g' (i, l) = 0 := by
      intro l hlp hlq
      by_contra hne
      have hl' : l = p' ∨ l = q' := by
        by_contra h; push_neg at h; exact hne (hoff' g' hg' l h.1 h.2)
      rcases hin l hl' with h | h
      · exact hlp h
      · exact hlq h
    have hg'kp : g' (k, p) = 0 := by
      rcases hT.1 with h | h <;> rw [h]
      · exact (hkpq' g' hg').1
      · exact (hkpq' g' hg').2
    have hg'kq : g' (k, q) = 0 := by
      rcases hT.2 with h | h <;> rw [h]
      · exact (hkpq' g' hg').1
      · exact (hkpq' g' hg').2
    have hgs : g (j, p) + g (j, q) = 0 := by
      have := (hi g hg).1
      simp only [rs] at this
      rwa [s2 p q hpq (fun l => g (j, l)) (fun m hmp hmq => hoff g hg m hmp hmq)] at this
    have hg's : g' (i, p) + g' (i, q) = 0 := by
      have := (hj g' hg').1
      simp only [rs] at this
      rwa [s2 p q hpq (fun l => g' (i, l)) (fun m hmp hmq => hoff'' m hmp hmq)] at this
    have hgp : g (j, p) ≠ 0 := by
      intro h0; obtain ⟨l, hl⟩ := hgj; apply hl
      by_cases hlp : l = p
      · rw [hlp, h0]
      · by_cases hlq : l = q
        · rw [hlq]; linear_combination hgs - h0
        · exact hoff g hg l hlp hlq
    have hg'p : g' (i, p) ≠ 0 := by
      intro h0; obtain ⟨l, hl⟩ := hg'i; apply hl
      by_cases hlp : l = p
      · rw [hlp, h0]
      · by_cases hlq : l = q
        · rw [hlq]; linear_combination hg's - h0
        · exact hoff'' l hlp hlq
    have hgL := (mem_Kr.1 hg).1
    have hg'L := (mem_Kr.1 hg').1
    have hB : ZRb g g' = 0 := by
      rw [e2_cross (hZ g hgL) (hZ g' hg'L), (he _ (L.add_mem hgL hg'L)).2.1, (he g hgL).2.1,
        (he g' hg'L).2.1]; ring
    rw [ZRb_apply] at hB
    have hrow : ∀ l, (g (0, l) * (g' (1, l) + g' (2, l)) + g (1, l) * (g' (0, l) + g' (2, l))
        + g (2, l) * (g' (0, l) + g' (1, l))) = g (j, l) * g' (i, l) + g (j, l) * g' (k, l)
          + g (k, l) * g' (i, l) := by
      intro l
      rw [row_cyc hij hik hjk, (mem_Kr.1 hg).2 l, (mem_Kr.1 hg').2 l]; ring
    simp only [hrow] at hB
    rw [s2 p q hpq _ (fun m hmp hmq => by simp [hoff g hg m hmp hmq, hoff'' m hmp hmq])] at hB
    rw [hg'kp, hg'kq, (hkpq g hg).1, (hkpq g hg).2] at hB
    have hq1 : g (j, q) = -g (j, p) := by linear_combination hgs
    have hq2 : g' (i, q) = -g' (i, p) := by linear_combination hg's
    rw [hq1, hq2] at hB
    have : 2 * (g (j, p) * g' (i, p)) = 0 := by linear_combination hB
    exact mul_ne_zero hgp hg'p ((mul_eq_zero.1 this).resolve_left two_ne_zero)
  ·
    have hzs := Sr_sum he hz
    obtain ⟨a, b, hab, ha, hb⟩ := two_supp z hz0 hzs
    have hzv : ∀ m, (m = p ∨ m = q ∨ m = p' ∨ m = q') → z m = 0 := by
      intro m hm
      rcases hm with rfl | rfl | rfl | rfl
      · simpa [single] using (hkpq _ hzKi).1
      · simpa [single] using (hkpq _ hzKi).2
      · simpa [single] using (hkpq' _ hzKj).1
      · simpa [single] using (hkpq' _ hzKj).2
    have hap : a ≠ p := fun h => ha (hzv a (Or.inl h))
    have haq : a ≠ q := fun h => ha (hzv a (Or.inr (Or.inl h)))
    have hap' : a ≠ p' := fun h => ha (hzv a (Or.inr (Or.inr (Or.inl h))))
    have haq' : a ≠ q' := fun h => ha (hzv a (Or.inr (Or.inr (Or.inr h))))
    have cI := constT ((Kr L i).map (rowMap k)) hPi hpq
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨(hkpq x hx).1, (hkpq x hx).2, (hi x hx).2⟩)
      (η := η) (by rintro _ ⟨x, hx, rfl⟩; exact hηU x (mem_Kr.1 hx).1)
    have cJ := constT ((Kr L j).map (rowMap k)) hPj hpq'
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨(hkpq' x hx).1, (hkpq' x hx).2, (hj x hx).2⟩)
      (η := η) (by rintro _ ⟨x, hx, rfl⟩; exact hηU x (mem_Kr.1 hx).1)
    set s0 : Fin 5 := if (p = p' ∨ p = q') then p else q with hs0
    have hconst : ∀ l, l ≠ s0 → η l = η a := by
      intro l hl
      by_cases hp : (p = p' ∨ p = q')
      · rw [hs0, if_pos hp] at hl
        by_cases hlq : l = q
        · have hq : ¬ (q = p' ∨ q = q') := fun h => hT ⟨hp, h⟩
          push_neg at hq
          rw [hlq]; exact cJ q a hq.1 hq.2 hap' haq'
        · exact cI l a hl hlq hap haq
      · rw [hs0, if_neg hp] at hl
        by_cases hlp : l = p
        · push_neg at hp
          rw [hlp]; exact cJ p a hp.1 hp.2 hap' haq'
        · exact cI l a hlp hl hap haq
    have hsum1 : ∑ l, (η l - η a) = η s0 - η a :=
      Finset.sum_eq_single s0 (fun l _ hl => by rw [hconst l hl, sub_self]) (by simp)
    have hsum2 : ∑ l, (η l ^ 2 - η a ^ 2) = η s0 ^ 2 - η a ^ 2 :=
      Finset.sum_eq_single s0 (fun l _ hl => by rw [hconst l hl, sub_self]) (by simp)
    rw [Finset.sum_sub_distrib, hη1] at hsum1
    rw [Finset.sum_sub_distrib, hη2] at hsum2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum1 hsum2
    push_cast at hsum1 hsum2
    have hs0v : η s0 = -4 * η a := by linear_combination -hsum1
    rw [hs0v] at hsum2
    have h20 : η a ^ 2 = 0 := by linear_combination -hsum2 / 20
    have hηa : η a = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h20
    apply hη0
    funext l
    by_cases hl : l = s0
    · rw [hl, hs0v, hηa]; simp
    · rw [hconst l hl, hηa]; rfl

end PEqualNP.Outside.L_gct_350.T2

namespace PEqualNP.Outside.L_gct_350.T2

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem C1for_of {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6) :
    C1for L :=
  fun hij hik hjk hk3 hs => PEqualNP.Outside.L_gct_350.T1.C1 he hdim hij hik hjk hk3 hs

theorem no_s001_b201_c1' {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 0) (hsj : finrank ℂ (Sr L j) = 0) (hsk : finrank ℂ (Sr L k) = 1)
    (hki : finrank ℂ (Kr L i) = 3) (hkj : finrank ℂ (Kr L j) = 2) (hkk : finrank ℂ (Kr L k) = 3) :
    False :=
  no_s001_b201_c1 he hdim (C1for_of he hdim) hij hik hjk hsi hsj hsk hki hkj hkk

theorem no_s001_b311' {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 0) (hsj : finrank ℂ (Sr L j) = 0) (hsk : finrank ℂ (Sr L k) = 1)
    (hki : finrank ℂ (Kr L i) = 2) (hkj : finrank ℂ (Kr L j) = 2) (hkk : finrank ℂ (Kr L k) = 3)
    (hsig : sig L = 6) : False :=
  no_s001_b311 he hdim (C1for_of he hdim) hij hik hjk hsi hsj hsk hki hkj hkk hsig

end PEqualNP.Outside.L_gct_350.T2

namespace PEqualNP.Outside.L_gct_350.T2

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Found PEqualNP.Outside.L_gct_350.D35K444 Finset Module

theorem rest2' : ∀ p q l : Fin 5, p ≠ q → p ≠ l → q ≠ l → ∃ a b, a ≠ b ∧ a ≠ p ∧ a ≠ q ∧ a ≠ l ∧
    b ≠ p ∧ b ≠ q ∧ b ≠ l ∧ ∀ m, m = p ∨ m = q ∨ m = l ∨ m = a ∨ m = b := by decide

theorem six_pts : ∀ p q p' q' l m : Fin 5, p ≠ q → p' ≠ q' → p ≠ p' → p ≠ q' → q ≠ p' → q ≠ q' →
    l ≠ p → l ≠ q → l ≠ p' → l ≠ q' → m ≠ p → m ≠ q → m ≠ p' → m ≠ q' → l = m := by
  intro p q p' q' l m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  by_contra hlm
  have hinj : Function.Injective ![p, q, p', q', l, m] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;> first | rfl | simp_all
  have := Fintype.card_le_of_injective _ hinj
  simp at this

theorem sum5 (f : Fin 5 → ℂ) {p q l a b : Fin 5} (hpq : p ≠ q) (hpl : p ≠ l) (hql : q ≠ l)
    (hab : a ≠ b) (hap : a ≠ p) (haq : a ≠ q) (hal : a ≠ l) (hbp : b ≠ p) (hbq : b ≠ q) (hbl : b ≠ l)
    (hcov : ∀ m, m = p ∨ m = q ∨ m = l ∨ m = a ∨ m = b) :
    ∑ m, f m = f p + f q + f l + f a + f b := by
  rw [← Finset.sum_subset (Finset.subset_univ {p, q, l, a, b})]
  · rw [Finset.sum_insert (by simp [hpq, hpl, hap.symm, hbp.symm]),
      Finset.sum_insert (by simp [hql, haq.symm, hbq.symm]),
      Finset.sum_insert (by simp [hal.symm, hbl.symm]), Finset.sum_insert (by simp [hab]),
      Finset.sum_singleton]
    ring
  · intro m _ hm
    exfalso; apply hm
    rcases hcov m with h | h | h | h | h <;> simp [h]

theorem sum2 (x : Fin 5 → ℂ) {a b : Fin 5} (hab : a ≠ b) (h : ∀ m, m ≠ a → m ≠ b → x m = 0) :
    ∑ m, x m = x a + x b :=
  Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
    (fun c _ hc => h c hc.1 hc.2)

theorem A1 (z1 x2 y2 : Fin 5 → ℂ) {p' q' : Fin 5} (hpq' : p' ≠ q')
    (hz : ∀ m, m ≠ p' → m ≠ q' → z1 m = 0) (sz : ∑ m, z1 m = 0) (nz : z1 ≠ 0)
    (hx : ∀ m, m ≠ p' → m ≠ q' → x2 m = 0) (sx : ∑ m, x2 m = 0) (nx : x2 ≠ 0)
    (hy : y2 p' = 0 ∧ y2 q' = 0) (sr : ∑ m, z1 m * (x2 m + y2 m) = 0) : False := by
  rw [sum2 z1 hpq' hz] at sz
  rw [sum2 x2 hpq' hx] at sx
  rw [sum2 _ hpq' (fun m h1 h2 => by simp [hz m h1 h2]), hy.1, hy.2] at sr
  have hz0 : z1 p' ≠ 0 := by
    intro h0; apply nz; funext m
    by_cases h1 : m = p'
    · rw [h1, h0]; rfl
    · by_cases h2 : m = q'
      · rw [h2]; show z1 q' = 0; linear_combination sz - h0
      · exact hz m h1 h2
  have hx0 : x2 p' ≠ 0 := by
    intro h0; apply nx; funext m
    by_cases h1 : m = p'
    · rw [h1, h0]; rfl
    · by_cases h2 : m = q'
      · rw [h2]; show x2 q' = 0; linear_combination sx - h0
      · exact hx m h1 h2
  have : 2 * (z1 p' * x2 p') = 0 := by
    have e1 : z1 q' = -z1 p' := by linear_combination sz
    have e2 : x2 q' = -x2 p' := by linear_combination sx
    rw [e1, e2] at sr; linear_combination sr
  exact mul_ne_zero hz0 hx0 ((mul_eq_zero.1 this).resolve_left two_ne_zero)

theorem sh_core (x1 y1 x2 y2 z1 z2 : Fin 5 → ℂ) {s r r' a b : Fin 5} (hsr : s ≠ r) (hsr' : s ≠ r')
    (hrr' : r ≠ r') (hab : a ≠ b) (has : a ≠ s) (har : a ≠ r) (har' : a ≠ r') (hbs : b ≠ s)
    (hbr : b ≠ r) (hbr' : b ≠ r') (hcov : ∀ m, m = s ∨ m = r ∨ m = r' ∨ m = a ∨ m = b)
    (hx1 : ∀ m, m ≠ s → m ≠ r → x1 m = 0) (sx1 : ∑ m, x1 m = 0) (nx1 : x1 s ≠ 0)
    (hx2 : ∀ m, m ≠ s → m ≠ r' → x2 m = 0) (sx2 : ∑ m, x2 m = 0) (nx2 : x2 s ≠ 0)
    (hy1 : y1 s = 0 ∧ y1 r = 0) (sy1 : ∑ m, y1 m = 0)
    (hy2 : y2 s = 0 ∧ y2 r' = 0) (sy2 : ∑ m, y2 m = 0)
    (hz1 : z1 s = 0 ∧ z1 r = 0 ∧ z1 b = 0) (sz1 : ∑ m, z1 m = 0) (nz1 : z1 a ≠ 0)
    (hz2 : z2 s = 0 ∧ z2 r' = 0 ∧ z2 a = 0) (sz2 : ∑ m, z2 m = 0) (nz2 : z2 b ≠ 0)
    (sr1 : ∑ m, z1 m * (x2 m + y2 m) = 0) (sr2 : ∑ m, z2 m * (x1 m + y1 m) = 0)
    (cross : ∑ m, (x1 m * y2 m + y1 m * (x2 m + y2 m)) = 0) : False := by
  have S := fun f => sum5 f hsr hsr' hrr' hab has har har' hbs hbr hbr' hcov
  rw [S] at sx1 sx2 sy1 sy2 sz1 sz2 sr1 sr2 cross
  have x1a := hx1 a has har
  have x1b := hx1 b hbs hbr
  have x1r' := hx1 r' hsr'.symm hrr'.symm
  have x2a := hx2 a has har'
  have x2b := hx2 b hbs hbr'
  have x2r := hx2 r hsr.symm hrr'
  simp only [x1a, x1b, x1r', x2a, x2b, x2r, hy1.1, hy1.2, hy2.1, hy2.2, hz1.1, hz1.2.1, hz1.2.2,
    hz2.1, hz2.2.1, hz2.2.2] at sx1 sx2 sy1 sy2 sz1 sz2 sr1 sr2 cross

  have p1 : y2 a = -x2 s := by
    have : z1 a * (x2 s + y2 a) = 0 := by linear_combination sr1 - (x2 r') * sz1 + z1 a * sx2
    have := (mul_eq_zero.1 this).resolve_left nz1
    linear_combination this
  have p2 : y1 b = -x1 s := by
    have : z2 b * (x1 s + y1 b) = 0 := by linear_combination sr2 - (x1 r) * sz2 + z2 b * sx1
    have := (mul_eq_zero.1 this).resolve_left nz2
    linear_combination this
  have : 2 * (x1 s * x2 s) = 0 := by
    linear_combination -cross + y2 r * sx1 + y1 r' * sx2 - x1 s * sy2 - x2 s * sy1
      + (y2 b + x2 s) * p2 + (y1 a + x1 s) * p1
  exact mul_ne_zero nx1 nx2 ((mul_eq_zero.1 this).resolve_left two_ne_zero)

theorem nz_two (x : Fin 5 → ℂ) {a b : Fin 5} (hab : a ≠ b) (h : ∀ m, m ≠ a → m ≠ b → x m = 0)
    (sx : ∑ m, x m = 0) (nx : x ≠ 0) : x a ≠ 0 := by
  rw [sum2 x hab h] at sx
  intro h0; apply nx; funext m
  by_cases h1 : m = a
  · rw [h1, h0]; rfl
  · by_cases h2 : m = b
    · rw [h2]; show x b = 0; linear_combination sx - h0
    · exact h m h1 h2

theorem sh_full (x1 y1 x2 y2 z1 z2 : Fin 5 → ℂ) {s r r' : Fin 5} (hsr : s ≠ r) (hsr' : s ≠ r')
    (hrr' : r ≠ r')
    (hx1 : ∀ m, m ≠ s → m ≠ r → x1 m = 0) (sx1 : ∑ m, x1 m = 0) (nx1 : x1 ≠ 0)
    (hx2 : ∀ m, m ≠ s → m ≠ r' → x2 m = 0) (sx2 : ∑ m, x2 m = 0) (nx2 : x2 ≠ 0)
    (hy1 : y1 s = 0 ∧ y1 r = 0) (sy1 : ∑ m, y1 m = 0)
    (hy2 : y2 s = 0 ∧ y2 r' = 0) (sy2 : ∑ m, y2 m = 0)
    (hz1 : z1 s = 0 ∧ z1 r = 0) (sz1 : ∑ m, z1 m = 0) (nz1 : z1 ≠ 0)
    (hz2 : z2 s = 0 ∧ z2 r' = 0) (sz2 : ∑ m, z2 m = 0) (nz2 : z2 ≠ 0)
    (hdisj : ∀ l, z1 l = 0 ∨ z2 l = 0)
    (sr1 : ∑ m, z1 m * (x2 m + y2 m) = 0) (sr2 : ∑ m, z2 m * (x1 m + y1 m) = 0)
    (cross : ∑ m, (x1 m * y2 m + y1 m * (x2 m + y2 m)) = 0) : False := by
  obtain ⟨a, b, hab, has, har, har', hbs, hbr, hbr', hcov⟩ := rest2' s r r' hsr hsr' hrr'
  have mx1 := nz_two x1 hsr hx1 sx1 nx1
  have mx2 := nz_two x2 hsr' hx2 sx2 nx2
  have S := fun f => sum5 f hsr hsr' hrr' hab has har har' hbs hbr hbr' hcov
  have hcov' : ∀ m, m = s ∨ m = r ∨ m = r' ∨ m = b ∨ m = a := by
    intro m; rcases hcov m with h | h | h | h | h <;> simp [h]

  have z1ab : z1 a ≠ 0 ∨ z1 b ≠ 0 := by
    by_contra hcon; push_neg at hcon
    apply nz1; funext m
    have hs := sz1; rw [S, hz1.1, hz1.2, hcon.1, hcon.2] at hs
    rcases hcov m with h | h | h | h | h <;> rw [h]
    · exact hz1.1
    · exact hz1.2
    · show z1 r' = 0; linear_combination hs
    · exact hcon.1
    · exact hcon.2
  have z2ab : z2 a ≠ 0 ∨ z2 b ≠ 0 := by
    by_contra hcon; push_neg at hcon
    apply nz2; funext m
    have hs := sz2; rw [S, hz2.1, hz2.2, hcon.1, hcon.2] at hs
    rcases hcov m with h | h | h | h | h <;> rw [h]
    · exact hz2.1
    · show z2 r = 0; linear_combination hs
    · exact hz2.2
    · exact hcon.1
    · exact hcon.2
  by_cases h1a : z1 a = 0
  · have h1b : z1 b ≠ 0 := z1ab.resolve_left (fun h => h h1a)
    have h2b : z2 b = 0 := (hdisj b).resolve_left h1b
    have h2a : z2 a ≠ 0 := z2ab.resolve_right (fun h => h h2b)
    exact sh_core x1 y1 x2 y2 z1 z2 hsr hsr' hrr' hab.symm hbs hbr hbr' has har har' hcov'
      hx1 sx1 mx1 hx2 sx2 mx2 hy1 sy1 hy2 sy2 ⟨hz1.1, hz1.2, h1a⟩ sz1 h1b ⟨hz2.1, hz2.2, h2b⟩ sz2 h2a
      sr1 sr2 cross
  · have h2a : z2 a = 0 := (hdisj a).resolve_left h1a
    have h2b : z2 b ≠ 0 := z2ab.resolve_left (fun h => h h2a)
    have h1b : z1 b = 0 := (hdisj b).resolve_right h2b
    exact sh_core x1 y1 x2 y2 z1 z2 hsr hsr' hrr' hab has har har' hbs hbr hbr' hcov
      hx1 sx1 mx1 hx2 sx2 mx2 hy1 sy1 hy2 sy2 ⟨hz1.1, hz1.2, h1b⟩ sz1 h1a ⟨hz2.1, hz2.2, h2a⟩ sz2 h2b
      sr1 sr2 cross

theorem notin2 {s r p q m : Fin 5} (hP : ∀ m, (m = s ∨ m = r) ↔ (m = p ∨ m = q)) (h1 : m ≠ s)
    (h2 : m ≠ r) : m ≠ p ∧ m ≠ q := by
  constructor
  · intro h; rcases (hP m).2 (Or.inl h) with h' | h'
    · exact h1 h'
    · exact h2 h'
  · intro h; rcases (hP m).2 (Or.inr h) with h' | h'
    · exact h1 h'
    · exact h2 h'

theorem at2 (v : Fin 5 → ℂ) {s r p q : Fin 5} (hP : ∀ m, (m = s ∨ m = r) ↔ (m = p ∨ m = q))
    (hv : v p = 0 ∧ v q = 0) : v s = 0 ∧ v r = 0 := by
  constructor
  · rcases (hP s).1 (Or.inl rfl) with h | h <;> rw [h]
    · exact hv.1
    · exact hv.2
  · rcases (hP r).1 (Or.inr rfl) with h | h <;> rw [h]
    · exact hv.1
    · exact hv.2

theorem no_s011_b110_d2 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 0) (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1)
    (hki : finrank ℂ (Kr L i) = 2) (hkj : finrank ℂ (Kr L j) = 2) (hkk : finrank ℂ (Kr L k) = 2) :
    False := by
  have hne1 : Sr L j ≠ ⊥ := by intro h; rw [h, finrank_bot] at hsj; omega
  have hne2 : Sr L k ≠ ⊥ := by intro h; rw [h, finrank_bot] at hsk; omega
  obtain ⟨z1, hz1, n1⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne1
  obtain ⟨z2, hz2, n2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne2
  have hz1' : single j z1 ∈ L := hz1
  have hz2' : single k z2 ∈ L := hz2
  have hs1 := Sr_sum he hz1
  have hs2 := Sr_sum he hz2
  have hdisj : ∀ l, z1 l = 0 ∨ z2 l = 0 := disj_rho4 he hdim hij hik hjk hki hz1 hz2
  obtain ⟨g1, hg1, hg1i⟩ : ∃ g ∈ Kr L k, ∃ l, g (i, l) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hle : Kr L k ≤ Kr L k ⊓ Kr L i := fun x hx =>
      ⟨hx, (mem_Kr.2 ⟨(mem_Kr.1 hx).1, hcon x hx⟩)⟩
    have h1 := Submodule.finrank_mono hle
    have h2 : finrank ℂ (Kr L k ⊓ Kr L i : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = finrank ℂ (Sr L j) :=
      finrank_KK hjk hij.symm hik.symm
    omega
  obtain ⟨g2, hg2, hg2i⟩ : ∃ g ∈ Kr L j, ∃ l, g (i, l) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hle : Kr L j ≤ Kr L j ⊓ Kr L i := fun x hx =>
      ⟨hx, (mem_Kr.2 ⟨(mem_Kr.1 hx).1, hcon x hx⟩)⟩
    have h1 := Submodule.finrank_mono hle
    have h2 : finrank ℂ (Kr L j ⊓ Kr L i : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = finrank ℂ (Sr L k) :=
      finrank_KK hjk.symm hik.symm hij.symm
    omega
  have hg1L := (mem_Kr.1 hg1).1
  have hg2L := (mem_Kr.1 hg2).1
  have hPj : 2 ≤ finrank ℂ ((Kr L k).map (rowMap j)) := by
    have := proj_dim L hjk.symm hik.symm hij.symm; omega
  have hPk : 2 ≤ finrank ℂ ((Kr L j).map (rowMap k)) := by
    have := proj_dim L hjk hij.symm hik.symm; omega
  obtain ⟨p, q, hpq, hoff, hjpq⟩ := lemmaP12 he hdim hjk.symm hik.symm hij.symm hkk hPj hg1 hg1i
  obtain ⟨p', q', hpq', hoff', hkpq'⟩ := lemmaP12 he hdim hjk hij.symm hik.symm hkj hPk hg2 hg2i
  have hsK := sums_k2 he hdim hik.symm hjk.symm hij hkk
  have hsJ := sums_k2 he hdim hij.symm hjk hik hkj
  have hz1K : single j z1 ∈ Kr L k := mem_Kr.2 ⟨hz1', fun l => by simp [single, hjk.symm]⟩
  have hz2K : single k z2 ∈ Kr L j := mem_Kr.2 ⟨hz2', fun l => by simp [single, hjk]⟩
  have z1pq : z1 p = 0 ∧ z1 q = 0 := by
    have := hjpq _ hz1K; simpa [single] using this
  have z2pq : z2 p' = 0 ∧ z2 q' = 0 := by
    have := hkpq' _ hz2K; simpa [single] using this
  have sr1 := (SR he hij.symm hjk hik hz1' hg2L).2.1
  have sr2 := (SR he hik.symm hjk.symm hij hz2' hg1L).2.1

  have hg1z : ∀ r, rs g1 r = 0 := by
    intro r
    rcases rows3 hij hik hjk r with rfl | rfl | rfl
    · exact (hsK g1 hg1).1
    · exact (hsK g1 hg1).2
    · simp [rs, (mem_Kr.1 hg1).2]
  have hg2z : ∀ r, rs g2 r = 0 := by
    intro r
    rcases rows3 hij hik hjk r with rfl | rfl | rfl
    · exact (hsJ g2 hg2).1
    · simp [rs, (mem_Kr.1 hg2).2]
    · exact (hsJ g2 hg2).2
  have hB : ZRb g1 g2 = 0 := by
    rw [e2_cross hg1z hg2z, (he _ (L.add_mem hg1L hg2L)).2.1, (he g1 hg1L).2.1, (he g2 hg2L).2.1]
    ring
  rw [ZRb_apply] at hB
  have cross : ∑ m, (g1 (i, m) * g2 (k, m) + g1 (j, m) * (g2 (i, m) + g2 (k, m))) = 0 := by
    rw [← hB]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [row_cyc hij hik hjk, (mem_Kr.1 hg1).2 l, (mem_Kr.1 hg2).2 l]; ring

  have nx1 : (fun l => g1 (i, l)) ≠ 0 := by
    obtain ⟨l, hl⟩ := hg1i; intro h; exact hl (congrFun h l)
  have nx2 : (fun l => g2 (i, l)) ≠ 0 := by
    obtain ⟨l, hl⟩ := hg2i; intro h; exact hl (congrFun h l)
  have sx1 : ∑ m, g1 (i, m) = 0 := (hsK g1 hg1).1
  have sy1 : ∑ m, g1 (j, m) = 0 := (hsK g1 hg1).2
  have sx2 : ∑ m, g2 (i, m) = 0 := (hsJ g2 hg2).1
  have sy2 : ∑ m, g2 (k, m) = 0 := (hsJ g2 hg2).2
  by_cases hT : (p = p' ∨ p = q') ∧ (q = p' ∨ q = q')
  ·
    have hin := setq p q p' q' hpq hpq' hT.1 hT.2
    have hz0 : ∀ l, (l = p' ∨ l = q') → z1 l = 0 := by
      intro l hl
      rcases hin l hl with h | h <;> rw [h]
      · exact z1pq.1
      · exact z1pq.2
    apply n1
    refine F9 ((Kr L j).map (rowMap k)) hPk hpq'
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨(hsJ x hx).2, (hkpq' x hx).1, (hkpq' x hx).2⟩)
      hs1 (hz0 p' (Or.inl rfl)) (hz0 q' (Or.inr rfl)) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hsr := (SR he hij.symm hjk hik hz1' (mem_Kr.1 hv).1).2.1
    have hzi : ∑ l, z1 l * v (i, l) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : l = p' ∨ l = q'
      · rw [hz0 l hl, zero_mul]
      · push_neg at hl; rw [hoff' v hv l hl.1 hl.2, mul_zero]
    have e : ∑ l, z1 l * (v (i, l) + v (k, l)) = ∑ l, z1 l * v (i, l) + ∑ l, z1 l * v (k, l) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [e, hzi, zero_add] at hsr
    exact hsr
  by_cases hS : p = p' ∨ p = q' ∨ q = p' ∨ q = q'
  ·
    obtain ⟨s, r, r', hsr, hsr', hrr', hP, hP'⟩ : ∃ s r r' : Fin 5, s ≠ r ∧ s ≠ r' ∧ r ≠ r' ∧
        (∀ m, (m = s ∨ m = r) ↔ (m = p ∨ m = q)) ∧ (∀ m, (m = s ∨ m = r') ↔ (m = p' ∨ m = q')) := by
      rcases hS with h | h | h | h
      · subst h
        exact ⟨p, q, q', hpq, hpq', fun h => hT ⟨Or.inl rfl, Or.inr h⟩, fun m => Iff.rfl,
          fun m => Iff.rfl⟩
      · subst h
        exact ⟨p, q, p', hpq, hpq'.symm, fun h => hT ⟨Or.inr rfl, Or.inl h⟩, fun m => Iff.rfl,
          fun m => Or.comm⟩
      · subst h
        exact ⟨q, p, q', hpq.symm, hpq', fun h => hT ⟨Or.inr h, Or.inl rfl⟩, fun m => Or.comm,
          fun m => Iff.rfl⟩
      · subst h
        exact ⟨q, p, p', hpq.symm, hpq'.symm, fun h => hT ⟨Or.inl h, Or.inr rfl⟩, fun m => Or.comm,
          fun m => Or.comm⟩
    exact sh_full (fun l => g1 (i, l)) (fun l => g1 (j, l)) (fun l => g2 (i, l)) (fun l => g2 (k, l))
      z1 z2 hsr hsr' hrr'
      (fun m h1 h2 => hoff g1 hg1 m (notin2 hP h1 h2).1 (notin2 hP h1 h2).2) sx1 nx1
      (fun m h1 h2 => hoff' g2 hg2 m (notin2 hP' h1 h2).1 (notin2 hP' h1 h2).2) sx2 nx2
      (at2 (fun l => g1 (j, l)) hP (hjpq g1 hg1)) sy1
      (at2 (fun l => g2 (k, l)) hP' (hkpq' g2 hg2)) sy2
      (at2 z1 hP z1pq) hs1 n1 (at2 z2 hP' z2pq) hs2 n2 hdisj sr1 sr2 cross
  ·
    push_neg at hS
    obtain ⟨l, hl1, hl2, hl⟩ : ∃ l, l ≠ p' ∧ l ≠ q' ∧ z1 l ≠ 0 := by
      by_contra hcon; push_neg at hcon
      exact A1 z1 (fun l => g2 (i, l)) (fun l => g2 (k, l)) hpq' hcon hs1 n1
        (fun m h1 h2 => hoff' g2 hg2 m h1 h2) sx2 nx2 (hkpq' g2 hg2) sr1
    obtain ⟨m, hm1, hm2, hm⟩ : ∃ m, m ≠ p ∧ m ≠ q ∧ z2 m ≠ 0 := by
      by_contra hcon; push_neg at hcon
      exact A1 z2 (fun l => g1 (i, l)) (fun l => g1 (j, l)) hpq hcon hs2 n2
        (fun m h1 h2 => hoff g1 hg1 m h1 h2) sx1 nx1 (hjpq g1 hg1) sr2
    have hlp : l ≠ p := fun h => hl (h ▸ z1pq.1)
    have hlq : l ≠ q := fun h => hl (h ▸ z1pq.2)
    have hmp : m ≠ p' := fun h => hm (h ▸ z2pq.1)
    have hmq : m ≠ q' := fun h => hm (h ▸ z2pq.2)
    have hlm := six_pts p q p' q' l m hpq hpq' hS.1 hS.2.1 hS.2.2.1 hS.2.2.2 hlp hlq hl1 hl2
      hm1 hm2 hmp hmq
    rcases hdisj l with h | h
    · exact hl h
    · exact hm (hlm ▸ h)

end PEqualNP.Outside.L_gct_350.T2

namespace PEqualNP.Outside.L_gct_350.T2

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Found PEqualNP.Outside.L_gct_350.D35K444 Finset Module

theorem prod_zero_K (N : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) (F G : (Fin 3 × Fin 5 → ℂ) → ℂ)
    (hF : ∀ a b, F (a + b) = F a + F b) (hG : ∀ a b, G (a + b) = G a + G b)
    (h : ∀ a ∈ N, F a * G a = 0) : (∀ a ∈ N, F a = 0) ∨ (∀ a ∈ N, G a = 0) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨a, ha, hFa⟩, ⟨b, hb, hGb⟩⟩ := hcon
  have h1 := h a ha
  have h2 := h b hb
  have h3 := h (a + b) (N.add_mem ha hb)
  have hGa : G a = 0 := (mul_eq_zero.1 h1).resolve_left hFa
  have hFb : F b = 0 := (mul_eq_zero.1 h2).resolve_right hGb
  rw [hF, hG, hGa, hFb, zero_add, add_zero] at h3
  exact mul_ne_zero hFa hGb h3

theorem three_forms (W : Submodule ℂ (Fin 5 → ℂ)) (h3 : finrank ℂ W = 3) {s t u : Fin 5}
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) {z : Fin 5 → ℂ} (hz0 : z ≠ 0) (hzs : z s = 0)
    (hzu : z u = 0) (hW : ∀ w ∈ W, 2 * w s = ∑ l, w l ∧ 2 * w t = ∑ l, w l ∧ ∑ l, z l * w l = 0) :
    False := by
  set u1 : Fin 5 → ℂ := fun l => (if l = s then 2 else 0) - 1 with hu1
  set u2 : Fin 5 → ℂ := fun l => (if l = t then 2 else 0) - 1 with hu2
  have hli : LinearIndependent ℂ ![u1, u2, z] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at hc
    have hu := congrFun hc u
    have hs := congrFun hc s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hu1, hu2, hzu, hzs,
      hsu.symm, htu.symm, hst, if_true, if_false] at hu hs
    have c0 : c 0 = 0 := by linear_combination (hs - hu) / 2
    have c1 : c 1 = 0 := by linear_combination (-hu - hs) / 2
    have c2 : c 2 = 0 := by
      obtain ⟨l, hl⟩ : ∃ l, z l ≠ 0 := by
        by_contra hcon; push_neg at hcon; exact hz0 (funext hcon)
      have := congrFun hc l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, c0, c1, zero_mul,
        zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right hl
    intro r; fin_cases r
    exacts [c0, c1, c2]
  set Y := dotForm.orthogonal (Submodule.span ℂ (Set.range ![u1, u2, z])) with hY
  have hY2 : finrank ℂ Y = 2 := by
    have h1 := dot_perp_dim (Submodule.span ℂ (Set.range ![u1, u2, z]))
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h2
    rw [hY]; omega
  have hWY : W ≤ Y := by
    intro w hw
    obtain ⟨e1, e2, e3⟩ := hW w hw
    rw [hY, LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
    have d1 : dotForm u1 w = 0 := by
      rw [dotForm_apply]
      simp only [hu1, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linear_combination e1
    have d2 : dotForm u2 w = 0 := by
      rw [dotForm_apply]
      simp only [hu2, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linear_combination e2
    have d3 : dotForm z w = 0 := by rw [dotForm_apply]; exact e3
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, d1, d2, d3, smul_eq_mul, mul_zero, add_zero]
  have := Submodule.finrank_mono hWY
  omega

theorem sh112 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1)
    (hki : finrank ℂ (Kr L i) = 4) (hkj : finrank ℂ (Kr L j) = 2) (hkk : finrank ℂ (Kr L k) = 2)
    {z1 z2 : Fin 5 → ℂ} (hz1 : z1 ∈ Sr L j) (n1 : z1 ≠ 0) (hz2 : z2 ∈ Sr L k) (n2 : z2 ≠ 0)
    {g1 g2 : Fin 3 × Fin 5 → ℂ} (hg1 : g1 ∈ Kr L k) (hg2 : g2 ∈ Kr L j)
    {s r r' : Fin 5} (hsr : s ≠ r) (hsr' : s ≠ r') (hrr' : r ≠ r')
    (hx1 : ∀ m, m ≠ s → m ≠ r → g1 (i, m) = 0) (sx1 : ∑ m, g1 (i, m) = 0) (nx1 : g1 (i, s) ≠ 0)
    (hx2 : ∀ m, m ≠ s → m ≠ r' → g2 (i, m) = 0) (sx2 : ∑ m, g2 (i, m) = 0) (nx2 : g2 (i, s) ≠ 0)
    (hz1v : z1 s = 0 ∧ z1 r = 0) (hz2v : z2 s = 0 ∧ z2 r' = 0) : False := by
  have hz1' : single j z1 ∈ L := hz1
  have hz2' : single k z2 ∈ L := hz2
  have hg1L := (mem_Kr.1 hg1).1
  have hg2L := (mem_Kr.1 hg2).1
  have ex1 : g1 (i, r) = -g1 (i, s) := by
    have := sx1; rw [sum2 (fun m => g1 (i, m)) hsr hx1] at this; linear_combination this
  have ex2 : g2 (i, r') = -g2 (i, s) := by
    have := sx2; rw [sum2 (fun m => g2 (i, m)) hsr' hx2] at this; linear_combination this

  have hli : LinearIndependent ℂ ![(fun m => g1 (i, m)), (fun m => g2 (i, m))] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hr := congrFun hab r
    have hr' := congrFun hab r'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr hr'
    rw [ex1, hx2 r hsr.symm hrr'] at hr
    rw [ex2, hx1 r' hsr'.symm hrr'.symm] at hr'
    have ha : a = 0 := by
      have : a * g1 (i, s) = 0 := by linear_combination -hr
      exact (mul_eq_zero.1 this).resolve_right nx1
    have hb : b = 0 := by
      have : b * g2 (i, s) = 0 := by linear_combination -hr'
      exact (mul_eq_zero.1 this).resolve_right nx2
    exact ⟨ha, hb⟩
  have hU : ∀ v ∈ L, ∃ c : Fin 2 → ℂ, ∀ l, v (i, l) = c 0 * g1 (i, l) + c 1 * g2 (i, l) := by
    have hle : Submodule.span ℂ (Set.range ![(fun m => g1 (i, m)), (fun m => g2 (i, m))]) ≤ Ur L i := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      fin_cases n
      · exact ⟨g1, hg1L, rfl⟩
      · exact ⟨g2, hg2L, rfl⟩
    have hd := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at hd
    have hr := rho_add_k L i
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    intro v hv
    have : rowMap i v ∈ Submodule.span ℂ (Set.range ![(fun m => g1 (i, m)), (fun m => g2 (i, m))]) := by
      rw [heq]; exact ⟨v, hv, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    refine ⟨c, fun l => ?_⟩
    have := congrFun hc l
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm

  have a1 : z1 r' ≠ 0 := by
    intro h0
    apply lemmaK he hdim hjk.symm hik.symm hij.symm hkk hz1 n1
    intro v hv
    obtain ⟨c, hc⟩ := hU v hv
    apply Finset.sum_eq_zero
    intro l _
    rw [hc l]
    by_cases hls : l = s
    · rw [hls, hz1v.1]; ring
    · by_cases hlr : l = r
      · rw [hlr, hz1v.2]; ring
      · rw [hx1 l hls hlr]
        by_cases hlr' : l = r'
        · rw [hlr', h0]; ring
        · rw [hx2 l hls hlr']; ring
  have a2 : z2 r ≠ 0 := by
    intro h0
    apply lemmaK he hdim hjk hij.symm hik.symm hkj hz2 n2
    intro v hv
    obtain ⟨c, hc⟩ := hU v hv
    apply Finset.sum_eq_zero
    intro l _
    rw [hc l]
    by_cases hls : l = s
    · rw [hls, hz2v.1]; ring
    · by_cases hlr' : l = r'
      · rw [hlr', hz2v.2]; ring
      · rw [hx2 l hls hlr']
        by_cases hlr : l = r
        · rw [hlr, h0]; ring
        · rw [hx1 l hls hlr]; ring

  have test : ∀ h ∈ Hr L i, h s = h r ∧ h s = h r' := by
    intro h hh
    have t1 := (mem_Hr.1 hh).2 g1 hg1L
    have t2 := (mem_Hr.1 hh).2 g2 hg2L
    rw [sum2 _ hsr (fun m h1 h2 => by simp [hx1 m h1 h2]), ex1] at t1
    rw [sum2 _ hsr' (fun m h1 h2 => by simp [hx2 m h1 h2]), ex2] at t2
    constructor
    · have : (h s - h r) * g1 (i, s) = 0 := by linear_combination t1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right nx1)
    · have : (h s - h r') * g2 (i, s) = 0 := by linear_combination t2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right nx2)

  have pb : ∀ v ∈ Kr L i, 2 * v (k, r') = ∑ m, v (k, m) := by
    intro v hv
    have hsr1 := (SR he hij.symm hjk hik hz1' (mem_Kr.1 hv).1).2.1
    have haz : ∑ m, v (k, m) * z1 m = 0 := by
      rw [← hsr1]; refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [(mem_Kr.1 hv).2 l]; ring
    have hp := test _ (polar_mem_Hr he hik.symm hjk.symm hij hv hz1 haz)
    simp only [hz1v.1, hz1v.2, zero_mul] at hp
    have := (mul_eq_zero.1 hp.2.symm).resolve_left a1
    linear_combination this
  have pa : ∀ v ∈ Kr L i, 2 * v (j, r) = ∑ m, v (j, m) := by
    intro v hv
    have hsr2 := (SR he hik.symm hjk.symm hij hz2' (mem_Kr.1 hv).1).2.1
    have haz : ∑ m, v (j, m) * z2 m = 0 := by
      rw [← hsr2]; refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [(mem_Kr.1 hv).2 l]; ring
    have hp := test _ (polar_mem_Hr he hij.symm hjk hik hv hz2 haz)
    simp only [hz2v.1, hz2v.2, zero_mul] at hp
    have := (mul_eq_zero.1 hp.1.symm).resolve_left a2
    linear_combination this

  have pc : ∀ v ∈ Kr L i, (2 * v (j, s) - rs v j) * (2 * v (k, s) - rs v k) = 0 := by
    intro v hv
    have hq := test _ (Q_mem_Hr he hij hik hjk hv)
    have har := pa v hv
    simp only [Qf_eq] at hq
    simp only [rs] at har hq ⊢
    simp only [dot] at hq
    linear_combination 2 * hq.1 + (2 * v (k, r) - ∑ m, v (k, m)) * har

  rcases prod_zero_K (Kr L i) (fun v => 2 * v (j, s) - rs v j) (fun v => 2 * v (k, s) - rs v k)
    (fun a b => by simp only [Pi.add_apply, rs_add]; ring)
    (fun a b => by simp only [Pi.add_apply, rs_add]; ring) pc with hF | hG
  · have h3 : finrank ℂ ((Kr L i).map (rowMap j)) = 3 := by
      have := proj_dim L hij hik hjk; omega
    refine three_forms _ h3 hsr hsr' hrr' n2 hz2v.1 hz2v.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨?_, pa v hv, ?_⟩
    · have := hF v hv; simp only [rs] at this
      show 2 * v (j, s) = ∑ l, v (j, l); linear_combination this
    · have hsr2 := (SR he hik.symm hjk.symm hij hz2' (mem_Kr.1 hv).1).2.1
      rw [← hsr2]; refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [(mem_Kr.1 hv).2 l, zero_add]; rfl
  · have h3 : finrank ℂ ((Kr L i).map (rowMap k)) = 3 := by
      have := proj_dim L hik hij hjk.symm; omega
    refine three_forms _ h3 hsr' hsr hrr'.symm n1 hz1v.1 hz1v.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨?_, pb v hv, ?_⟩
    · have := hG v hv; simp only [rs] at this
      show 2 * v (k, s) = ∑ l, v (k, l); linear_combination this
    · have hsr1 := (SR he hij.symm hjk hik hz1' (mem_Kr.1 hv).1).2.1
      rw [← hsr1]; refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [(mem_Kr.1 hv).2 l, zero_add]; rfl

theorem no_s011_b112 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 0) (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1)
    (hki : finrank ℂ (Kr L i) = 4) (hkj : finrank ℂ (Kr L j) = 2) (hkk : finrank ℂ (Kr L k) = 2) :
    False := by
  have hne1 : Sr L j ≠ ⊥ := by intro h; rw [h, finrank_bot] at hsj; omega
  have hne2 : Sr L k ≠ ⊥ := by intro h; rw [h, finrank_bot] at hsk; omega
  obtain ⟨z1, hz1, n1⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne1
  obtain ⟨z2, hz2, n2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne2
  have hz1' : single j z1 ∈ L := hz1
  have hz2' : single k z2 ∈ L := hz2
  have hs1 := Sr_sum he hz1
  have hs2 := Sr_sum he hz2
  have horth : ∑ l, z1 l * z2 l = 0 := (prod_mem_Hr he hij hik hjk hz1 hz2).1
  obtain ⟨g1, hg1, hg1i⟩ : ∃ g ∈ Kr L k, ∃ l, g (i, l) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hle : Kr L k ≤ Kr L k ⊓ Kr L i := fun x hx =>
      ⟨hx, (mem_Kr.2 ⟨(mem_Kr.1 hx).1, hcon x hx⟩)⟩
    have h1 := Submodule.finrank_mono hle
    have h2 : finrank ℂ (Kr L k ⊓ Kr L i : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = finrank ℂ (Sr L j) :=
      finrank_KK hjk hij.symm hik.symm
    omega
  obtain ⟨g2, hg2, hg2i⟩ : ∃ g ∈ Kr L j, ∃ l, g (i, l) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hle : Kr L j ≤ Kr L j ⊓ Kr L i := fun x hx =>
      ⟨hx, (mem_Kr.2 ⟨(mem_Kr.1 hx).1, hcon x hx⟩)⟩
    have h1 := Submodule.finrank_mono hle
    have h2 : finrank ℂ (Kr L j ⊓ Kr L i : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = finrank ℂ (Sr L k) :=
      finrank_KK hjk.symm hik.symm hij.symm
    omega
  have hg2L := (mem_Kr.1 hg2).1
  have hPj : 2 ≤ finrank ℂ ((Kr L k).map (rowMap j)) := by
    have := proj_dim L hjk.symm hik.symm hij.symm; omega
  have hPk : 2 ≤ finrank ℂ ((Kr L j).map (rowMap k)) := by
    have := proj_dim L hjk hij.symm hik.symm; omega
  obtain ⟨p, q, hpq, hoff, hjpq⟩ := lemmaP12 he hdim hjk.symm hik.symm hij.symm hkk hPj hg1 hg1i
  obtain ⟨p', q', hpq', hoff', hkpq'⟩ := lemmaP12 he hdim hjk hij.symm hik.symm hkj hPk hg2 hg2i
  have hsK := sums_k2 he hdim hik.symm hjk.symm hij hkk
  have hsJ := sums_k2 he hdim hij.symm hjk hik hkj
  have hz1K : single j z1 ∈ Kr L k := mem_Kr.2 ⟨hz1', fun l => by simp [single, hjk.symm]⟩
  have hz2K : single k z2 ∈ Kr L j := mem_Kr.2 ⟨hz2', fun l => by simp [single, hjk]⟩
  have z1pq : z1 p = 0 ∧ z1 q = 0 := by
    have := hjpq _ hz1K; simpa [single] using this
  have z2pq : z2 p' = 0 ∧ z2 q' = 0 := by
    have := hkpq' _ hz2K; simpa [single] using this
  have sr1 := (SR he hij.symm hjk hik hz1' hg2L).2.1
  have sr2 := (SR he hik.symm hjk.symm hij hz2' (mem_Kr.1 hg1).1).2.1
  have nx1 : (fun l => g1 (i, l)) ≠ 0 := by
    obtain ⟨l, hl⟩ := hg1i; intro h; exact hl (congrFun h l)
  have nx2 : (fun l => g2 (i, l)) ≠ 0 := by
    obtain ⟨l, hl⟩ := hg2i; intro h; exact hl (congrFun h l)
  have sx1 : ∑ m, g1 (i, m) = 0 := (hsK g1 hg1).1
  have sx2 : ∑ m, g2 (i, m) = 0 := (hsJ g2 hg2).1
  by_cases hT : (p = p' ∨ p = q') ∧ (q = p' ∨ q = q')
  · have hin := setq p q p' q' hpq hpq' hT.1 hT.2
    have hz0 : ∀ l, (l = p' ∨ l = q') → z1 l = 0 := by
      intro l hl
      rcases hin l hl with h | h <;> rw [h]
      · exact z1pq.1
      · exact z1pq.2
    apply n1
    refine F9 ((Kr L j).map (rowMap k)) hPk hpq'
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨(hsJ x hx).2, (hkpq' x hx).1, (hkpq' x hx).2⟩)
      hs1 (hz0 p' (Or.inl rfl)) (hz0 q' (Or.inr rfl)) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hsr := (SR he hij.symm hjk hik hz1' (mem_Kr.1 hv).1).2.1
    have hzi : ∑ l, z1 l * v (i, l) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : l = p' ∨ l = q'
      · rw [hz0 l hl, zero_mul]
      · push_neg at hl; rw [hoff' v hv l hl.1 hl.2, mul_zero]
    have e : ∑ l, z1 l * (v (i, l) + v (k, l)) = ∑ l, z1 l * v (i, l) + ∑ l, z1 l * v (k, l) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [e, hzi, zero_add] at hsr
    exact hsr
  by_cases hS : p = p' ∨ p = q' ∨ q = p' ∨ q = q'
  · obtain ⟨s, r, r', hsr, hsr', hrr', hP, hP'⟩ : ∃ s r r' : Fin 5, s ≠ r ∧ s ≠ r' ∧ r ≠ r' ∧
        (∀ m, (m = s ∨ m = r) ↔ (m = p ∨ m = q)) ∧ (∀ m, (m = s ∨ m = r') ↔ (m = p' ∨ m = q')) := by
      rcases hS with h | h | h | h
      · subst h
        exact ⟨p, q, q', hpq, hpq', fun h => hT ⟨Or.inl rfl, Or.inr h⟩, fun m => Iff.rfl,
          fun m => Iff.rfl⟩
      · subst h
        exact ⟨p, q, p', hpq, hpq'.symm, fun h => hT ⟨Or.inr rfl, Or.inl h⟩, fun m => Iff.rfl,
          fun m => Or.comm⟩
      · subst h
        exact ⟨q, p, q', hpq.symm, hpq', fun h => hT ⟨Or.inr h, Or.inl rfl⟩, fun m => Or.comm,
          fun m => Iff.rfl⟩
      · subst h
        exact ⟨q, p, p', hpq.symm, hpq'.symm, fun h => hT ⟨Or.inl h, Or.inr rfl⟩, fun m => Or.comm,
          fun m => Or.comm⟩
    have hx1 : ∀ m, m ≠ s → m ≠ r → g1 (i, m) = 0 :=
      fun m h1 h2 => hoff g1 hg1 m (notin2 hP h1 h2).1 (notin2 hP h1 h2).2
    have hx2 : ∀ m, m ≠ s → m ≠ r' → g2 (i, m) = 0 :=
      fun m h1 h2 => hoff' g2 hg2 m (notin2 hP' h1 h2).1 (notin2 hP' h1 h2).2
    exact sh112 he hdim hij hik hjk hsj hsk hki hkj hkk hz1 n1 hz2 n2 hg1 hg2 hsr hsr' hrr'
      hx1 sx1 (nz_two (fun m => g1 (i, m)) hsr hx1 sx1 nx1)
      hx2 sx2 (nz_two (fun m => g2 (i, m)) hsr' hx2 sx2 nx2)
      (at2 z1 hP z1pq) (at2 z2 hP' z2pq)
  · push_neg at hS
    obtain ⟨l, hl1, hl2, hl⟩ : ∃ l, l ≠ p' ∧ l ≠ q' ∧ z1 l ≠ 0 := by
      by_contra hcon; push_neg at hcon
      exact A1 z1 (fun l => g2 (i, l)) (fun l => g2 (k, l)) hpq' hcon hs1 n1
        (fun m h1 h2 => hoff' g2 hg2 m h1 h2) sx2 nx2 (hkpq' g2 hg2) sr1
    obtain ⟨m, hm1, hm2, hm⟩ : ∃ m, m ≠ p ∧ m ≠ q ∧ z2 m ≠ 0 := by
      by_contra hcon; push_neg at hcon
      exact A1 z2 (fun l => g1 (i, l)) (fun l => g1 (j, l)) hpq hcon hs2 n2
        (fun m h1 h2 => hoff g1 hg1 m h1 h2) sx1 nx1 (hjpq g1 hg1) sr2
    have hlp : l ≠ p := fun h => hl (h ▸ z1pq.1)
    have hlq : l ≠ q := fun h => hl (h ▸ z1pq.2)
    have hmp : m ≠ p' := fun h => hm (h ▸ z2pq.1)
    have hmq : m ≠ q' := fun h => hm (h ▸ z2pq.2)
    have hlm := six_pts p q p' q' l m hpq hpq' hS.1 hS.2.1 hS.2.2.1 hS.2.2.2 hlp hlq hl1 hl2
      hm1 hm2 hmp hmq
    subst hlm
    have hsum : ∑ b, z1 b * z2 b = z1 l * z2 l := by
      apply Finset.sum_eq_single l
      · intro b _ hb
        by_cases hb1 : b = p
        · rw [hb1, z1pq.1, zero_mul]
        · by_cases hb2 : b = q
          · rw [hb2, z1pq.2, zero_mul]
          · by_cases hb3 : b = p'
            · rw [hb3, z2pq.1, mul_zero]
            · by_cases hb4 : b = q'
              · rw [hb4, z2pq.2, mul_zero]
              · exact absurd (six_pts p q p' q' l b hpq hpq' hS.1 hS.2.1 hS.2.2.1 hS.2.2.2 hlp hlq
                  hl1 hl2 hb1 hb2 hb3 hb4) (Ne.symm hb)
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [hsum] at horth
    exact mul_ne_zero hl hm horth

end PEqualNP.Outside.L_gct_350.T2

namespace PEqualNP.Outside.L_gct_350.T2

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Found PEqualNP.Outside.L_gct_350.D35K444 Finset Module

def dot15 : LinearMap.BilinForm ℂ (Fin 3 × Fin 5 → ℂ) :=
  LinearMap.mk₂ ℂ (fun s t => ∑ p, s p * t p)
    (by intros; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring))
    (by intros; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring))

theorem dot15_apply (s t : Fin 3 × Fin 5 → ℂ) : dot15 s t = ∑ p, s p * t p := rfl

theorem dot15_ker : LinearMap.ker dot15 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot]
  funext p
  have := LinearMap.congr_fun hx (fun r => if r = p then 1 else 0)
  simpa [dot15_apply] using this

theorem dot15_single (j : Fin 3) (w : Fin 5 → ℂ) (x : Fin 3 × Fin 5 → ℂ) :
    dot15 (single j w) x = ∑ l, w l * x (j, l) := by
  rw [dot15_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp [single]
  · intro b _ hb; simp [single, hb]
  · simp

theorem perp_le {n : ℕ} (vs : Fin n → (Fin 5 → ℂ)) (hli : LinearIndependent ℂ vs)
    (W : Submodule ℂ (Fin 5 → ℂ)) (hW : ∀ w ∈ W, ∀ m, ∑ l, vs m l * w l = 0) :
    finrank ℂ W + n ≤ 5 := by
  have h1 := dot_perp_dim (Submodule.span ℂ (Set.range vs))
  have h2 := finrank_span_eq_card hli
  simp only [Fintype.card_fin] at h2
  have hle : W ≤ dotForm.orthogonal (Submodule.span ℂ (Set.range vs)) := by
    intro w hw
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, dotForm_apply, hW w hw,
      smul_eq_mul, mul_zero, Finset.sum_const_zero]
  have := Submodule.finrank_mono hle
  omega

theorem no_s111_b002_d1 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : Sr L i ≠ ⊥) (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1)
    (hki : finrank ℂ (Kr L i) = 4) (hkj : finrank ℂ (Kr L j) = 2) (hkk : finrank ℂ (Kr L k) = 2) :
    False := by
  have hne1 : Sr L j ≠ ⊥ := by intro h; rw [h, finrank_bot] at hsj; omega
  have hne2 : Sr L k ≠ ⊥ := by intro h; rw [h, finrank_bot] at hsk; omega
  obtain ⟨z0, hz0, n0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsi
  obtain ⟨z1, hz1, n1⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne1
  obtain ⟨z2, hz2, n2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne2
  have hz0' : single i z0 ∈ L := hz0
  have hz1' : single j z1 ∈ L := hz1
  have hz2' : single k z2 ∈ L := hz2
  have hs0 := Sr_sum he hz0
  have hs1 := Sr_sum he hz1
  have hs2 := Sr_sum he hz2
  have d01 : ∀ l, z0 l = 0 ∨ z1 l = 0 := disj_rho4 he hdim hik.symm hjk.symm hij hkk hz0 hz1
  have d02 : ∀ l, z0 l = 0 ∨ z2 l = 0 := disj_rho4 he hdim hij.symm hjk hik hkj hz0 hz2
  have o12 : ∑ l, z1 l * z2 l = 0 := (prod_mem_Hr he hij hik hjk hz1 hz2).1

  obtain ⟨a, b, hab, ha, hb⟩ := two_supp z0 n0 hs0
  have hoff0 : ∀ l, l ≠ a → l ≠ b → z0 l = 0 := by
    intro l hla hlb
    by_contra hl
    have v1 : z1 a = 0 ∧ z1 b = 0 ∧ z1 l = 0 :=
      ⟨(d01 a).resolve_left ha, (d01 b).resolve_left hb, (d01 l).resolve_left hl⟩
    have v2 : z2 a = 0 ∧ z2 b = 0 ∧ z2 l = 0 :=
      ⟨(d02 a).resolve_left ha, (d02 b).resolve_left hb, (d02 l).resolve_left hl⟩
    exact n1 (two_left z1 z2 hab (Ne.symm hla) (Ne.symm hlb) v1 v2 hs1 hs2 o12 n2)
  have hz0b : z0 b = -z0 a := by
    have := hs0; rw [sum2 z0 hab hoff0] at this; linear_combination this
  have z1ab : z1 a = 0 ∧ z1 b = 0 := ⟨(d01 a).resolve_left ha, (d01 b).resolve_left hb⟩
  have z2ab : z2 a = 0 ∧ z2 b = 0 := ⟨(d02 a).resolve_left ha, (d02 b).resolve_left hb⟩
  have z01 : ∀ l, z1 l * z0 l = 0 := fun l => by rcases d01 l with h | h <;> simp [h]
  have z02 : ∀ l, z2 l * z0 l = 0 := fun l => by rcases d02 l with h | h <;> simp [h]

  have hUi : finrank ℂ (Ur L i) = 2 := by have := rho_add_k L i; omega
  have hz0U : z0 ∈ Ur L i := Sr_le_Ur L i hz0
  obtain ⟨d, hdU, hdn⟩ : ∃ d ∈ Ur L i, d ∉ Submodule.span ℂ {z0} := by
    by_contra hcon; push_neg at hcon
    have h1 := Submodule.finrank_mono (show Ur L i ≤ Submodule.span ℂ {z0} from hcon)
    have h2 := finrank_span_le_card (R := ℂ) ({z0} : Set (Fin 5 → ℂ))
    simp at h2; omega
  have hli0 : LinearIndependent ℂ ![z0, d] := by
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    by_cases hy : y = 0
    · subst hy
      simp only [zero_smul, add_zero, smul_eq_zero] at hxy
      exact ⟨hxy.resolve_right n0, rfl⟩
    · exfalso; apply hdn
      have hyd : y • d = -(x • z0) := eq_neg_of_add_eq_zero_right hxy
      have : d = (-(y⁻¹ * x)) • z0 := by
        rw [neg_smul, ← smul_smul, ← smul_neg, ← hyd, smul_smul, inv_mul_cancel₀ hy, one_smul]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hU : ∀ v ∈ L, ∃ c : Fin 2 → ℂ, ∀ l, v (i, l) = c 0 * z0 l + c 1 * d l := by
    have hle : Submodule.span ℂ (Set.range ![z0, d]) ≤ Ur L i := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      fin_cases n
      · exact hz0U
      · exact hdU
    have hd := finrank_span_eq_card hli0
    simp only [Fintype.card_fin] at hd
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    intro v hv
    have : rowMap i v ∈ Submodule.span ℂ (Set.range ![z0, d]) := by rw [heq]; exact ⟨v, hv, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    refine ⟨c, fun l => ?_⟩
    have := congrFun hc l
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  obtain ⟨w, hwL, rfl⟩ := hdU

  have ht : ∑ l, z1 l * w (i, l) ≠ 0 := by
    intro h0
    apply lemmaK he hdim hjk.symm hik.symm hij.symm hkk hz1 n1
    intro v hv
    obtain ⟨c, hc⟩ := hU v hv
    simp only [hc, mul_add, Finset.sum_add_distrib]
    have e1 : ∑ l, z1 l * (c 0 * z0 l) = 0 :=
      Finset.sum_eq_zero (fun l _ => by rw [mul_left_comm, z01 l, mul_zero])
    have e2 : ∑ l, z1 l * (c 1 * (rowMap i w) l) = c 1 * ∑ l, z1 l * w (i, l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by simp [rowMap]; ring)
    rw [e1, e2, h0]; ring
  have hs : ∑ l, z2 l * w (i, l) ≠ 0 := by
    intro h0
    apply lemmaK he hdim hjk hij.symm hik.symm hkj hz2 n2
    intro v hv
    obtain ⟨c, hc⟩ := hU v hv
    simp only [hc, mul_add, Finset.sum_add_distrib]
    have e1 : ∑ l, z2 l * (c 0 * z0 l) = 0 :=
      Finset.sum_eq_zero (fun l _ => by rw [mul_left_comm, z02 l, mul_zero])
    have e2 : ∑ l, z2 l * (c 1 * (rowMap i w) l) = c 1 * ∑ l, z2 l * w (i, l) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by simp [rowMap]; ring)
    rw [e1, e2, h0]; ring
  set t := ∑ l, z1 l * w (i, l) with htdef
  set s := ∑ l, z2 l * w (i, l) with hsdef
  set ε1 : Fin 5 → ℂ := fun l => 2 * z1 l * w (i, l) - t with hε1
  set ε2 : Fin 5 → ℂ := fun l => 2 * z2 l * w (i, l) - s with hε2

  have F_z2 : ∀ v ∈ Kr L i, ∑ l, z2 l * v (j, l) = 0 := by
    intro v hv
    have h := (SR he hik.symm hjk.symm hij hz2' (mem_Kr.1 hv).1).2.1
    rw [← h]; exact Finset.sum_congr rfl (fun l _ => by rw [(mem_Kr.1 hv).2 l, zero_add])
  have F_z1 : ∀ v ∈ Kr L i, ∑ l, z1 l * v (k, l) = 0 := by
    intro v hv
    have h := (SR he hij.symm hjk hik hz1' (mem_Kr.1 hv).1).2.1
    rw [← h]; exact Finset.sum_congr rfl (fun l _ => by rw [(mem_Kr.1 hv).2 l, zero_add])
  have F_e2 : ∀ v ∈ Kr L i, ∑ l, ε2 l * v (j, l) = 0 := by
    intro v hv
    have haz : ∑ m, v (j, m) * z2 m = 0 := by
      rw [← F_z2 v hv]; exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
    have hp := (mem_Hr.1 (polar_mem_Hr he hij.symm hjk hik hv hz2 haz)).2 w hwL
    simp only [hε2, hsdef, Fin.sum_univ_five] at hp ⊢
    linear_combination hp
  have F_e1 : ∀ v ∈ Kr L i, ∑ l, ε1 l * v (k, l) = 0 := by
    intro v hv
    have haz : ∑ m, v (k, m) * z1 m = 0 := by
      rw [← F_z1 v hv]; exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
    have hp := (mem_Hr.1 (polar_mem_Hr he hik.symm hjk.symm hij hv hz1 haz)).2 w hwL
    simp only [hε1, htdef, Fin.sum_univ_five] at hp ⊢
    linear_combination hp
  have F_S : ∀ v ∈ Kr L i, v (j, a) + v (k, a) = v (j, b) + v (k, b) := by
    intro v hv
    have h := (SR he hij hik hjk hz0' (mem_Kr.1 hv).1).2.1
    rw [sum2 _ hab (fun m h1 h2 => by simp [hoff0 m h1 h2]), hz0b] at h
    have : z0 a * ((v (j, a) + v (k, a)) - (v (j, b) + v (k, b))) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ha)
  have F_prod : ∀ v ∈ Kr L i, (v (j, a) - v (j, b)) * (rs v j + v (k, a) - v (j, b)) = 0 := by
    intro v hv
    have hq := (mem_Hr.1 (Q_mem_Hr he hij hik hjk hv)).2 _ hz0'
    rw [sum2 _ hab (fun m h1 h2 => by simp [single, hoff0 m h1 h2])] at hq
    simp only [single, if_true] at hq
    rw [hz0b] at hq
    have hQ : z0 a * (Qf (fun m => v (j, m)) (fun m => v (k, m)) a
        - Qf (fun m => v (j, m)) (fun m => v (k, m)) b) = 0 := by linear_combination hq
    have hQ' := (mul_eq_zero.1 hQ).resolve_left ha
    obtain ⟨e1, -⟩ := e12_K he hij hik hjk (mem_Kr.1 hv).1 (mem_Kr.1 hv).2
    have hS := F_S v hv
    simp only [Qf_eq] at hQ'
    linear_combination hQ' / 2 - (v (j, b) - v (j, a)) / 2 * e1 - (2 * v (j, b) - rs v j) / 2 * hS
  rcases prod_zero_K (Kr L i) (fun v => v (j, a) - v (j, b)) (fun v => rs v j + v (k, a) - v (j, b))
    (fun x y => by simp only [Pi.add_apply]; ring)
    (fun x y => by simp only [Pi.add_apply, rs_add]; ring) F_prod with hF | hG
  ·
    have h3 : finrank ℂ ((Kr L i).map (rowMap j)) = 3 := by
      have := proj_dim L hij hik hjk; omega
    have hli : LinearIndependent ℂ ![z2, ε2, z0] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons] at hc
      have ea := congrFun hc a
      have eb := congrFun hc b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hε2, z2ab.1, z2ab.2,
        hz0b] at ea eb
      have c2 : c 2 = 0 := by
        have : 2 * (c 2 * z0 a) = 0 := by linear_combination ea - eb
        exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left two_ne_zero)).resolve_right ha
      have c1 : c 1 = 0 := by
        rw [c2] at ea
        have : c 1 * s = 0 := by linear_combination -ea
        exact (mul_eq_zero.1 this).resolve_right hs
      have c0 : c 0 = 0 := by
        obtain ⟨l, hl⟩ : ∃ l, z2 l ≠ 0 := by
          by_contra hcon; push_neg at hcon; exact n2 (funext hcon)
        have := congrFun hc l
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, c1, c2, zero_mul, add_zero
          ] at this
        exact (mul_eq_zero.1 this).resolve_right hl
      intro r; fin_cases r
      exacts [c0, c1, c2]
    have := perp_le ![z2, ε2, z0] hli ((Kr L i).map (rowMap j)) (by
      rintro _ ⟨v, hv, rfl⟩ m
      fin_cases m
      · exact F_z2 v hv
      · exact F_e2 v hv
      · show ∑ l, z0 l * v (j, l) = 0
        have hFv : v (j, a) - v (j, b) = 0 := hF v hv
        rw [sum2 _ hab (fun m h1 h2 => by simp [hoff0 m h1 h2]), hz0b]
        linear_combination z0 a * hFv)
    omega
  ·
    set ea : Fin 5 → ℂ := fun l => if l = a then 1 else 0 with hea
    set eb : Fin 5 → ℂ := fun l => if l = b then 1 else 0 with heb
    set us : Fin 7 → (Fin 3 × Fin 5 → ℂ) := ![single j z2, single j ε2, single k z1, single k ε1,
      single j (fun _ => 1) + single k (fun _ => 1), single j (ea - eb) + single k (ea - eb),
      single j ((fun _ => 1) - eb) + single k ea] with hus
    have hsa : ∑ l, ea l = 1 := by simp [hea]
    have hsb : ∑ l, eb l = 1 := by simp [heb]
    have he2s : ∑ l, ε2 l = -3 * s := by
      have : ∑ l, 2 * z2 l * w (i, l) = 2 * s := by
        rw [hsdef, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      simp only [hε2, Finset.sum_sub_distrib, this, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have he1s : ∑ l, ε1 l = -3 * t := by
      have : ∑ l, 2 * z1 l * w (i, l) = 2 * t := by
        rw [htdef, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      simp only [hε1, Finset.sum_sub_distrib, this, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hli : LinearIndependent ℂ us := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have rj : ∀ l, c 0 * z2 l + c 1 * ε2 l + c 4 + c 5 * (ea l - eb l) + c 6 * (1 - eb l) = 0 := by
        intro l
        have := congrFun hc (j, l)
        simp only [hus, Fin.sum_univ_seven, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply, Pi.sub_apply, single, hjk, hjk.symm, if_true, if_false,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.tail_cons] at this
        simp [single, hjk, hjk.symm] at this
        linear_combination this
      have rk : ∀ l, c 2 * z1 l + c 3 * ε1 l + c 4 + c 5 * (ea l - eb l) + c 6 * ea l = 0 := by
        intro l
        have := congrFun hc (k, l)
        simp only [hus, Fin.sum_univ_seven, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply, Pi.sub_apply, single, hjk, hjk.symm, if_true, if_false,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.tail_cons] at this
        simp [single, hjk, hjk.symm] at this
        linear_combination this
      have E1 := rj a
      have E2 := rj b
      have E3 := rk a
      have E4 := rk b
      simp only [hea, heb, hε1, hε2, z1ab.1, z1ab.2, z2ab.1, z2ab.2, hab, hab.symm, if_true,
        if_false] at E1 E2 E3 E4
      have E5 : ∑ l, (c 0 * z2 l + c 1 * ε2 l + c 4 + c 5 * (ea l - eb l) + c 6 * (1 - eb l)) = 0 :=
        Finset.sum_eq_zero (fun l _ => rj l)
      have E6 : ∑ l, (c 2 * z1 l + c 3 * ε1 l + c 4 + c 5 * (ea l - eb l) + c 6 * ea l) = 0 :=
        Finset.sum_eq_zero (fun l _ => rk l)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsa, hsb, hs1,
        hs2, he1s, he2s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at E5 E6
      push_cast at E5 E6
      have c4 : c 4 = 0 := by
        linear_combination (5 * E6 + E5 - 9 * E1 + 6 * E2 - 15 * E4) / 12
      have c5 : c 5 = 0 := by linear_combination E6 - E1 + E2 - 3 * E4 - 2 * c4
      have c6 : c 6 = 0 := by linear_combination E1 - E2 - 2 * c5
      have c1 : c 1 = 0 := by
        have : c 1 * s = 0 := by linear_combination c4 - c5 - E2
        exact (mul_eq_zero.1 this).resolve_right hs
      have c3 : c 3 = 0 := by
        have : c 3 * t = 0 := by linear_combination c4 - c5 - E4
        exact (mul_eq_zero.1 this).resolve_right ht
      have c0 : c 0 = 0 := by
        obtain ⟨l, hl⟩ : ∃ l, z2 l ≠ 0 := by
          by_contra hcon; push_neg at hcon; exact n2 (funext hcon)
        have := rj l
        rw [c1, c4, c5, c6] at this
        have : c 0 * z2 l = 0 := by linear_combination this
        exact (mul_eq_zero.1 this).resolve_right hl
      have c2 : c 2 = 0 := by
        obtain ⟨l, hl⟩ : ∃ l, z1 l ≠ 0 := by
          by_contra hcon; push_neg at hcon; exact n1 (funext hcon)
        have := rk l
        rw [c3, c4, c5, c6] at this
        have : c 2 * z1 l = 0 := by linear_combination this
        exact (mul_eq_zero.1 this).resolve_right hl
      intro m; fin_cases m
      exacts [c0, c1, c2, c3, c4, c5, c6]

    set R := LinearMap.range (singleMap i) with hR
    have hR5 : finrank ℂ R = 5 := by
      rw [hR, LinearMap.finrank_range_of_inj (singleMap_injective i)]; simp
    have hKR : Kr L i ⊓ R = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hx, z, rfl⟩
      rw [Submodule.mem_bot]
      have h0 := (mem_Kr.1 hx).2
      have hz : z = 0 := by
        funext l; have := h0 l; simpa [singleMap_apply, single] using this
      rw [hz, map_zero]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Kr L i) R
    rw [hKR, finrank_bot, hki, hR5] at hsum
    have horth := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := dot15)
      (Submodule.span ℂ (Set.range us))
    rw [dot15_ker, inf_bot_eq, finrank_bot, finrank_span_eq_card hli] at horth
    simp only [Fintype.card_fin] at horth
    have h15 : finrank ℂ (Fin 3 × Fin 5 → ℂ) = 15 := by simp

    have kill : ∀ m, ∀ x ∈ Kr L i ⊔ R, dot15 (us m) x = 0 := by
      intro m x hx
      obtain ⟨y, hy, r, hr, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨z, rfl⟩ := hr
      have hrz : ∀ p : Fin 3, p ≠ i → ∀ u : Fin 5 → ℂ, dot15 (single p u) (singleMap i z) = 0 := by
        intro p hp u
        rw [dot15_single]
        exact Finset.sum_eq_zero (fun l _ => by simp [singleMap_apply, single, hp])
      have ey := (mem_Kr.1 hy).2
      obtain ⟨e1, -⟩ := e12_K he hij hik hjk (mem_Kr.1 hy).1 ey
      rw [map_add]
      fin_cases m
      · show dot15 (single j z2) y + dot15 (single j z2) (singleMap i z) = 0
        rw [hrz j hij.symm, dot15_single, add_zero]; exact F_z2 y hy
      · show dot15 (single j ε2) y + dot15 (single j ε2) (singleMap i z) = 0
        rw [hrz j hij.symm, dot15_single, add_zero]; exact F_e2 y hy
      · show dot15 (single k z1) y + dot15 (single k z1) (singleMap i z) = 0
        rw [hrz k hik.symm, dot15_single, add_zero]; exact F_z1 y hy
      · show dot15 (single k ε1) y + dot15 (single k ε1) (singleMap i z) = 0
        rw [hrz k hik.symm, dot15_single, add_zero]; exact F_e1 y hy
      · show dot15 (single j (fun _ => 1) + single k (fun _ => 1)) y
          + dot15 (single j (fun _ => 1) + single k (fun _ => 1)) (singleMap i z) = 0
        simp only [map_add, LinearMap.add_apply, hrz j hij.symm, hrz k hik.symm, dot15_single,
          one_mul, add_zero]
        simpa [rs] using e1
      · show dot15 (single j (ea - eb) + single k (ea - eb)) y
          + dot15 (single j (ea - eb) + single k (ea - eb)) (singleMap i z) = 0
        simp only [map_add, LinearMap.add_apply, hrz j hij.symm, hrz k hik.symm, dot15_single, add_zero,
          Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hea, heb, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        linear_combination F_S y hy
      · show dot15 (single j ((fun _ => 1) - eb) + single k ea) y
          + dot15 (single j ((fun _ => 1) - eb) + single k ea) (singleMap i z) = 0
        simp only [map_add, LinearMap.add_apply, hrz j hij.symm, hrz k hik.symm, dot15_single, add_zero,
          Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hea, heb, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have hGy : rs y j + y (k, a) - y (j, b) = 0 := hG y hy
        simp only [rs] at hGy
        linear_combination hGy
    have hle : Kr L i ⊔ R ≤ dot15.orthogonal (Submodule.span ℂ (Set.range us)) := by
      intro x hx
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro u hu
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, kill _ x hx,
        smul_eq_mul, mul_zero, Finset.sum_const_zero]
    have := Submodule.finrank_mono hle
    omega

end PEqualNP.Outside.L_gct_350.T2

namespace PEqualNP.Outside.L_gct_350.T3

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem eta_line' {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i : Fin 3} (hki : finrank ℂ (Kr L i) = 3) :
    ∃ η : Fin 5 → ℂ, ∑ l, η l = 0 ∧ (∀ v ∈ L, ∑ l, v (i, l) * η l = 0) ∧
      ∀ q : Fin 5 → ℂ, (∀ v ∈ L, ∑ l, v (i, l) * q l = 0) →
      ∑ l, q l = 0 → ∃ c : ℂ, ∀ l, q l = c * η l := by
  have hL := (hyp_iff L).2 he
  have hY := perp_one_dim L hL i
  have hU : finrank ℂ (Ur L i) = 3 := by have := rho_add_k L i; omega
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 (show finrank ℂ (dotForm.orthogonal
    (Ur L i ⊔ Submodule.span ℂ {fun _ => (1 : ℂ)})) = 1 by omega)
  refine ⟨(v : Fin 5 → ℂ), (of_mem_perp_one v.2).2, (of_mem_perp_one v.2).1, ?_⟩
  intro q hq1 hq2
  obtain ⟨c, hc⟩ := hv ⟨q, mem_perp_one hq1 hq2⟩
  refine ⟨c, fun l => ?_⟩
  have := congrArg (fun w : (dotForm.orthogonal
    (Ur L i ⊔ Submodule.span ℂ {fun _ => (1 : ℂ)})) => (w : Fin 5 → ℂ) l) hc
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this
  exact this.symm

theorem QK {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {v : Fin 3 × Fin 5 → ℂ} (hv : v ∈ Kr L i) (l : Fin 5) :
    Qf (fun m => v (j, m)) (fun m => v (k, m)) l
      = rs v j * (v (j, l) - v (k, l)) + 2 * (v (j, l) * v (k, l)) := by
  obtain ⟨e1', e2'⟩ := e12_K he hij hik hjk (mem_Kr.1 hv).1 (mem_Kr.1 hv).2
  rw [Qf_eq]
  have hB : rs v k = -rs v j := by linear_combination e1'
  rw [hB] at e2' ⊢
  linear_combination e2'

theorem fifth : ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ f, a ≠ f ∧ b ≠ f ∧ c ≠ f ∧ d ≠ f ∧ ∀ l, l = a ∨ l = b ∨ l = c ∨ l = d ∨ l = f := by
  decide

theorem sum5 {a b c d f : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbf : b ≠ f) (hcd : c ≠ d) (hcf : c ≠ f) (hdf : d ≠ f)
    (w : Fin 5 → ℂ) : ∑ l, w l = w a + w b + w c + w d + w f := by
  have hu : ({a, b, c, d, f} : Finset (Fin 5)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, haf]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbf]),
      Finset.card_insert_of_notMem (by simp [hcd, hcf]),
      Finset.card_pair hdf]
    simp
  rw [← hu, Finset.sum_insert (by simp [hab, hac, had, haf]), Finset.sum_insert (by simp [hbc, hbd, hbf]),
    Finset.sum_insert (by simp [hcd, hcf]), Finset.sum_pair hdf]
  ring

theorem HPpp {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hki : finrank ℂ (Kr L i) = 3)
    (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1)
    {z : Fin 5 → ℂ} (hz : z ∈ Sr L j) (hz0 : z ≠ 0) {z' : Fin 5 → ℂ} (hz' : z' ∈ Sr L k)
    (hz'0 : z' ≠ 0) :
    (∀ l, z l = 0 ∨ z' l = 0) ∧
    ∃ a b c d f : Fin 5, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ f ∧ c ≠ d ∧ c ≠ f ∧
      d ≠ f ∧ (∀ l, l = a ∨ l = b ∨ l = c ∨ l = d ∨ l = f) ∧
      (∀ l, l ≠ a → l ≠ b → z l = 0) ∧ (∀ l, l ≠ c → l ≠ d → z' l = 0) ∧
      ∃ η : Fin 5 → ℂ, η a ≠ 0 ∧ η b = η a ∧ η c = η a ∧ η d = η a ∧ η f = -4 * η a ∧
        (∀ v ∈ L, ∑ l, v (i, l) * η l = 0) ∧
      ∃ g ∈ Kr L i, rs g j ≠ 0 ∧ 2 * g (k, a) = -rs g j ∧ 2 * g (k, b) = -rs g j ∧
        2 * g (j, c) = rs g j ∧ 2 * g (j, d) = rs g j := by
  obtain ⟨η, hηs, hηU, hline⟩ := eta_line' he hdim hki

  obtain ⟨g, hg, hX⟩ : ∃ g ∈ Kr L i, rs g j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact notI he hdim hij hik hjk hki hsj hsk hcon
  set X := rs g j with hXdef
  have hQline : ∀ v ∈ Kr L i, ∃ c : ℂ, ∀ l,
      rs v j * (v (j, l) - v (k, l)) + 2 * (v (j, l) * v (k, l)) = c * η l := by
    intro v hv
    obtain ⟨hvL, hv0⟩ := mem_Kr.1 hv
    obtain ⟨c, hc⟩ := hline (fun l => Qf (fun m => v (j, m)) (fun m => v (k, m)) l)
      (fun t ht => T5 he hij hik hjk hvL hv0 ht) (T5_one he hij hik hjk hvL hv0)
    exact ⟨c, fun l => by rw [← QK he hij hik hjk hv l]; exact hc l⟩
  have hzK : single j z ∈ Kr L i := mem_Kr.2 ⟨hz, single_ne hij z⟩
  have hz'K : single k z' ∈ Kr L i := mem_Kr.2 ⟨hz', single_ne hik z'⟩
  have sz := Sr_sum he hz
  have sz' := Sr_sum he hz'
  have rsZ : rs (single j z) j = 0 := by simp only [rs, single_same]; exact sz
  have rsZ' : rs (single k z') j = 0 := by simp [rs, single_ne hjk]
  set x : Fin 5 → ℂ := fun l => g (j, l) with hxdef
  set y : Fin 5 → ℂ := fun l => g (k, l) with hydef

  obtain ⟨c4, h4⟩ := hQline g hg
  obtain ⟨c1, h1⟩ := hQline _ (Submodule.add_mem _ hzK hz'K)
  obtain ⟨cA, hA⟩ := hQline _ (Submodule.add_mem _ hzK hg)
  obtain ⟨cB, hB⟩ := hQline _ (Submodule.add_mem _ hz'K hg)
  have E4 : ∀ l, X * (x l - y l) + 2 * (x l * y l) = c4 * η l := h4
  have E1 : ∀ l, 2 * (z l * z' l) = c1 * η l := by
    intro l; have := h1 l
    simp only [rs_add, rsZ, rsZ', Pi.add_apply, single_same, single_ne hjk, single_ne (Ne.symm hjk), add_zero,
      zero_add, zero_mul] at this
    exact this
  have E2 : ∀ l, z l * (X + 2 * y l) = (cA - c4) * η l := by
    intro l; have := hA l
    simp only [rs_add, rsZ, Pi.add_apply, single_same, single_ne (Ne.symm hjk), zero_add] at this
    linear_combination this - E4 l
  have E3 : ∀ l, z' l * (2 * x l - X) = (cB - c4) * η l := by
    intro l; have := hB l
    simp only [rs_add, rsZ', Pi.add_apply, single_same, single_ne hjk, zero_add] at this
    linear_combination this - E4 l
  set c2 := cA - c4
  set c3 := cB - c4
  have hX2 : X * X ≠ 0 := mul_ne_zero hX hX

  have offz : ∀ l, η l = 0 → z l = 0 ∧ z' l = 0 := by
    intro l hl
    have e4 := E4 l; rw [hl, mul_zero] at e4
    have hprod : (2 * x l - X) * (X + 2 * y l) = -(X * X) := by linear_combination 2 * e4
    have h1' : X + 2 * y l ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hprod; exact hX2 (by linear_combination hprod)
    have h2' : 2 * x l - X ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; exact hX2 (by linear_combination hprod)
    have e2 := E2 l; rw [hl, mul_zero] at e2
    have e3 := E3 l; rw [hl, mul_zero] at e3
    exact ⟨(mul_eq_zero.1 e2).resolve_right h1', (mul_eq_zero.1 e3).resolve_right h2'⟩

  set D := 2 * (c1 * c4 - c2 * c3)
  have hD : ∀ l, η l * D = if η l = 0 then 0 else c1 * (X * X) := by
    intro l
    split_ifs with hl
    · rw [hl, zero_mul]
    · have key : (2 * (z l * z' l)) * ((2 * x l - X) * (X + 2 * y l))
          = 2 * ((z l * (X + 2 * y l)) * (z' l * (2 * x l - X))) := by ring
      rw [E1 l, E2 l, E3 l,
        show (2 * x l - X) * (X + 2 * y l) = 2 * (c4 * η l) - X * X by linear_combination 2 * E4 l]
        at key
      have : η l * (η l * D - c1 * (X * X)) = 0 := by linear_combination key
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hl)
  obtain ⟨l0, hl0⟩ : ∃ l, z l ≠ 0 := by by_contra h; push_neg at h; exact hz0 (funext h)
  obtain ⟨l1, hl1⟩ : ∃ l, z' l ≠ 0 := by by_contra h; push_neg at h; exact hz'0 (funext h)
  have hηl0 : η l0 ≠ 0 := fun h => hl0 (offz l0 h).1
  have hc1 : c1 = 0 := by
    have hsum : ∑ l, η l * D = 0 := by rw [← Finset.sum_mul, hηs, zero_mul]
    simp only [hD] at hsum
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : ((Finset.univ.filter (fun l => ¬ η l = 0)).card : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
      exact ⟨l0, by simp [hηl0]⟩
    have := (mul_eq_zero.1 hsum).resolve_left hcard
    exact (mul_eq_zero.1 this).resolve_right hX2

  have disj : ∀ l, z l = 0 ∨ z' l = 0 := by
    intro l; have := E1 l; rw [hc1, zero_mul] at this
    exact mul_eq_zero.1 (by linear_combination this / 2)
  have hc3 : c3 = 0 := by
    have := E3 l0
    rw [(disj l0).resolve_left hl0, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hηl0
  have hηl1 : η l1 ≠ 0 := fun h => hl1 (offz l1 h).2
  have hc2 : c2 = 0 := by
    have := E2 l1
    rw [(disj l1).resolve_right hl1, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hηl1

  have pinz : ∀ l, z l ≠ 0 → X + 2 * y l = 0 := by
    intro l hl; have := E2 l; rw [hc2, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hl
  have pinz' : ∀ l, z' l ≠ 0 → 2 * x l - X = 0 := by
    intro l hl; have := E3 l; rw [hc3, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hl
  have ηz : ∀ l, z l ≠ 0 → 2 * c4 * η l = X * X := by
    intro l hl
    have p := pinz l hl
    linear_combination -(2 : ℂ) * E4 l + (2 * x l - X) * p
  have ηz' : ∀ l, z' l ≠ 0 → 2 * c4 * η l = X * X := by
    intro l hl
    have p := pinz' l hl
    linear_combination -(2 : ℂ) * E4 l + (X + 2 * y l) * p

  obtain ⟨a, b, hab, ha, hb⟩ := two_supp z hz0 sz
  obtain ⟨c, d, hcd, hc, hd⟩ := two_supp z' hz'0 sz'
  have hac : a ≠ c := fun h => by rcases disj a with h' | h'; exact ha h'; exact hc (h ▸ h')
  have had : a ≠ d := fun h => by rcases disj a with h' | h'; exact ha h'; exact hd (h ▸ h')
  have hbc : b ≠ c := fun h => by rcases disj b with h' | h'; exact hb h'; exact hc (h ▸ h')
  have hbd : b ≠ d := fun h => by rcases disj b with h' | h'; exact hb h'; exact hd (h ▸ h')
  obtain ⟨f, haf, hbf, hcf, hdf, hcov5⟩ := fifth a b c d hab hac had hbc hbd hcd
  have ea := ηz a ha
  have eb := ηz b hb
  have ec := ηz' c hc
  have ed := ηz' d hd
  have hc4 : c4 ≠ 0 := by intro h; rw [h] at ea; exact hX2 (by linear_combination -ea)
  have hηa : η a ≠ 0 := by intro h; rw [h] at ea; exact hX2 (by linear_combination -ea)
  have hb' : η b = η a := mul_left_cancel₀ (mul_ne_zero two_ne_zero hc4) (by rw [eb, ea])
  have hc' : η c = η a := mul_left_cancel₀ (mul_ne_zero two_ne_zero hc4) (by rw [ec, ea])
  have hd' : η d = η a := mul_left_cancel₀ (mul_ne_zero two_ne_zero hc4) (by rw [ed, ea])
  have hf' : η f = -4 * η a := by
    have := sum5 hab hac had haf hbc hbd hbf hcd hcf hdf η
    rw [hηs, hb', hc', hd'] at this
    linear_combination -this
  have zf : z f = 0 := by
    by_contra h
    have e := ηz f h
    rw [hf'] at e
    apply hηa
    have : 2 * c4 * (5 * η a) = 0 := by linear_combination ea - e
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (mul_ne_zero two_ne_zero hc4)
    · linear_combination h1 / 5
  have z'f : z' f = 0 := by
    by_contra h
    have e := ηz' f h
    rw [hf'] at e
    apply hηa
    have : 2 * c4 * (5 * η a) = 0 := by linear_combination ea - e
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (mul_ne_zero two_ne_zero hc4)
    · linear_combination h1 / 5
  refine ⟨disj, a, b, c, d, f, hab, hac, had, haf, hbc, hbd, hbf, hcd, hcf, hdf, hcov5, ?_, ?_,
    η, hηa, hb', hc', hd', hf', hηU, g, hg, hX, ?_, ?_, ?_, ?_⟩
  · intro l h1 h2
    rcases hcov5 l with h | h | h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · rw [h]; exact (disj c).resolve_right hc
    · rw [h]; exact (disj d).resolve_right hd
    · rw [h]; exact zf
  · intro l h1 h2
    rcases hcov5 l with h | h | h | h | h
    · rw [h]; exact (disj a).resolve_left ha
    · rw [h]; exact (disj b).resolve_left hb
    · exact absurd h h1
    · exact absurd h h2
    · rw [h]; exact z'f
  · have := pinz a ha; linear_combination this
  · have := pinz b hb; linear_combination this
  · have := pinz' c hc; linear_combination this
  · have := pinz' d hd; linear_combination this

end PEqualNP.Outside.L_gct_350.T3

namespace PEqualNP.Outside.L_gct_350.T3

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem pair_disj {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1)
    (hki : finrank ℂ (Kr L i) = 2 ∨ finrank ℂ (Kr L i) = 3)
    {z : Fin 5 → ℂ} (hz : z ∈ Sr L j) (hz0 : z ≠ 0) {z' : Fin 5 → ℂ} (hz' : z' ∈ Sr L k)
    (hz'0 : z' ≠ 0) : ∀ l, z l = 0 ∨ z' l = 0 := by
  rcases hki with h | h
  · exact disj_rho4 he hdim hij hik hjk h hz hz'
  · exact (HPpp he hdim hij hik hjk h hsj hsk hz hz0 hz' hz'0).1

theorem closeHProw {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 1) (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1)
    (hki : finrank ℂ (Kr L i) = 3) (hkk : finrank ℂ (Kr L k) = 2 ∨ finrank ℂ (Kr L k) = 3) :
    False := by
  have ne_of : ∀ {r : Fin 3}, finrank ℂ (Sr L r) = 1 → ∃ z ∈ Sr L r, z ≠ 0 := fun h =>
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro hb; rw [hb, finrank_bot] at h; omega)
  obtain ⟨zi, hzi, hzi0⟩ := ne_of hsi
  obtain ⟨zj, hzj, hzj0⟩ := ne_of hsj
  obtain ⟨zk, hzk, hzk0⟩ := ne_of hsk
  obtain ⟨-, a, b, c, d, f, hab, hac, had, haf, hbc, hbd, hbf, hcd, hcf, hdf, hcov, hzjoff, hzkoff,
    η, hηa, hηb, hηc, hηd, hηf, hηU, -⟩ := HPpp he hdim hij hik hjk hki hsj hsk hzj hzj0 hzk hzk0

  have hdij := pair_disj he hdim (Ne.symm hik) (Ne.symm hjk) hij hsi hsj hkk hzi hzi0 hzj hzj0
  obtain ⟨-, hja, hjb⟩ := supp2 hzj0 (Sr_sum he hzj) hzjoff
  obtain ⟨-, hkc, hkd⟩ := supp2 hzk0 (Sr_sum he hzk) hzkoff
  have zia : zi a = 0 := (hdij a).resolve_right hja
  have zib : zi b = 0 := (hdij b).resolve_right hjb
  have zka := hzkoff a hac had
  have zkb := hzkoff b hbc hbd
  have zkf := hzkoff f (Ne.symm hcf) (Ne.symm hdf)
  have s5 := fun w => sum5 hab hac had haf hbc hbd hbf hcd hcf hdf w
  have hzkd : zk d = -zk c := by
    have := s5 zk
    rw [Sr_sum he hzk, zka, zkb, zkf] at this
    linear_combination -this

  have hcd' : zi d = zi c := by
    have := s5 (fun l => zi l * zk l)
    rw [Sr_perp he hik hzi hzk, zka, zkb, zkf, hzkd] at this
    have h2 : zk c * (zi c - zi d) = 0 := by linear_combination -this
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hkc)).symm
  have hf' : zi f = -2 * zi c := by
    have := s5 zi
    rw [Sr_sum he hzi, zia, zib, hcd'] at this
    linear_combination -this
  have hc0 : zi c = 0 := by
    have hU := hηU (single i zi) hzi
    simp only [single_same] at hU
    have := s5 (fun l => zi l * η l)
    rw [hU, zia, zib, hcd', hf', hηc, hηd, hηf] at this
    have h2 : zi c * (10 * η a) = 0 := by linear_combination -this
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd (by linear_combination h / 10) hηa
  apply hzi0
  funext l
  rcases hcov l with h | h | h | h | h <;> rw [h] <;> simp [zia, zib, hc0, hcd', hf']

theorem closeS112 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hki : finrank ℂ (Kr L i) = 3) (hsi : finrank ℂ (Sr L i) = 2)
    (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1) : False := by
  have ne_of : ∀ {r : Fin 3}, finrank ℂ (Sr L r) = 1 → ∃ z ∈ Sr L r, z ≠ 0 := fun h =>
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro hb; rw [hb, finrank_bot] at h; omega)
  obtain ⟨z, hz, hz0⟩ := ne_of hsj
  obtain ⟨z', hz', hz'0⟩ := ne_of hsk
  obtain ⟨-, a, b, c, d, f, hab, hac, had, haf, hbc, hbd, hbf, hcd, hcf, hdf, hcov, hzoff, hz'off,
    η, -, -, -, -, -, -, g, hg, hX, pa, pb, pc, pd⟩ :=
    HPpp he hdim hij hik hjk hki hsj hsk hz hz0 hz' hz'0
  have s5 := fun w => sum5 hab hac had haf hbc hbd hbf hcd hcf hdf w
  obtain ⟨-, hza, -⟩ := supp2 hz0 (Sr_sum he hz) hzoff
  obtain ⟨-, hz'c, -⟩ := supp2 hz'0 (Sr_sum he hz') hz'off
  have zc := hzoff c (Ne.symm hac) (Ne.symm hbc)
  have zd := hzoff d (Ne.symm had) (Ne.symm hbd)
  have zf := hzoff f (Ne.symm haf) (Ne.symm hbf)
  have z'a := hz'off a hac had
  have z'b := hz'off b hbc hbd
  have z'f := hz'off f (Ne.symm hcf) (Ne.symm hdf)
  have zab : z a + z b = 0 := by
    have := s5 z; rw [Sr_sum he hz, zc, zd, zf] at this; linear_combination -this
  have z'cd : z' c + z' d = 0 := by
    have := s5 z'; rw [Sr_sum he hz', z'a, z'b, z'f] at this; linear_combination -this

  let vs : Fin 3 → (Fin 5 → ℂ) := ![fun _ => 1, z, z']
  have hli : LinearIndependent ℂ vs := by
    rw [Fintype.linearIndependent_iff]
    intro cc hc
    have e : ∀ m, cc 0 + cc 1 * z m + cc 2 * z' m = 0 := by
      intro m
      have := congrFun hc m
      simpa [Fin.sum_univ_three, vs] using this
    have h0 : cc 0 = 0 := by have := e f; rw [zf, z'f] at this; linear_combination this
    have h1 : cc 1 = 0 := by
      have := e a; rw [h0, z'a] at this
      exact (mul_eq_zero.1 (by linear_combination this : cc 1 * z a = 0)).resolve_right hza
    have h2 : cc 2 = 0 := by
      have := e c; rw [h0, zc] at this
      exact (mul_eq_zero.1 (by linear_combination this : cc 2 * z' c = 0)).resolve_right hz'c
    intro r; fin_cases r
    · exact h0
    · exact h1
    · exact h2
  have hY := perp_finrank vs hli
  set Y := LinearMap.ker (Matrix.of vs).mulVecLin with hYdef
  have memY : ∀ w : Fin 5 → ℂ, ∑ l, w l = 0 → ∑ l, z l * w l = 0 → ∑ l, z' l * w l = 0 →
      w ∈ Y := by
    intro w h0 h1 h2
    rw [hYdef, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext r
    fin_cases r
    · simpa [Matrix.mulVec, dotProduct, vs] using h0
    · simpa [Matrix.mulVec, dotProduct, vs] using h1
    · simpa [Matrix.mulVec, dotProduct, vs] using h2
  have hSY : Sr L i ≤ Y := fun w hw =>
    memY w (Sr_sum he hw) (Sr_perp he (Ne.symm hij) hz hw) (Sr_perp he (Ne.symm hik) hz' hw)
  have hSeq : Sr L i = Y := Submodule.eq_of_le_of_finrank_eq hSY (by omega)

  let w1 : Fin 5 → ℂ := fun m => (if m = a then 1 else 0) + (if m = b then 1 else 0)
    - 2 * (if m = f then 1 else 0)
  let w2 : Fin 5 → ℂ := fun m => (if m = c then 1 else 0) + (if m = d then 1 else 0)
    - 2 * (if m = f then 1 else 0)
  have v1 : w1 a = 1 ∧ w1 b = 1 ∧ w1 c = 0 ∧ w1 d = 0 ∧ w1 f = -2 := by
    simp only [w1, hab, haf, hab.symm, hbf, hac.symm, hbc.symm, hcf, had.symm, hbd.symm, hdf,
      haf.symm, hbf.symm, if_true, if_false]; norm_num
  have v2 : w2 a = 0 ∧ w2 b = 0 ∧ w2 c = 1 ∧ w2 d = 1 ∧ w2 f = -2 := by
    simp only [w2, hac, had, haf, hbc, hbd, hbf, hcd, hcd.symm, hcf, hdf, hcf.symm, hdf.symm,
      if_true, if_false]; norm_num
  obtain ⟨v1a, v1b, v1c, v1d, v1f⟩ := v1
  obtain ⟨v2a, v2b, v2c, v2d, v2f⟩ := v2
  have hw1 : w1 ∈ Sr L i := by
    rw [hSeq]; apply memY
    · rw [s5, v1a, v1b, v1c, v1d, v1f]; norm_num
    · rw [s5, v1a, v1b, v1c, v1d, v1f, zf]; linear_combination zab
    · rw [s5, v1a, v1b, v1c, v1d, v1f, z'a, z'b, z'f]; ring
  have hw2 : w2 ∈ Sr L i := by
    rw [hSeq]; apply memY
    · rw [s5, v2a, v2b, v2c, v2d, v2f]; norm_num
    · rw [s5, v2a, v2b, v2c, v2d, v2f, zc, zd, zf]; ring
    · rw [s5, v2a, v2b, v2c, v2d, v2f, z'f]; linear_combination z'cd

  have hgL := (mem_Kr.1 hg).1
  have W1 := (SR he hij hik hjk hw1 hgL).2.1
  have W2 := (SR he hij hik hjk hw2 hgL).2.1
  rw [s5, v1a, v1b, v1c, v1d, v1f] at W1
  rw [s5, v2a, v2b, v2c, v2d, v2f] at W2
  obtain ⟨e1', e2'⟩ := e12_K he hij hik hjk hgL (mem_Kr.1 hg).2
  have S1 : rs g j = g (j, a) + g (j, b) + g (j, c) + g (j, d) + g (j, f) := s5 (fun l => g (j, l))
  have S2 : rs g k = g (k, a) + g (k, b) + g (k, c) + g (k, d) + g (k, f) := s5 (fun l => g (k, l))
  have Dt : dot g j k = g (j, a) * g (k, a) + g (j, b) * g (k, b) + g (j, c) * g (k, c)
      + g (j, d) * g (k, d) + g (j, f) * g (k, f) := s5 (fun l => g (j, l) * g (k, l))
  set X := rs g j
  have hB : rs g k = -X := by linear_combination e1'
  have hxf : g (j, f) = -(g (j, a) + g (j, b)) := by linear_combination -S1 - pc / 2 - pd / 2
  have hyf : g (k, f) = -(g (k, c) + g (k, d)) := by
    linear_combination -S2 + hB - pa / 2 - pb / 2
  have hW1 : 3 * (g (j, a) + g (j, b)) + 2 * (g (k, c) + g (k, d)) - X = 0 := by
    linear_combination W1 - pa / 2 - pb / 2 + 2 * hxf + 2 * hyf
  have hW2 : X + 2 * (g (j, a) + g (j, b)) + 3 * (g (k, c) + g (k, d)) = 0 := by
    linear_combination W2 - pc / 2 - pd / 2 + 2 * hxf + 2 * hyf
  have hP : g (j, a) + g (j, b) = X := by linear_combination (3 * hW1 - 2 * hW2) / 5
  have hR : g (k, c) + g (k, d) = -X := by linear_combination (3 * hW2 - 2 * hW1) / 5
  apply hX
  have hXX : X * X = 0 := by
    rw [hB, Dt, hxf, hyf] at e2'
    linear_combination e2' + (g (j, a) / 2) * pa + (g (j, b) / 2) * pb
      + (g (k, c) / 2) * pc + (g (k, d) / 2) * pd
      + ((g (k, c) + g (k, d)) - X / 2) * hP + (3 * X / 2) * hR
  exact mul_self_eq_zero.1 hXX

theorem closeG2 {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsi : finrank ℂ (Sr L i) = 0) (hsj : finrank ℂ (Sr L j) = 1) (hsk : finrank ℂ (Sr L k) = 1)
    (hki : finrank ℂ (Kr L i) = 3) (hkk : finrank ℂ (Kr L k) = 2) : False := by
  have ne_of : ∀ {r : Fin 3}, finrank ℂ (Sr L r) = 1 → ∃ z ∈ Sr L r, z ≠ 0 := fun h =>
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro hb; rw [hb, finrank_bot] at h; omega)
  obtain ⟨z, hz, hz0⟩ := ne_of hsj
  obtain ⟨z', hz', hz'0⟩ := ne_of hsk
  obtain ⟨-, a, b, c, d, f, hab, hac, had, haf, hbc, hbd, hbf, hcd, hcf, hdf, hcov, hzoff, hz'off,
    η, hηa, hηb, hηc, hηd, hηf, hηU, -⟩ := HPpp he hdim hij hik hjk hki hsj hsk hz hz0 hz' hz'0
  have s5 := fun w => sum5 hab hac had haf hbc hbd hbf hcd hcf hdf w
  obtain ⟨-, hza, hzb⟩ := supp2 hz0 (Sr_sum he hz) hzoff
  obtain ⟨-, hz'c, hz'd⟩ := supp2 hz'0 (Sr_sum he hz') hz'off

  have dkj := proj_dim L (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij)
  have dki := proj_dim L (Ne.symm hik) (Ne.symm hjk) hij
  obtain ⟨xi, hxi, hxi0⟩ : ∃ w ∈ (Kr L k).map (rowMap i), w ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro hb; rw [hb, finrank_bot] at dki; omega)
  obtain ⟨y, hy, rfl⟩ := hxi
  have hyi : ∃ l, y (i, l) ≠ 0 := by by_contra h; push_neg at h; exact hxi0 (funext h)
  obtain ⟨p, q, hpq, hioff, hjpq⟩ := lemmaP12 he hdim (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij) hkk
    (by omega) hy hyi
  have hQ := Q_zero_rho4 he hdim (Ne.symm hik) (Ne.symm hjk) hij hkk
  obtain ⟨hAB, -, -⟩ := lemma2n he (Ne.symm hik) (Ne.symm hjk) hij le_rfl hQ hkk.ge

  have hyi0 : (fun l => y (i, l)) ≠ 0 := hxi0
  obtain ⟨-, hxp, hxq⟩ := supp2 hyi0 (hAB y hy).1 (fun l h1 h2 => hioff y hy l h1 h2)
  have hxsum : y (i, q) = -y (i, p) := by
    have := (hAB y hy).1
    simp only [rs] at this
    rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun l _ hl => hioff y hy l hl.1 hl.2)] at this
    linear_combination this

  have hzK : single j z ∈ Kr L k := mem_Kr.2 ⟨hz, single_ne (Ne.symm hjk) z⟩
  have hzp : z p = 0 := by have := (hjpq _ hzK).1; rwa [single_same] at this
  have hzq : z q = 0 := by have := (hjpq _ hzK).2; rwa [single_same] at this

  have hηpq : η p = η q := by
    have := hηU y (mem_Kr.1 hy).1
    rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq
      (fun l _ hl => by rw [hioff y hy l hl.1 hl.2, zero_mul])] at this
    rw [hxsum] at this
    have h2 : y (i, p) * (η p - η q) = 0 := by linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hxp)

  have notab : ∀ l, z l = 0 → l ≠ a ∧ l ≠ b := fun l hl =>
    ⟨fun h => hza (h ▸ hl), fun h => hzb (h ▸ hl)⟩
  have inT : ∀ l, z l = 0 → l ≠ f → l = c ∨ l = d := by
    intro l hl hlf
    rcases hcov l with h | h | h | h | h
    · exact absurd h (notab l hl).1
    · exact absurd h (notab l hl).2
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hlf
  have ηT : ∀ l, l = c ∨ l = d → η l = η a := by
    rintro l (h | h) <;> rw [h]
    · exact hηc
    · exact hηd
  have hpf : p ≠ f := by
    intro h
    have hqf : q ≠ f := fun h' => hpq (h.trans h'.symm)
    have e := ηT q (inT q hzq hqf)
    rw [← hηpq, h, hηf] at e
    exact hηa (by linear_combination -e / 5)
  have hqf : q ≠ f := by
    intro h
    have e := ηT p (inT p hzp hpf)
    rw [hηpq, h, hηf] at e
    exact hηa (by linear_combination -e / 5)
  have hp := inT p hzp hpf
  have hq := inT q hzq hqf

  have hSR := (SR he (Ne.symm hik) (Ne.symm hjk) hij hz' (mem_Kr.1 hy).1).2.1
  rw [s5, hz'off a hac had, hz'off b hbc hbd, hz'off f (Ne.symm hcf) (Ne.symm hdf)] at hSR
  have z'cd : z' d = -z' c := by
    have := s5 z'
    rw [Sr_sum he hz', hz'off a hac had, hz'off b hbc hbd,
      hz'off f (Ne.symm hcf) (Ne.symm hdf)] at this
    linear_combination -this
  have yjp := (hjpq y hy).1
  have yjq := (hjpq y hy).2
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact hpq rfl
  · rw [yjp, yjq, hxsum, z'cd] at hSR
    have : z' p * (2 * y (i, p)) = 0 := by linear_combination hSR
    rcases mul_eq_zero.1 this with h | h
    · exact hz'c h
    · exact hxp (by linear_combination h / 2)
  · rw [yjp, yjq, hxsum, z'cd] at hSR
    have : z' q * (2 * y (i, p)) = 0 := by linear_combination -hSR
    rcases mul_eq_zero.1 this with h | h
    · exact hz'c h
    · exact hxp (by linear_combination h / 2)
  · exact hpq rfl

end PEqualNP.Outside.L_gct_350.T3

namespace PEqualNP.Outside.L_gct_350.T3

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem closePA {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hki : finrank ℂ (Kr L i) = 3) (hsi : finrank ℂ (Sr L i) = 2)
    (hsj : finrank ℂ (Sr L j) = 0) (hsk : finrank ℂ (Sr L k) = 2) : False := by
  obtain ⟨η, hηs, hηU, hline⟩ := eta_line' he hdim hki

  obtain ⟨g, hg, hX⟩ : ∃ g ∈ Kr L i, rs g j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact lemmaM3j he hdim hij hik hjk hki hsi hcon (Submodule.finrank_eq_zero.1 hsj)
  set X := rs g j with hXdef
  have hQline : ∀ v ∈ Kr L i, ∃ c : ℂ, ∀ l,
      rs v j * (v (j, l) - v (k, l)) + 2 * (v (j, l) * v (k, l)) = c * η l := by
    intro v hv
    obtain ⟨hvL, hv0⟩ := mem_Kr.1 hv
    obtain ⟨c, hc⟩ := hline (fun l => Qf (fun m => v (j, m)) (fun m => v (k, m)) l)
      (fun t ht => T5 he hij hik hjk hvL hv0 ht) (T5_one he hij hik hjk hvL hv0)
    exact ⟨c, fun l => by rw [← QK he hij hik hjk hv l]; exact hc l⟩
  obtain ⟨c4, h4⟩ := hQline g hg
  have E4 : ∀ l, X * (g (j, l) - g (k, l)) + 2 * (g (j, l) * g (k, l)) = c4 * η l := h4

  have E2 : ∀ w ∈ Sr L k, ∃ φ : ℂ, ∀ l, w l * (2 * g (j, l) - X) = φ * η l := by
    intro w hw
    have hwK : single k w ∈ Kr L i := mem_Kr.2 ⟨hw, single_ne hik w⟩
    obtain ⟨c, hc⟩ := hQline _ (Submodule.add_mem _ hwK hg)
    have rsw : rs (single k w + g) j = X := by
      rw [rs_add, hXdef]; simp [rs, single_ne hjk]
    refine ⟨c - c4, fun l => ?_⟩
    have := hc l
    rw [rsw] at this
    simp only [Pi.add_apply, single_same, single_ne hjk, zero_add] at this
    linear_combination this - E4 l
  have hX2 : X * X ≠ 0 := mul_ne_zero hX hX

  have offk : ∀ l, η l = 0 → ∀ w ∈ Sr L k, w l = 0 := by
    intro l hl w hw
    have e4 := E4 l; rw [hl, mul_zero] at e4
    have hprod : (2 * g (j, l) - X) * (X + 2 * g (k, l)) = -(X * X) := by linear_combination 2 * e4
    have h2' : 2 * g (j, l) - X ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; exact hX2 (by linear_combination hprod)
    obtain ⟨φ, hφ⟩ := E2 w hw
    have := hφ l; rw [hl, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_right h2'

  have pins : ∀ w ∈ Sr L k, ∀ l, w l * (2 * g (j, l) - X) = 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨w0, hw0, l0, hl0⟩ := hcon
    obtain ⟨φ0, hφ0⟩ := E2 w0 hw0
    have hφ0ne : φ0 ≠ 0 := by intro h; rw [hφ0 l0, h, zero_mul] at hl0; exact hl0 rfl
    have := le_one_of_mul (Sr L k) w0 (by
      intro w hw
      obtain ⟨φ, hφ⟩ := E2 w hw
      refine ⟨φ / φ0, ?_⟩
      funext l
      show w l = φ / φ0 * w0 l
      by_cases hl : η l = 0
      · rw [offk l hl w hw, offk l hl w0 hw0, mul_zero]
      · have h1 := hφ l
        have h2 := hφ0 l
        have hx : 2 * g (j, l) - X ≠ 0 := by
          intro h0; rw [h0, mul_zero] at h2
          exact mul_ne_zero hφ0ne hl h2.symm
        apply mul_right_cancel₀ hx
        rw [h1, mul_assoc, h2]
        field_simp)
    omega

  obtain ⟨w0, hw0, hw00⟩ : ∃ w ∈ Sr L k, w ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (by intro hb; rw [hb, finrank_bot] at hsk; omega)
  obtain ⟨l0, hl0⟩ : ∃ l, w0 l ≠ 0 := by by_contra h; push_neg at h; exact hw00 (funext h)
  have live : ∀ w ∈ Sr L k, ∀ l, w l ≠ 0 → 2 * c4 * η l = X * X := by
    intro w hw l hl
    have p := (mul_eq_zero.1 (pins w hw l)).resolve_left hl
    linear_combination -(2 : ℂ) * E4 l + (X + 2 * g (k, l)) * p
  have hc4 : c4 ≠ 0 := by
    intro h; have := live w0 hw0 l0 hl0; rw [h] at this; exact hX2 (by linear_combination -this)
  set cs := η l0 with hcs
  have hcs0 : cs ≠ 0 := by
    intro h; have := live w0 hw0 l0 hl0; rw [← hcs, h] at this; exact hX2 (by linear_combination -this)
  have liveη : ∀ w ∈ Sr L k, ∀ l, w l ≠ 0 → η l = cs := by
    intro w hw l hl
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hc4) ((live w hw l hl).trans (live w0 hw0 l0 hl0).symm)

  set one : Fin 5 → ℂ := fun _ => 1
  have hone : one ≠ 0 := by intro h; have := congrFun h 0; simp [one] at this
  have hnot : η ∉ Sr L k ⊔ Submodule.span ℂ {one} := by
    intro hm
    obtain ⟨w, hw, c, hc, hwc⟩ := Submodule.mem_sup.1 hm
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
    have hpt : ∀ l, η l = w l + t := fun l => by rw [← hwc]; simp [one]
    have hws := Sr_sum he hw
    by_cases hct : cs = t
    ·
      have hall : ∀ l, η l = cs := by
        intro l
        by_cases hl : w l = 0
        · rw [hpt l, hl, zero_add, hct]
        · exact liveη w hw l hl
      have h5 := hηs
      simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h5
      exact hcs0 (by simpa using h5)
    ·
      have hw' : ∀ l, w l = if w l = 0 then 0 else cs - t := by
        intro l; split_ifs with hl
        · exact hl
        · have := liveη w hw l hl; rw [hpt l] at this; linear_combination this
      have hsum : ∑ l, w l = ((Finset.univ.filter (fun l => ¬ w l = 0)).card : ℂ) * (cs - t) := by
        rw [Finset.sum_congr rfl (fun l _ => hw' l), Finset.sum_ite, Finset.sum_const_zero, zero_add,
          Finset.sum_const, nsmul_eq_mul]
      rw [hws] at hsum
      have hcard : ((Finset.univ.filter (fun l => ¬ w l = 0)).card : ℂ) = 0 :=
        (mul_eq_zero.1 hsum.symm).resolve_right (sub_ne_zero.2 hct)
      have hw0' : ∀ l, w l = 0 := by
        intro l; by_contra hl
        rw [Nat.cast_eq_zero, Finset.card_eq_zero] at hcard
        have : l ∈ Finset.univ.filter (fun l => ¬ w l = 0) := by simp [hl]
        rw [hcard] at this; exact Finset.notMem_empty _ this
      have hηt : ∀ l, η l = t := fun l => by rw [hpt l, hw0' l, zero_add]
      have h5 := hηs; simp only [hηt, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h5
      have ht0 : t = 0 := by simpa using h5
      exact hcs0 (by rw [hcs, hηt l0, ht0])

  have hnot1 : one ∉ Sr L k := by intro h; have := Sr_sum he h; simp [one] at this
  have hd1 : Sr L k ⊓ Submodule.span ℂ {one} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hone).2 hnot1)
  have hX1 := Submodule.finrank_sup_add_finrank_inf_eq (Sr L k) (Submodule.span ℂ {one})
  rw [hd1, finrank_bot, finrank_span_singleton hone, hsk] at hX1
  have hη0 : η ≠ 0 := by intro h; apply hcs0; rw [hcs, h]; rfl
  have hd2 : (Sr L k ⊔ Submodule.span ℂ {one}) ⊓ Submodule.span ℂ {η} = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hη0).2 hnot)
  have hX2' := Submodule.finrank_sup_add_finrank_inf_eq (Sr L k ⊔ Submodule.span ℂ {one})
    (Submodule.span ℂ {η})
  rw [hd2, finrank_bot, finrank_span_singleton hη0] at hX2'
  have hP := dot_perp_dim (Sr L k ⊔ Submodule.span ℂ {one} ⊔ Submodule.span ℂ {η})
  have hle : Sr L i ≤ dotForm.orthogonal (Sr L k ⊔ Submodule.span ℂ {one} ⊔ Submodule.span ℂ {η}) := by
    intro w hw
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    obtain ⟨u, hu, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
    show dotForm (u + c) w = 0
    rw [map_add, LinearMap.add_apply]
    obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.1 hc
    rw [map_smul, LinearMap.smul_apply]
    obtain ⟨u1, hu1, c1, hc1, rfl⟩ := Submodule.mem_sup.1 hu
    rw [map_add, LinearMap.add_apply]
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hc1
    rw [map_smul, LinearMap.smul_apply]
    have a1 : dotForm u1 w = 0 := Sr_perp he (Ne.symm hik) hu1 hw
    have a2 : dotForm one w = 0 := by rw [dotForm_apply]; simpa [one] using Sr_sum he hw
    have a3 : dotForm η w = 0 := by
      have := hηU (single i w) hw
      simp only [single_same] at this
      rw [dotForm_apply, ← this]; exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
    rw [a1, a2, a3, smul_zero, smul_zero, add_zero, add_zero]
  have := Submodule.finrank_mono hle
  omega

end PEqualNP.Outside.L_gct_350.T3

namespace PEqualNP.Outside.L_gct_350.T3

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main PEqualNP.Outside.L_gct_350.D35Found Finset Module

theorem C1_holds : C1Stmt := by
  intro L he hdim i j k hij hik hjk hk3 hs
  exact
  PEqualNP.Outside.L_gct_350.T1.C1 he hdim hij hik hjk hk3 hs

theorem closeM3C {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L)
    (hdim : finrank ℂ L = 6) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hki : finrank ℂ (Kr L i) = 3) (hsi : finrank ℂ (Sr L i) = 2) (hsj : finrank ℂ (Sr L j) = 0)
    (hsk : finrank ℂ (Sr L k) ≤ 1) : False :=
  closeM3 C1_holds he hdim hij hik hjk hki hsi hsj hsk

end PEqualNP.Outside.L_gct_350.T3

namespace PEqualNP.Outside.L_gct_350.D35Main350

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Found Module

def Posted350 : Prop :=
  ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ),
    (∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60) →
    Module.finrank ℂ L = 6 →
    ∀ i : Fin 3, 3 < Module.finrank ℂ
      (L ⊓ ⨅ j : Fin 5, LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 × Fin 5 => ℂ) (i, j)) :
        Submodule ℂ (Fin 3 × Fin 5 → ℂ))

theorem posted_of_no_dim6 (H : ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ), Sol L → finrank ℂ L = 6 → False) :
    Posted350 := by
  intro L hL hdim i
  exact (H L ((hyp_iff L).1 hL) hdim).elim

theorem posted_of_branches
    (Hi : ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ), Sol L → finrank ℂ L = 6 → (∃ r, Sr L r ≠ ⊥) → False)
    (Hii : ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ), Sol L → finrank ℂ L = 6 → (∀ r, Sr L r = ⊥) →
      (∀ i, finrank ℂ (Kr L i) = 3) → False) :
    Posted350 := by
  apply posted_of_no_dim6
  intro L he hdim
  rcases branch_split he hdim with h | h
  · exact Hi L he hdim h
  · by_cases hs : ∃ r, Sr L r ≠ ⊥
    · exact Hi L he hdim hs
    · push_neg at hs
      exact Hii L he hdim hs h

end PEqualNP.Outside.L_gct_350.D35Main350

namespace PEqualNP.Outside.L_gct_350.MergeNum

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in

def D (P : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (s0 s1 s2 k0 k1 k2 g : ℕ) : Prop :=
  P s0 s1 s2 k0 k1 k2 g ∨ P s0 s2 s1 k0 k2 k1 g ∨ P s1 s0 s2 k1 k0 k2 g ∨
  P s1 s2 s0 k1 k2 k0 g ∨ P s2 s0 s1 k2 k0 k1 g ∨ P s2 s1 s0 k2 k1 k0 g

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
instance instDecD (P : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ a b c d e f g, Decidable (P a b c d e f g)] (s0 s1 s2 k0 k1 k2 g : ℕ) :
    Decidable (D P s0 s1 s2 k0 k1 k2 g) :=
  inferInstanceAs (Decidable (P s0 s1 s2 k0 k1 k2 g ∨ P s0 s2 s1 k0 k2 k1 g ∨ P s1 s0 s2 k1 k0 k2 g ∨
    P s1 s2 s0 k1 k2 k0 g ∨ P s2 s0 s1 k2 k0 k1 g ∨ P s2 s1 s0 k2 k1 k0 g))

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev P3 (si sj sk ki kj kk g : ℕ) : Prop := ki = 2 ∧ kj + kk = si + g ∧ sj + sk < si
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev P4 (si sj sk ki _kj _kk _g : ℕ) : Prop := sk = 0 ∧ sj = 1 ∧ si = 2 ∧ ki = 2
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev P5 (si sj sk ki kj kk g : ℕ) : Prop :=
  ki = 2 ∧ kj = 2 ∧ si = 0 ∧ sj = 0 ∧ sk = 1 ∧ kj + kk = si + g
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev P6 (si sj sk ki kj kk g : ℕ) : Prop :=
  si = 0 ∧ sj = 1 ∧ sk = 1 ∧ kj = 2 ∧ kk = 2 ∧ ki + kk = sj + g

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T1a (si sj sk _ki kj kk _g : ℕ) : Prop := kj = 3 ∧ kk = 3 ∧ si = 0 ∧ sj ≤ 1 ∧ sk ≤ 1
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T1b (si _sj sk ki kj kk g : ℕ) : Prop := kj = 3 ∧ kk = 3 ∧ si = 0 ∧ sk ≤ 1 ∧ ki + kj = sk + g
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T1c (si sj sk ki kj kk _g : ℕ) : Prop := si = 0 ∧ sj = 1 ∧ sk = 1 ∧ ki = 2 ∧ kj = 3 ∧ kk = 2
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T1d (si sj sk _ki kj _kk _g : ℕ) : Prop := si = 0 ∧ sj = 2 ∧ sk = 2 ∧ kj = 3
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T1e (si sj sk ki kj kk g : ℕ) : Prop :=
  si = 0 ∧ sj = 1 ∧ sk = 1 ∧ kj = 3 ∧ kk = 2 ∧ ki + kj = sk + g
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T1f (si sj sk _ki kj kk _g : ℕ) : Prop := si = 1 ∧ sj = 2 ∧ sk = 2 ∧ kj = 3 ∧ kk = 3

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T2a (_si sj sk _ki kj kk _g : ℕ) : Prop := sj = 2 ∧ sk = 2 ∧ kj = 2 ∧ kk = 2
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T2b (si sj sk _ki kj kk _g : ℕ) : Prop := 1 ≤ si ∧ 1 ≤ sj ∧ sk = 2 ∧ kj = 3 ∧ kk = 2
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T2c (si sj sk ki kj kk _g : ℕ) : Prop := si = 0 ∧ sj = 1 ∧ sk = 1 ∧ ki = 2 ∧ kj = 4 ∧ kk = 2
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T2e (si sj sk ki kj kk g : ℕ) : Prop :=
  si = 0 ∧ sj = 0 ∧ sk = 1 ∧ ki = 2 ∧ kj = 2 ∧ kk = 3 ∧ g = 6
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T2f (si sj sk ki kj kk _g : ℕ) : Prop := si = 0 ∧ sj = 1 ∧ sk = 1 ∧ ki = 2 ∧ kj = 2 ∧ kk = 2
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T2g (si sj sk ki kj kk _g : ℕ) : Prop := si = 0 ∧ sj = 1 ∧ sk = 1 ∧ ki = 4 ∧ kj = 2 ∧ kk = 2
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T2h (si sj sk ki kj kk _g : ℕ) : Prop := 1 ≤ si ∧ sj = 1 ∧ sk = 1 ∧ ki = 4 ∧ kj = 2 ∧ kk = 2

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T3a (si sj sk ki kj kk _g : ℕ) : Prop := si = 2 ∧ sj = 1 ∧ sk = 1 ∧ ki = 2 ∧ kj = 4 ∧ kk = 4
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T3b (si sj sk ki kj kk g : ℕ) : Prop := ki = 3 ∧ sj = 1 ∧ sk = 1 ∧ kk = 2 ∧ kj + kk = si + g
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T3c (si sj sk ki _kj _kk _g : ℕ) : Prop := ki = 3 ∧ si = 2 ∧ sj = 0 ∧ sk ≤ 1
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T3d (si sj sk ki _kj kk _g : ℕ) : Prop := si = 1 ∧ sj = 1 ∧ sk = 1 ∧ ki = 3 ∧ (kk = 2 ∨ kk = 3)
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T3e (si sj sk ki _kj _kk _g : ℕ) : Prop := ki = 3 ∧ si = 2 ∧ sj = 1 ∧ sk = 1
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T3f (si sj sk ki _kj kk _g : ℕ) : Prop := si = 0 ∧ sj = 1 ∧ sk = 1 ∧ ki = 3 ∧ kk = 2
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev T3g (si sj sk ki _kj _kk _g : ℕ) : Prop := ki = 3 ∧ si = 2 ∧ sj = 0 ∧ sk = 2

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in

def NC1 (s0 s1 s2 k0 k1 k2 g : ℕ) : Prop :=
  ((s0 = 2 ∧ k0 = 4) ∨ (s1 = 2 ∧ k1 = 4) ∨ (s2 = 2 ∧ k2 = 4)) ∨
  (k0 = 2 ∧ k1 = 2 ∧ k2 = 2 ∧ 1 ≤ s0 ∧ 1 ≤ s1 ∧ 1 ≤ s2) ∨
  D P3 s0 s1 s2 k0 k1 k2 g ∨ D P4 s0 s1 s2 k0 k1 k2 g ∨ D P5 s0 s1 s2 k0 k1 k2 g ∨
  D P6 s0 s1 s2 k0 k1 k2 g

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
instance (s0 s1 s2 k0 k1 k2 g : ℕ) : Decidable (NC1 s0 s1 s2 k0 k1 k2 g) := by
  delta NC1; infer_instance

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
def NC2 (s0 s1 s2 k0 k1 k2 g : ℕ) : Prop :=
  D T1a s0 s1 s2 k0 k1 k2 g ∨ D T1b s0 s1 s2 k0 k1 k2 g ∨ D T1c s0 s1 s2 k0 k1 k2 g ∨
  D T1d s0 s1 s2 k0 k1 k2 g ∨ D T1e s0 s1 s2 k0 k1 k2 g ∨ D T1f s0 s1 s2 k0 k1 k2 g

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
instance (s0 s1 s2 k0 k1 k2 g : ℕ) : Decidable (NC2 s0 s1 s2 k0 k1 k2 g) := by
  delta NC2; infer_instance

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
def NC3 (s0 s1 s2 k0 k1 k2 g : ℕ) : Prop :=
  D T2a s0 s1 s2 k0 k1 k2 g ∨ D T2b s0 s1 s2 k0 k1 k2 g ∨ D T2c s0 s1 s2 k0 k1 k2 g ∨
  D T2e s0 s1 s2 k0 k1 k2 g ∨ D T2f s0 s1 s2 k0 k1 k2 g ∨ D T2g s0 s1 s2 k0 k1 k2 g ∨
  D T2h s0 s1 s2 k0 k1 k2 g

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
instance (s0 s1 s2 k0 k1 k2 g : ℕ) : Decidable (NC3 s0 s1 s2 k0 k1 k2 g) := by
  delta NC3; infer_instance

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
def NC4 (s0 s1 s2 k0 k1 k2 g : ℕ) : Prop :=
  D T3a s0 s1 s2 k0 k1 k2 g ∨ D T3b s0 s1 s2 k0 k1 k2 g ∨ D T3c s0 s1 s2 k0 k1 k2 g ∨
  D T3d s0 s1 s2 k0 k1 k2 g ∨ D T3e s0 s1 s2 k0 k1 k2 g ∨ D T3f s0 s1 s2 k0 k1 k2 g ∨
  D T3g s0 s1 s2 k0 k1 k2 g

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
instance (s0 s1 s2 k0 k1 k2 g : ℕ) : Decidable (NC4 s0 s1 s2 k0 k1 k2 g) := by
  delta NC4; infer_instance

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
abbrev NClosed (s0 s1 s2 k0 k1 k2 g : ℕ) : Prop :=
  NC1 s0 s1 s2 k0 k1 k2 g ∨ NC2 s0 s1 s2 k0 k1 k2 g ∨ NC3 s0 s1 s2 k0 k1 k2 g ∨
  NC4 s0 s1 s2 k0 k1 k2 g

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in

abbrev NOk (s0 s1 s2 k0 k1 k2 g : ℕ) : Prop :=
  2 ≤ k0 ∧ 2 ≤ k1 ∧ 2 ≤ k2 ∧ ¬ (k0 = 4 ∧ k1 = 4 ∧ k2 = 4) ∧
  (k0 = 2 → 1 ≤ s1 + s2) ∧ (k1 = 2 → 1 ≤ s0 + s2) ∧ (k2 = 2 → 1 ≤ s0 + s1) ∧
  s0 + s1 + s2 + g ≤ k0 + k1 + k2 ∧
  k1 + k2 ≤ s0 + g ∧ k0 + k2 ≤ s1 + g ∧ k0 + k1 ≤ s2 + g

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in

def gaps : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range 3).flatMap fun s0 => (List.range 3).flatMap fun s1 => (List.range 3).flatMap fun s2 =>
  (List.range 5).flatMap fun k0 => (List.range 5).flatMap fun k1 => (List.range 5).flatMap fun k2 =>
  (List.range 7).filterMap fun g =>
    if decide (NOk s0 s1 s2 k0 k1 k2 g) && !decide (NClosed s0 s1 s2 k0 k1 k2 g) then
      some (s0, s1, s2, k0, k1, k2, g) else none

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in

theorem gaps_nil : gaps = [] := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in

theorem num_cover {s0 s1 s2 k0 k1 k2 g : ℕ} (hs0 : s0 < 3) (hs1 : s1 < 3) (hs2 : s2 < 3)
    (hk0 : k0 < 5) (hk1 : k1 < 5) (hk2 : k2 < 5) (hg : g < 7) (hok : NOk s0 s1 s2 k0 k1 k2 g) :
    NClosed s0 s1 s2 k0 k1 k2 g := by
  by_contra hn
  have hmem : (s0, s1, s2, k0, k1, k2, g) ∈ gaps := by
    refine List.mem_flatMap.2 ⟨s0, List.mem_range.2 hs0, ?_⟩
    refine List.mem_flatMap.2 ⟨s1, List.mem_range.2 hs1, ?_⟩
    refine List.mem_flatMap.2 ⟨s2, List.mem_range.2 hs2, ?_⟩
    refine List.mem_flatMap.2 ⟨k0, List.mem_range.2 hk0, ?_⟩
    refine List.mem_flatMap.2 ⟨k1, List.mem_range.2 hk1, ?_⟩
    refine List.mem_flatMap.2 ⟨k2, List.mem_range.2 hk2, ?_⟩
    refine List.mem_filterMap.2 ⟨g, List.mem_range.2 hg, ?_⟩
    have hc : (decide (NOk s0 s1 s2 k0 k1 k2 g) && !decide (NClosed s0 s1 s2 k0 k1 k2 g)) = true := by
      simp only [decide_eq_true hok, decide_eq_false hn, Bool.not_false, Bool.and_self]
    rw [if_pos hc]
  rw [gaps_nil] at hmem
  exact List.not_mem_nil hmem

end PEqualNP.Outside.L_gct_350.MergeNum

namespace PEqualNP.Outside.L_gct_350.D35Found

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Case444
  PEqualNP.Outside.L_gct_350.D35Main Finset Module

theorem dim_Ki_inf (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    finrank ℂ (Kr L i ⊓ (Kr L j ⊔ Kr L k) : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) + finrank ℂ (Sr L i)
      + sig L = finrank ℂ (Kr L i) + finrank ℂ (Kr L j) + finrank ℂ (Kr L k) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Kr L j) (Kr L k)
  rw [finrank_KK hij hik hjk] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Kr L i) (Kr L j ⊔ Kr L k)
  rw [sig_eq hij hik hjk] at h2
  omega

theorem le_sup_of_b0 (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hb : finrank ℂ (Kr L j) + finrank ℂ (Kr L k) = finrank ℂ (Sr L i) + sig L) :
    Kr L i ≤ Kr L j ⊔ Kr L k := by
  have h := dim_Ki_inf L hij hik hjk
  have heq : (Kr L i ⊓ (Kr L j ⊔ Kr L k) : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) = Kr L i :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  rw [← heq]; exact inf_le_right

def Closed (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)) : Prop :=

  (∃ i, finrank ℂ (Sr L i) = 2 ∧ finrank ℂ (Kr L i) = 4) ∨
  (∀ i, finrank ℂ (Kr L i) = 2 ∧ Sr L i ≠ ⊥) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Kr L i) = 2 ∧
    Kr L i ≤ Kr L j ⊔ Kr L k ∧ finrank ℂ (Sr L j) + finrank ℂ (Sr L k) < finrank ℂ (Sr L i)) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Sr L k) = 0 ∧ finrank ℂ (Sr L j) = 1 ∧
    finrank ℂ (Sr L i) = 2 ∧ finrank ℂ (Kr L i) = 2) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Kr L i) = 2 ∧ finrank ℂ (Kr L j) = 2 ∧
    finrank ℂ (Sr L i) = 0 ∧ finrank ℂ (Sr L j) = 0 ∧ finrank ℂ (Sr L k) = 1 ∧
    Kr L i ≤ Kr L j ⊔ Kr L k) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Sr L i) = 0 ∧ finrank ℂ (Sr L j) = 1 ∧
    finrank ℂ (Sr L k) = 1 ∧ finrank ℂ (Kr L j) = 2 ∧ finrank ℂ (Kr L k) = 2 ∧
    Kr L j ≤ Kr L i ⊔ Kr L k) ∨

  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Kr L j) = 3 ∧ finrank ℂ (Kr L k) = 3 ∧
    finrank ℂ (Sr L i) = 0 ∧ finrank ℂ (Sr L j) ≤ 1 ∧ finrank ℂ (Sr L k) ≤ 1) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Kr L j) = 3 ∧ finrank ℂ (Kr L k) = 3 ∧
    finrank ℂ (Sr L i) = 0 ∧ finrank ℂ (Sr L k) ≤ 1 ∧ Kr L k ≤ Kr L i ⊔ Kr L j) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Sr L i) = 0 ∧ finrank ℂ (Sr L j) = 1 ∧
    finrank ℂ (Sr L k) = 1 ∧ finrank ℂ (Kr L i) = 2 ∧ finrank ℂ (Kr L j) = 3 ∧
    finrank ℂ (Kr L k) = 2) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Sr L i) = 0 ∧ finrank ℂ (Sr L j) = 2 ∧
    finrank ℂ (Sr L k) = 2 ∧ finrank ℂ (Kr L j) = 3) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Sr L i) = 0 ∧ finrank ℂ (Sr L j) = 1 ∧
    finrank ℂ (Sr L k) = 1 ∧ finrank ℂ (Kr L j) = 3 ∧ finrank ℂ (Kr L k) = 2 ∧
    Kr L k ≤ Kr L i ⊔ Kr L j) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Sr L i) = 1 ∧ finrank ℂ (Sr L j) = 2 ∧
    finrank ℂ (Sr L k) = 2 ∧ finrank ℂ (Kr L j) = 3 ∧ finrank ℂ (Kr L k) = 3) ∨

  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Sr L j) = 2 ∧ finrank ℂ (Sr L k) = 2 ∧
    finrank ℂ (Kr L j) = 2 ∧ finrank ℂ (Kr L k) = 2) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Sr L i ≠ ⊥ ∧ Sr L j ≠ ⊥ ∧ finrank ℂ (Sr L k) = 2 ∧
    finrank ℂ (Kr L j) = 3 ∧ finrank ℂ (Kr L k) = 2) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Sr L i) = 0 ∧ finrank ℂ (Sr L j) = 1 ∧
    finrank ℂ (Sr L k) = 1 ∧ finrank ℂ (Kr L i) = 2 ∧ finrank ℂ (Kr L j) = 4 ∧ finrank ℂ (Kr L k) = 2) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Sr L i) = 0 ∧ finrank ℂ (Sr L j) = 0 ∧
    finrank ℂ (Sr L k) = 1 ∧ finrank ℂ (Kr L i) = 2 ∧ finrank ℂ (Kr L j) = 2 ∧ finrank ℂ (Kr L k) = 3 ∧
    sig L = 6) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Sr L i) = 0 ∧ finrank ℂ (Sr L j) = 1 ∧
    finrank ℂ (Sr L k) = 1 ∧ finrank ℂ (Kr L i) = 2 ∧ finrank ℂ (Kr L j) = 2 ∧ finrank ℂ (Kr L k) = 2) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Sr L i) = 0 ∧ finrank ℂ (Sr L j) = 1 ∧
    finrank ℂ (Sr L k) = 1 ∧ finrank ℂ (Kr L i) = 4 ∧ finrank ℂ (Kr L j) = 2 ∧ finrank ℂ (Kr L k) = 2) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Sr L i ≠ ⊥ ∧ finrank ℂ (Sr L j) = 1 ∧
    finrank ℂ (Sr L k) = 1 ∧ finrank ℂ (Kr L i) = 4 ∧ finrank ℂ (Kr L j) = 2 ∧ finrank ℂ (Kr L k) = 2) ∨

  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Sr L i) = 2 ∧ finrank ℂ (Sr L j) = 1 ∧
    finrank ℂ (Sr L k) = 1 ∧ finrank ℂ (Kr L i) = 2 ∧ finrank ℂ (Kr L j) = 4 ∧
    finrank ℂ (Kr L k) = 4) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Kr L i) = 3 ∧ finrank ℂ (Sr L j) = 1 ∧
    finrank ℂ (Sr L k) = 1 ∧ finrank ℂ (Kr L k) = 2 ∧ Kr L i ≤ Kr L j ⊔ Kr L k) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Kr L i) = 3 ∧ finrank ℂ (Sr L i) = 2 ∧
    finrank ℂ (Sr L j) = 0 ∧ finrank ℂ (Sr L k) ≤ 1) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Sr L i) = 1 ∧ finrank ℂ (Sr L j) = 1 ∧
    finrank ℂ (Sr L k) = 1 ∧ finrank ℂ (Kr L i) = 3 ∧
    (finrank ℂ (Kr L k) = 2 ∨ finrank ℂ (Kr L k) = 3)) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Kr L i) = 3 ∧ finrank ℂ (Sr L i) = 2 ∧
    finrank ℂ (Sr L j) = 1 ∧ finrank ℂ (Sr L k) = 1) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Sr L i) = 0 ∧ finrank ℂ (Sr L j) = 1 ∧
    finrank ℂ (Sr L k) = 1 ∧ finrank ℂ (Kr L i) = 3 ∧ finrank ℂ (Kr L k) = 2) ∨
  (∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ finrank ℂ (Kr L i) = 3 ∧ finrank ℂ (Sr L i) = 2 ∧
    finrank ℂ (Sr L j) = 0 ∧ finrank ℂ (Sr L k) = 2)

theorem not_closed {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6) :
    ¬ Closed L := by
  rintro (⟨i, h⟩ | h | ⟨i, j, k, hij, hik, hjk, hk, hle, hlt⟩ | ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4⟩ |
    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5, h6⟩ |
    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5, h6⟩ |

    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5⟩ | ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5⟩ |
    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5, h6⟩ | ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4⟩ |
    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5, h6⟩ | ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5⟩ |

    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4⟩ | ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5⟩ |
    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5, h6⟩ |
    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5, h6⟩ |
    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5, h6⟩ |
    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5, h6⟩ |

    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5, h6⟩ | ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5⟩ |
    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4⟩ | ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5⟩ |
    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4⟩ | ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4, h5⟩ |
    ⟨i, j, k, hij, hik, hjk, h1, h2, h3, h4⟩)
  · exact no_s2_k4 he hdim i h
  · exact corD he hdim (fun i => (h i).1) (fun i => (h i).2)
  · have := lemmaPB he hdim hij hik hjk hk hle; omega
  · exact closeHAND3_1 he hdim hij hik hjk h1 h2 h3 h4
  · exact closeG3 he hdim hij hik hjk h1 h2 h3 h4 h5 h6
  · exact closeF9 he hdim hij hik hjk h1 h2 h3 h4 h5 h6

  · exact T1.no_zr he hdim hij hik hjk h1 h2 h3 h4 h5
  · exact T1.no_zr_b0 he hdim hij hik hjk h1 h2 h3 h4 h5
  · exact T1.no_b120 he hdim hij hik hjk h1 h2 h3 h4 h5 h6
  · exact T1.no_s022 he hdim hij hik hjk h1 h2 h3 h4
  · exact T1.no_b011c1 he hdim hij hik hjk h1 h2 h3 h4 h5 h6
  · exact T1.no_s122 he hdim hij hik hjk h1 h2 h3 h4 h5

  · exact T2.no_s022_d2 he hdim hij hik hjk h1 h2 h3 h4
  · exact T2.no_s112E he hdim hij hik hjk h1 h2 h3 h4 h5
  · exact T2.no_s011_b130 he hdim hij hik hjk h1 h2 h3 h4 h5 h6
  · exact T2.no_s001_b311' he hdim hij hik hjk h1 h2 h3 h4 h5 h6 h7
  · exact T2.no_s011_b110_d2 he hdim hij hik hjk h1 h2 h3 h4 h5 h6
  · exact T2.no_s011_b112 he hdim hij hik hjk h1 h2 h3 h4 h5 h6
  · exact T2.no_s111_b002_d1 he hdim hij hik hjk h1 h2 h3 h4 h5 h6

  · exact T3.closeB011 he hdim hij hik hjk h1 h2 h3 h4 h5 h6
  · exact T3.closeHPI he hdim hij hik hjk h1 h2 h3 h4 h5
  · exact T3.closeM3C he hdim hij hik hjk h1 h2 h3 h4
  · exact T3.closeHProw he hdim hij hik hjk h1 h2 h3 h4 h5
  · exact T3.closeS112 he hdim hij hik hjk h1 h2 h3 h4
  · exact T3.closeG2 he hdim hij hik hjk h1 h2 h3 h4 h5
  · exact T3.closePA he hdim hij hik hjk h1 h2 h3 h4

open PEqualNP.Outside.L_gct_350.MergeNum in

theorem exD {P : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {Q : Fin 3 → Fin 3 → Fin 3 → Prop}
    (s kr : Fin 3 → ℕ) {g : ℕ}
    (hPQ : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      P (s i) (s j) (s k) (kr i) (kr j) (kr k) g → Q i j k)
    (h : D P (s 0) (s 1) (s 2) (kr 0) (kr 1) (kr 2) g) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Q i j k := by
  rcases h with h | h | h | h | h | h
  · exact ⟨0, 1, 2, by decide, by decide, by decide, hPQ 0 1 2 (by decide) (by decide) (by decide) h⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, hPQ 0 2 1 (by decide) (by decide) (by decide) h⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, hPQ 1 0 2 (by decide) (by decide) (by decide) h⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, hPQ 1 2 0 (by decide) (by decide) (by decide) h⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, hPQ 2 0 1 (by decide) (by decide) (by decide) h⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, hPQ 2 1 0 (by decide) (by decide) (by decide) h⟩

theorem Sr_ne_bot_of_one_le {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} {i : Fin 3}
    (h : 1 ≤ finrank ℂ (Sr L i)) : Sr L i ≠ ⊥ := by
  intro h0
  rw [h0, finrank_bot] at h
  omega

open PEqualNP.Outside.L_gct_350.MergeNum in

theorem closed_of_num (L : Submodule ℂ (Fin 3 × Fin 5 → ℂ))
    (hN : NClosed (finrank ℂ (Sr L 0)) (finrank ℂ (Sr L 1)) (finrank ℂ (Sr L 2))
      (finrank ℂ (Kr L 0)) (finrank ℂ (Kr L 1)) (finrank ℂ (Kr L 2)) (sig L)) : Closed L := by
  have E := fun {P : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {Q : Fin 3 → Fin 3 → Fin 3 → Prop} =>
    @exD P Q (fun r => finrank ℂ (Sr L r)) (fun r => finrank ℂ (Kr L r)) (sig L)
  unfold Closed
  rcases hN with ((h | h | h | h | h | h) | (h | h | h | h | h | h) | (h | h | h | h | h | h | h) |
    (h | h | h | h | h | h | h))

  · left
    rcases h with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · right; left
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    intro r
    fin_cases r
    · exact ⟨h0, Sr_ne_bot_of_one_le h3⟩
    · exact ⟨h1, Sr_ne_bot_of_one_le h4⟩
    · exact ⟨h2, Sr_ne_bot_of_one_le h5⟩
  · iterate 2 right
    left
    exact E (fun i j k hij hik hjk ⟨h1, h2, h3⟩ => ⟨h1, le_sup_of_b0 L hij hik hjk h2, h3⟩) h
  · iterate 3 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h
  · iterate 4 right
    left
    exact E (fun i j k hij hik hjk ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h1, h2, h3, h4, h5, le_sup_of_b0 L hij hik hjk h6⟩) h
  · iterate 5 right
    left
    exact E (fun i j k hij hik hjk ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h1, h2, h3, h4, h5, le_sup_of_b0 L hij.symm hjk hik h6⟩) h

  · iterate 6 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h
  · iterate 7 right
    left
    exact E (fun i j k hij hik hjk ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨h1, h2, h3, h4, le_sup_of_b0 L hik.symm hjk.symm hij h5⟩) h
  · iterate 8 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h
  · iterate 9 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h
  · iterate 10 right
    left
    exact E (fun i j k hij hik hjk ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h1, h2, h3, h4, h5, le_sup_of_b0 L hik.symm hjk.symm hij h6⟩) h
  · iterate 11 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h

  · iterate 12 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h
  · iterate 13 right
    left
    exact E (fun _ _ _ _ _ _ ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨Sr_ne_bot_of_one_le h1, Sr_ne_bot_of_one_le h2, h3, h4, h5⟩) h
  · iterate 14 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h
  · iterate 15 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h
  · iterate 16 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h
  · iterate 17 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h
  · iterate 18 right
    left
    exact E (fun _ _ _ _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨Sr_ne_bot_of_one_le h1, h2, h3, h4, h5, h6⟩) h

  · iterate 19 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h
  · iterate 20 right
    left
    exact E (fun i j k hij hik hjk ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨h1, h2, h3, h4, le_sup_of_b0 L hij hik hjk h5⟩) h
  · iterate 21 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h
  · iterate 22 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h
  · iterate 23 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h
  · iterate 24 right
    left
    exact E (fun _ _ _ _ _ _ h => h) h
  · iterate 25 right
    exact E (fun _ _ _ _ _ _ h => h) h

theorem all_closed {L : Submodule ℂ (Fin 3 × Fin 5 → ℂ)} (he : Sol L) (hdim : finrank ℂ L = 6) :
    Closed L := by
  obtain ⟨hs, hk, hk4, hk2, hsig, hp⟩ := profile_full he hdim
  apply closed_of_num
  have h4 : ¬ (finrank ℂ (Kr L 0) = 4 ∧ finrank ℂ (Kr L 1) = 4 ∧ finrank ℂ (Kr L 2) = 4) := by
    rintro ⟨h0, h1, h2⟩
    apply hk4
    intro r
    fin_cases r
    · exact h0
    · exact h1
    · exact h2
  have p0 := hp 0 1 2 (by decide) (by decide) (by decide)
  have p1 := hp 1 0 2 (by decide) (by decide) (by decide)
  have p2 := hp 2 0 1 (by decide) (by decide) (by decide)
  refine MergeNum.num_cover (by have := hs 0; omega) (by have := hs 1; omega) (by have := hs 2; omega)
    (by have := (hk 0).2; omega) (by have := (hk 1).2; omega) (by have := (hk 2).2; omega)
    (by omega) ⟨(hk 0).1, (hk 1).1, (hk 2).1, h4,
      hk2 0 1 2 (by decide) (by decide) (by decide), hk2 1 0 2 (by decide) (by decide) (by decide),
      hk2 2 0 1 (by decide) (by decide) (by decide), by omega, p0.2, p1.2, p2.2⟩

end PEqualNP.Outside.L_gct_350.D35Found

namespace PEqualNP.Outside.L_gct_350.D35Main350

open PEqualNP.Outside.L_gct_350.D35Reduction PEqualNP.Outside.L_gct_350.D35Found Module

theorem posted_of_open
    (H : ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ), Sol L → finrank ℂ L = 6 → ¬ Closed L → False) :
    Posted350 := by
  apply posted_of_no_dim6
  intro L he hdim
  exact H L he hdim (not_closed he hdim)

theorem posted350 : Posted350 :=
  posted_of_open (fun _ he hdim hn => hn (all_closed he hdim))

end PEqualNP.Outside.L_gct_350.D35Main350

theorem PEqualNP.Outside.L_gct_350 :
  ∀ L : Submodule ℂ (Fin 3 × Fin 5 → ℂ),
  (∀ t ∈ L, (∑ f : Fin 3 ↪ Fin 5, ∏ i, (1 + t (i, f i))) = 60) →
  Module.finrank ℂ L = 6 →
  ∀ i : Fin 3, 3 < Module.finrank ℂ
    (L ⊓ ⨅ j : Fin 5, LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 × Fin 5 => ℂ) (i, j)) :
      Submodule ℂ (Fin 3 × Fin 5 → ℂ)) :=
  PEqualNP.Outside.L_gct_350.D35Main350.posted350

