import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_4123
open PEqualNP.MetaComplexity
noncomputable section

end
noncomputable section
open Classical

variable {n s : ℕ}

def vec (A : Fin s → Prop) (lab : Fin s → Fin n) (h : Fin n) : Fin s → ℚ :=
  fun i => if A i ∧ lab i = h then 1 else 0

def fn (B : Fin s → Prop) (lab : Fin s → Fin n) (h : Fin n) : (Fin s → ℚ) →ₗ[ℚ] ℚ :=
  ∑ i, (if B i ∧ lab i = h then (1 : ℚ) else 0) • LinearMap.proj i

theorem fn_vec (A B : Fin s → Prop) (lab : Fin s → Fin n) (h h' : Fin n) (i0 : Fin s)
    (h0 : A i0 ∧ B i0) (hu : ∀ i, A i → B i → i = i0) :
    fn B lab h' (vec A lab h) = if lab i0 = h ∧ lab i0 = h' then 1 else 0 := by
  have e : fn B lab h' (vec A lab h) =
      ∑ i, (if B i ∧ lab i = h' then (1 : ℚ) else 0) * vec A lab h i := by
    simp only [fn, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  rw [e, Finset.sum_eq_single i0]
  · simp only [vec, h0.1, h0.2, true_and]
    by_cases h1 : lab i0 = h <;> by_cases h2 : lab i0 = h' <;> simp [h1, h2]
  · intro i _ hi
    by_cases hA : A i
    · have hB : ¬ B i := fun hB => hi (hu i hA hB)
      simp [hB]
    · simp [vec, hA]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem core {E : Type} [Fintype E] (hd tl : E → Fin n) (hne : ∀ e, hd e ≠ tl e)
    (A : E → Fin s → Prop) (V : Fin n → Fin s → Prop) (B : E → Fin s → Prop)
    (lab : Fin s → Fin n)
    (hV : ∀ e w, (w = hd e ∨ w = tl e) → ∃ i0, (A e i0 ∧ V w i0) ∧
      (∀ i, A e i → V w i → i = i0) ∧ lab i0 = w)
    (hS : ∀ e, ∃ i0, (A e i0 ∧ B e i0) ∧ (∀ i, A e i → B e i → i = i0) ∧ lab i0 = hd e)
    (hB : ∀ e e' u, e ≠ e' → (u = hd e ∨ u = tl e) → (u = tl e') → ∃ i0, (A e i0 ∧ B e' i0) ∧
      (∀ i, A e i → B e' i → i = i0) ∧ lab i0 = u) :
    Fintype.card E + (Finset.univ.image hd).card ≤ s := by
  have hf : ∀ u : (Finset.univ.image hd : Finset (Fin n)), ∃ e, hd e = u.1 := fun u => by
    obtain ⟨e, _, he⟩ := Finset.mem_image.1 u.2
    exact ⟨e, he⟩
  choose f hf using hf
  let w : E ⊕ (Finset.univ.image hd : Finset (Fin n)) → (Fin s → ℚ) :=
    Sum.elim (fun e => vec (A e) lab (tl e)) (fun u => vec (A (f u)) lab u.1)
  have pV : ∀ e h w', (h = hd e ∨ h = tl e) →
      fn (V w') lab w' (vec (A e) lab h) = if h = w' then 1 else 0 := by
    intro e h w' hh
    by_cases hw : h = w'
    · subst hw
      obtain ⟨i0, h1, h2, h3⟩ := hV e h hh
      rw [fn_vec _ _ _ _ _ i0 h1 h2]
      simp [h3]
    · rw [if_neg hw]
      simp only [fn, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, vec,
        smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : lab i = h
      · have : ¬ lab i = w' := fun h2 => hw (h1.symm.trans h2)
        simp [this]
      · simp [h1]
  have pB : ∀ e h e0, (h = hd e ∨ h = tl e) → fn (B e0) lab (tl e0) (vec (A e) lab h) =
      if h = tl e0 ∧ e ≠ e0 then 1 else 0 := by
    intro e h e0 hh
    by_cases hw : h = tl e0
    · by_cases he : e = e0
      · subst he
        obtain ⟨i0, h1, h2, h3⟩ := hS e
        rw [fn_vec _ _ _ _ _ i0 h1 h2, h3]
        simp [hne e]
      · obtain ⟨i0, h1, h2, h3⟩ := hB e e0 h he hh hw
        rw [fn_vec _ _ _ _ _ i0 h1 h2, h3]
        simp [hw, he]
    · rw [if_neg (fun h => hw h.1)]
      simp only [fn, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, vec,
        smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : lab i = h
      · have : ¬ lab i = tl e0 := fun h2 => hw (h1.symm.trans h2)
        simp [this]
      · simp [h1]
  have hli : LinearIndependent ℚ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    have hE : ∀ e0, g (Sum.inl e0) = 0 := by
      intro e0
      have h := congrArg (fun v => fn (V (tl e0)) lab (tl e0) v - fn (B e0) lab (tl e0) v) hg
      simp only [map_add, map_sum, map_smul, map_zero, sub_zero, w, Sum.elim_inl, Sum.elim_inr,
        smul_eq_mul] at h
      have r1 : ∀ e, fn (V (tl e0)) lab (tl e0) (vec (A e) lab (tl e)) =
          if tl e = tl e0 then 1 else 0 := fun e => pV e _ _ (Or.inr rfl)
      have r2 : ∀ e, fn (B e0) lab (tl e0) (vec (A e) lab (tl e)) =
          if tl e = tl e0 ∧ e ≠ e0 then 1 else 0 := fun e => pB e _ _ (Or.inr rfl)
      have r3 : ∀ u, fn (V (tl e0)) lab (tl e0) (vec (A (f u)) lab u.1) =
          if u.1 = tl e0 then 1 else 0 := fun u => pV (f u) _ _ (Or.inl (hf u).symm)
      have r4 : ∀ u, fn (B e0) lab (tl e0) (vec (A (f u)) lab u.1) =
          if u.1 = tl e0 then 1 else 0 := fun u => by
        rw [pB (f u) _ _ (Or.inl (hf u).symm)]
        by_cases hu : u.1 = tl e0
        · have : f u ≠ e0 := fun h => hne e0 (by rw [← hu, ← hf u, h])
          simp [hu, this]
        · simp [hu]
      simp only [r1, r2, r3, r4] at h
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single e0] at h
      · simpa using h
      · intro e _ he
        simp [he]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro i
    rcases i with e | u0
    · exact hE e
    · have h := congrArg (fun v => fn (V u0.1) lab u0.1 v) hg
      simp only [map_add, map_sum, map_smul, map_zero, w, Sum.elim_inl, Sum.elim_inr,
        smul_eq_mul, hE, zero_mul, Finset.sum_const_zero, zero_add] at h
      have r3 : ∀ u, fn (V u0.1) lab u0.1 (vec (A (f u)) lab u.1) =
          if u.1 = u0.1 then 1 else 0 := fun u => pV (f u) _ _ (Or.inl (hf u).symm)
      simp only [r3] at h
      rw [Finset.sum_eq_single u0] at h
      · simpa using h
      · intro u _ hu
        have hn : ¬ u.1 = u0.1 := fun h => hu (Subtype.ext h)
        rw [if_neg hn, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hc := hli.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_coe, Module.finrank_fin_fun] at hc
  exact hc

end

end PEqualNP.Outside.L_meta_4123

open PEqualNP.Outside.L_meta_4123 in
theorem PEqualNP.Outside.L_meta_4123.lower : ∀ (x1 x2 : ℕ) (x3 : SimpleGraph (Fin x1)) (x4 x5 : Fin x2 → Fin x1 → Fin x1 → Prop) (x6 : Fin x2 → Fin x1), (∀ (x7 x8 x9 x10 : Fin x1), x3.Adj x7 x8 → x9 = x10 ∨ x3.Adj x9 x10 → (∃! x13 : Fin x2, x4 x13 x7 x8 ∧ x5 x13 x9 x10) ∧ ∀ (x13 : Fin x2), x4 x13 x7 x8 → x5 x13 x9 x10 → (x6 x13 = x7 ∨ x6 x13 = x8) ∧ ¬((x3.Adj x9 (x6 x13) ∨ x3.Adj x10 (x6 x13)) ∧ x6 x13 ≠ x9 ∧ x6 x13 ≠ x10)) → ∃ (x8 : Finset (Fin x1)), (∀ (x9 x10 : Fin x1), x3.Adj x9 x10 → x9 ∈ x8 ∨ x10 ∈ x8) ∧ x3.edgeSet.ncard + x8.card ≤ x2 := by
  classical
  intro n s G A B lab H
  have hout : ∀ e : G.edgeSet, ∃ a b, e.1 = s(a, b) ∧ G.Adj a b := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, b, rfl, he⟩
  choose a b hab hadj using hout
  have hI : ∀ (e : G.edgeSet) (x y : Fin n), x = y ∨ G.Adj x y → ∃ i0,
      (A i0 (a e) (b e) ∧ B i0 x y) ∧ (∀ i, A i (a e) (b e) → B i x y → i = i0) ∧
      (lab i0 = a e ∨ lab i0 = b e) ∧
      ¬((G.Adj x (lab i0) ∨ G.Adj y (lab i0)) ∧ lab i0 ≠ x ∧ lab i0 ≠ y) := by
    intro e x y hxy
    obtain ⟨⟨i0, h1, h2⟩, h3⟩ := H (a e) (b e) x y (hadj e) hxy
    obtain ⟨h4, h5⟩ := h3 i0 h1.1 h1.2
    exact ⟨i0, h1, fun i hA hB => h2 i ⟨hA, hB⟩, h4, h5⟩
  have hhd : ∀ e : G.edgeSet, ∃ h t : Fin n, e.1 = s(h, t) ∧ G.Adj h t ∧
      ∃ i0, (A i0 (a e) (b e) ∧ B i0 (a e) (b e)) ∧
      (∀ i, A i (a e) (b e) → B i (a e) (b e) → i = i0) ∧ lab i0 = h := by
    intro e
    obtain ⟨i0, h1, h2, h3, _⟩ := hI e (a e) (b e) (Or.inr (hadj e))
    rcases h3 with h3 | h3
    · exact ⟨a e, b e, hab e, hadj e, i0, h1, h2, h3⟩
    · exact ⟨b e, a e, (hab e).trans Sym2.eq_swap, (hadj e).symm, i0, h1, h2, h3⟩
  choose hd tl hdt hadj2 hdi using hhd
  have hmem : ∀ (e : G.edgeSet) (u : Fin n), (u = hd e ∨ u = tl e) ↔ u ∈ e.1 := fun e u => by
    rw [hdt e, Sym2.mem_iff]
  have hmem2 : ∀ (e : G.edgeSet) (u : Fin n), (u = a e ∨ u = b e) ↔ u ∈ e.1 := fun e u => by
    rw [hab e, Sym2.mem_iff]
  have hadjm : ∀ (e : G.edgeSet) (u v : Fin n), u ∈ e.1 → v ∈ e.1 → u ≠ v →
      G.Adj u v ∧ e.1 = s(u, v) := by
    intro e u v hu hv huv
    have := (Sym2.mem_and_mem_iff huv).1 ⟨hu, hv⟩
    exact ⟨(SimpleGraph.mem_edgeSet G).1 (this ▸ e.2), this⟩
  have hfin := core (s := s) hd tl (fun e => (hadj2 e).ne) (fun e i => A i (a e) (b e))
    (fun w i => B i w w) (fun e i => B i (a e) (b e)) lab ?_ ?_ ?_
  · refine ⟨Finset.univ.image hd, fun u v huv => ?_, ?_⟩
    · let e : G.edgeSet := ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩
      have h1 : hd e ∈ Finset.univ.image hd := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h2 : hd e ∈ s(u, v) := (hmem e (hd e)).1 (Or.inl rfl)
      rcases Sym2.mem_iff.1 h2 with h | h
      · left; rw [← h]; exact h1
      · right; rw [← h]; exact h1
    · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      exact hfin
  · intro e w hw
    obtain ⟨i0, h1, h2, h3, h4⟩ := hI e w w (Or.inl rfl)
    refine ⟨i0, h1, h2, ?_⟩
    by_contra hne
    exact h4 ⟨Or.inl (hadjm e w (lab i0) ((hmem e w).1 hw) ((hmem2 e _).1 h3) (Ne.symm hne)).1,
      hne, hne⟩
  · intro e
    exact hdi e
  · intro e e' u hee hu hu'
    obtain ⟨i0, h1, h2, h3, h4⟩ := hI e (a e') (b e') (Or.inr (hadj e'))
    refine ⟨i0, h1, h2, ?_⟩
    by_contra hne
    have hue : u ∈ e.1 := (hmem e u).1 hu
    have hue' : u ∈ e'.1 := (hmem e' u).1 (Or.inr hu')
    have hl := (hmem2 e _).1 h3
    obtain ⟨k1, k2⟩ := hadjm e u (lab i0) hue hl (Ne.symm hne)
    have hn : lab i0 ∉ e'.1 := fun hm => by
      obtain ⟨_, k3⟩ := hadjm e' u (lab i0) hue' hm (Ne.symm hne)
      exact hee (Subtype.ext (k2.trans k3.symm))
    refine h4 ⟨?_, fun h => hn ((hmem2 e' _).1 (Or.inl h)), fun h => hn ((hmem2 e' _).1 (Or.inr h))⟩
    rcases (hmem2 e' u).2 hue' with h | h
    · left; rw [← h]; exact k1
    · right; rw [← h]; exact k1

namespace PEqualNP.Outside.L_meta_4123
noncomputable section
theorem scalar_iff (n s : ℕ) (G H : SimpleGraph (Fin n)) (z : Fin n)
    (hgirth : ∀ u (w : G.Walk u u), w.IsCycle → 5 ≤ w.length)
    (hH : H=G.deleteEdges (G.incidenceSet z)) :
    (∃ (x13 : Fin (s+1) → Fin n → Fin n → Prop) (x14 : Fin (s+1) → Fin n → Fin n → Prop) (x15 : Fin (s+1) → Fin n), ∀ (x16 x17 x18 x19 : Fin n), H.Adj x16 x17 → x18 = x19 ∨ H.Adj x18 x19 → (∃! x22 : Fin (s+1), x13 x22 x16 x17 ∧ x14 x22 x18 x19) ∧ ∀ (x22 : Fin (s+1)), x13 x22 x16 x17 → x14 x22 x18 x19 → (x15 x22 = x16 ∨ x15 x22 = x17) ∧ ¬((H.Adj x18 (x15 x22) ∨ H.Adj x19 (x15 x22)) ∧ x15 x22 ≠ x18 ∧ x15 x22 ≠ x19)) ↔ ∃ T : Finset (Fin n), (∀ u v, H.Adj u v → u∈T ∨ v∈T) ∧ H.edgeSet.ncard+T.card≤s+1 := by
  classical
  constructor
  · rintro ⟨A,B,L,ok⟩
    exact lower n (s+1) H A B L ok
  rintro ⟨T,hT,hcost⟩
  have hcard : H.edgeFinset.card + T.card ≤ s+1 := by
    rwa [Set.ncard_eq_toFinset_card'] at hcost
  have hle : ∀ a b, H.Adj a b → G.Adj a b := by
    intro a b h
    rw [hH] at h
    exact (SimpleGraph.deleteIncidenceSet_adj.mp h).1
  have tri : ∀ a b c : Fin n, G.Adj a b → G.Adj b c → G.Adj c a → False := by
    intro a b c hab hbc hca
    have hab' := hab.ne
    have hbc' := hbc.ne
    have hca' := hca.ne
    have h := hgirth a (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hca SimpleGraph.Walk.nil))) (by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · simp [SimpleGraph.Walk.isPath_def, hbc', hca', hab'.symm]
      · simp [hab', hbc', hca', hab'.symm, hca'.symm])
    simp at h
  have sq : ∀ a b c d : Fin n, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d →
      False := by
    intro a b c d hab hbc hcd hda hac hbd
    have hab' := hab.ne
    have hbc' := hbc.ne
    have hcd' := hcd.ne
    have hda' := hda.ne
    have h := hgirth a (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hcd (SimpleGraph.Walk.cons hda SimpleGraph.Walk.nil)))) (by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · simp [SimpleGraph.Walk.isPath_def, hbc', hcd', hda', hbd, hac.symm, hab'.symm]
      · simp [hab', hbc', hac, hbd, hab'.symm, hda'.symm])
    simp at h
  -- two ends of a bad label pair would close a short cycle
  have notboth : ∀ a b v w : Fin n, H.Adj a b → (v = w ∨ H.Adj v w) →
      ((H.Adj v a ∨ H.Adj w a) ∧ a ≠ v ∧ a ≠ w) →
      ((H.Adj v b ∨ H.Adj w b) ∧ b ≠ v ∧ b ≠ w) → False := by
    rintro a b v w hab hvw ⟨ha1, hav, haw⟩ ⟨hb1, hbv, hbw⟩
    have gab := hle _ _ hab
    rcases hvw with rfl | hvw
    · have h1 : H.Adj v a := by rcases ha1 with h | h <;> exact h
      have h2 : H.Adj v b := by rcases hb1 with h | h <;> exact h
      exact tri _ _ _ gab (hle _ _ h2).symm (hle _ _ h1)
    · have gvw := hle _ _ hvw
      rcases ha1 with h1 | h1 <;> rcases hb1 with h2 | h2
      · exact tri _ _ _ gab (hle _ _ h2).symm (hle _ _ h1)
      · exact sq _ _ _ _ gab (hle _ _ h2).symm gvw.symm (hle _ _ h1) haw hbv
      · exact sq _ _ _ _ gab (hle _ _ h2).symm gvw (hle _ _ h1) hav hbw
      · exact tri _ _ _ gab (hle _ _ h2).symm (hle _ _ h1)
  -- owner and other end of each edge
  obtain ⟨ownE, othE, hown⟩ : ∃ ownE othE : Sym2 (Fin n) → Fin n, ∀ a b, H.Adj a b →
      ownE s(a, b) ∈ T ∧ ((ownE s(a, b) = a ∧ othE s(a, b) = b) ∨
        (ownE s(a, b) = b ∧ othE s(a, b) = a)) := by
    refine ⟨fun e => if h : ∃ v ∈ T, v ∈ e then Classical.choose h else z,
      fun e => if h : ∃ v ∈ T, v ∈ e then Sym2.Mem.other (Classical.choose_spec h).2 else z, ?_⟩
    intro a b hab
    have h : ∃ v ∈ T, v ∈ s(a, b) := by
      rcases hT a b hab with h | h
      · exact ⟨a, h, Sym2.mem_mk_left a b⟩
      · exact ⟨b, h, Sym2.mem_mk_right a b⟩
    simp only [dif_pos h]
    have hs := Sym2.other_spec (Classical.choose_spec h).2
    refine ⟨(Classical.choose_spec h).1, ?_⟩
    rw [Sym2.eq_iff] at hs
    exact hs
  let S : Finset (Sym2 (Fin n) ⊕ Fin n) :=
    H.edgeFinset.map Function.Embedding.inl ∪ T.map Function.Embedding.inr
  have hS : S.card ≤ s + 1 := by
    have : S.card = H.edgeFinset.card + T.card := by
      rw [Finset.card_union_of_disjoint]
      · simp
      · rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_map, Function.Embedding.inl_apply,
          Function.Embedding.inr_apply] at hx hx'
        obtain ⟨_, _, rfl⟩ := hx
        obtain ⟨_, _, h⟩ := hx'
        cases h
    omega
  obtain ⟨g⟩ : Nonempty ({u // u ∈ S} ↪ Fin (s + 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hS)
  let XX : (Sym2 (Fin n) ⊕ Fin n) → Fin n → Fin n → Prop := fun u a b =>
    Sum.elim (fun e => e = s(a, b)) (fun q => ownE s(a, b) = q) u
  let YY : (Sym2 (Fin n) ⊕ Fin n) → Fin n → Fin n → Prop := fun u v w =>
    Sum.elim (fun e => (H.Adj v (ownE e) ∨ H.Adj w (ownE e)) ∧ ownE e ≠ v ∧ ownE e ≠ w)
      (fun q => ¬ ((H.Adj v q ∨ H.Adj w q) ∧ q ≠ v ∧ q ≠ w)) u
  let LL : (Sym2 (Fin n) ⊕ Fin n) → Fin n := fun u => Sum.elim othE id u
  have key : ∀ a b v w : Fin n, H.Adj a b → (v = w ∨ H.Adj v w) →
      ∃ u0, u0 ∈ S ∧ XX u0 a b ∧ YY u0 v w ∧ (∀ u, XX u a b → YY u v w → u = u0) ∧
        (LL u0 = a ∨ LL u0 = b) ∧
        ¬ ((H.Adj v (LL u0) ∨ H.Adj w (LL u0)) ∧ LL u0 ≠ v ∧ LL u0 ≠ w) := by
    intro a b v w hab hvw
    obtain ⟨hoT, hends⟩ := hown a b hab
    by_cases hb : (H.Adj v (ownE s(a, b)) ∨ H.Adj w (ownE s(a, b))) ∧
        ownE s(a, b) ≠ v ∧ ownE s(a, b) ≠ w
    · refine ⟨Sum.inl s(a, b), ?_, rfl, hb, ?_, ?_, ?_⟩
      · simp [S, hab]
      · intro u hx hy
        cases u with
        | inl e => simp only [XX, Sum.elim_inl] at hx; rw [hx]
        | inr q =>
          simp only [XX, Sum.elim_inr] at hx
          simp only [YY, Sum.elim_inr] at hy
          exact absurd (hx ▸ hb) hy
      · simp only [LL, Sum.elim_inl]
        rcases hends with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      · simp only [LL, Sum.elim_inl]
        intro hbad
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1] at hb; rw [h2] at hbad
          exact notboth a b v w hab hvw hb hbad
        · rw [h1] at hb; rw [h2] at hbad
          exact notboth a b v w hab hvw hbad hb
    · refine ⟨Sum.inr (ownE s(a, b)), ?_, rfl, hb, ?_, ?_, hb⟩
      · simp [S, hoT]
      · intro u hx hy
        cases u with
        | inl e =>
          simp only [XX, Sum.elim_inl] at hx
          simp only [YY, Sum.elim_inl] at hy
          rw [hx] at hy
          exact absurd hy hb
        | inr q => simp only [XX, Sum.elim_inr] at hx; rw [hx]
      · simp only [LL, Sum.elim_inr, id]
        rcases hends with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  refine ⟨fun i a b => ∃ u : {u // u ∈ S}, g u = i ∧ XX u.1 a b,
    fun i v w => ∃ u : {u // u ∈ S}, g u = i ∧ YY u.1 v w,
    fun i => if h : ∃ u : {u // u ∈ S}, g u = i then LL (Classical.choose h).1 else z, ?_⟩
  intro a b v w hab hvw
  obtain ⟨u0, hu0S, hX0, hY0, huniq, hlab, hgood⟩ := key a b v w hab hvw
  refine ⟨⟨g ⟨u0, hu0S⟩, ⟨⟨⟨u0, hu0S⟩, rfl, hX0⟩, ⟨⟨u0, hu0S⟩, rfl, hY0⟩⟩, ?_⟩, ?_⟩
  · rintro i ⟨⟨u1, hu1, hx⟩, ⟨u2, hu2, hy⟩⟩
    have h12 : u1 = u2 := g.injective (hu1.trans hu2.symm)
    subst h12
    have := huniq u1.1 hx hy
    rw [← hu1]
    congr 1
    exact Subtype.ext this
  · rintro i ⟨u1, hu1, hx⟩ ⟨u2, hu2, hy⟩
    have h12 : u1 = u2 := g.injective (hu1.trans hu2.symm)
    subst h12
    have h0 := huniq u1.1 hx hy
    have hex : ∃ u : {u // u ∈ S}, g u = i := ⟨u1, hu1⟩
    have hch : (Classical.choose hex) = u1 :=
      g.injective ((Classical.choose_spec hex).trans hu1.symm)
    simp only [hex, dite_true, hch, h0]
    exact ⟨hlab, hgood⟩

end
end PEqualNP.Outside.L_meta_4123
