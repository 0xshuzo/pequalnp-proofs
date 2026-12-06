import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_564_aux

/-- The central row and column are always available. A noncentral row can otherwise
use only its own column, controlled by its diagonal bit. -/
def hub {α : Type*} (p : α) (b : α → Prop) (i j : α) : Prop :=
  i = p ∨ j = p ∨ (i = j ∧ b i)

theorem hub_iff {α : Type*} [DecidableEq α] (p : α) (b : α → Prop) :
    (∃ σ : Equiv.Perm α, ∀ i, hub p b i (σ i)) ↔
    ∀ i, i ≠ p → ¬ b i → ∀ j, j ≠ p → ¬ b j → i = j := by
  classical
  constructor
  · rintro ⟨σ,h⟩ i ip hi j jp hj
    have out (u : α) (up : u ≠ p) (hu : ¬ b u) : σ u = p := by
      rcases h u with e | e | e
      · exact False.elim (up e)
      · exact e
      · exact False.elim (hu e.2)
    exact σ.injective ((out i ip hi).trans (out j jp hj).symm)
  · intro unique
    by_cases hex : ∃ i, i ≠ p ∧ ¬ b i
    · obtain ⟨i,ip,hi⟩ := hex
      refine ⟨Equiv.swap i p,?_⟩
      intro j
      by_cases jp : j = p
      · exact Or.inl jp
      by_cases ji : j = i
      · subst j
        exact Or.inr (Or.inl (Equiv.swap_apply_left _ _))
      refine Or.inr (Or.inr ⟨(Equiv.swap_apply_of_ne_of_ne ji jp).symm,?_⟩)
      by_contra hj
      exact ji (unique j jp hj i ip hi)
    · refine ⟨Equiv.refl α,?_⟩
      intro i
      by_cases ip : i = p
      · exact Or.inl ip
      refine Or.inr (Or.inr ⟨rfl,?_⟩)
      by_contra hi
      exact hex ⟨i,ip,hi⟩

/-- A nonempty zero observation inside an affine fiber occupies at least a
1/card(B) share. Neither the observation nor the target map needs to be onto. -/
theorem affine_price {A B H : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup H]
    [Fintype A] [Fintype B] [DecidableEq H] [DecidableEq B]
    (F : A →+ H) (P : A →+ B) (t : H) (z : A) (fz : F z = t) (pz : P z = 0) :
    (Finset.univ.filter (fun a => F a = t)).card ≤ Fintype.card B *
      (Finset.univ.filter (fun a => F a = t ∧ P a = 0)).card := by
  classical
  let rep (b : B) : A := if e : ∃ a, F a = t ∧ P a = b then e.choose else z
  have rep_spec (a : A) (ha : F a = t) :
      F (rep (P a)) = t ∧ P (rep (P a)) = P a := by
    have e : ∃ x, F x = t ∧ P x = P a := ⟨a,ha,rfl⟩
    simpa [rep,dif_pos e] using e.choose_spec
  let key (a : A) := (P a,a - rep (P a) + z)
  let Z := Finset.univ.filter (fun a => F a = t ∧ P a = 0)
  have hc : (Finset.univ.filter (fun a => F a = t)).card ≤
      ((Finset.univ : Finset B) ×ˢ Z).card := by
    apply Finset.card_le_card_of_injOn key
    · intro a ha
      have fa := (Finset.mem_filter.mp ha).2
      have r := rep_spec a fa
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
      · change F (a - rep (P a) + z) = t
        rw [map_add,map_sub,fa,r.1,fz,sub_self,zero_add]
      · change P (a - rep (P a) + z) = 0
        rw [map_add,map_sub,r.2,pz,sub_self,zero_add]
    · intro a ha c hc' eq
      have h1 : P a = P c := congrArg Prod.fst eq
      have h2 : a - rep (P a) + z = c - rep (P c) + z := congrArg Prod.snd eq
      rw [h1] at h2
      exact sub_left_inj.mp (add_right_cancel h2)
  simpa [Z] using hc

/-- In particular if omitting any one bundle remains feasible and omitting any
two is impossible, the number of equal-cost bundles is bounded by the alphabet. -/
theorem threshold_price {I A B H : Type*} [Fintype I] [Nonempty I]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup H]
    [Fintype A] [Fintype B] [DecidableEq H] [DecidableEq B]
    (F : A →+ H) (P : I → A →+ B) (t : H)
    (single : ∀ i, ∃ a, F a = t ∧ P i a = 0)
    (pair : ∀ a, F a = t → ∀ i j, P i a = 0 → P j a = 0 → i = j) :
    Fintype.card I ≤ Fintype.card B := by
  classical
  let S := Finset.univ.filter (fun a => F a = t)
  let Z (i : I) := Finset.univ.filter (fun a => F a = t ∧ P i a = 0)
  have total : ∑ i, (Z i).card ≤ S.card := by
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro a ha
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
    · intro i hi j hj ne
      apply Finset.disjoint_left.mpr
      intro a hai haj
      have a1 := (Finset.mem_filter.mp hai).2
      have a2 := (Finset.mem_filter.mp haj).2
      exact ne (pair a a1.1 i j a1.2 a2.2)
  have each (i : I) : S.card ≤ Fintype.card B * (Z i).card := by
    obtain ⟨z,fz,pz⟩ := single i
    exact affine_price F (P i) t z fz pz
  have b : Fintype.card I * S.card ≤ Fintype.card B * S.card := calc
    Fintype.card I * S.card = ∑ _i : I, S.card := by simp
    _ ≤ ∑ i, Fintype.card B * (Z i).card := Finset.sum_le_sum fun i _ => each i
    _ = Fintype.card B * ∑ i, (Z i).card := by rw [Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ total
  have pos : 0 < S.card := by
    obtain ⟨z,h,_⟩ := single (Classical.choice (inferInstance : Nonempty I))
    exact Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  exact Nat.le_of_mul_le_mul_right b pos

end PEqualNP.Outside.L_clb_564_aux

namespace PEqualNP.Outside.L_clb_564_aux

private abbrev K := ZMod 2
private abbrev Row (d : ℕ) := Fin d → K

private theorem coeff_iff {E d : ℕ} (v : Fin E → Row d) (t : Row d) (live : Fin E → Prop) :
    t ∈ Submodule.span K (v '' {e | live e}) ↔
    ∃ a : Fin E → K, (∑ e, a e • v e) = t ∧ ∀ e, ¬ live e → a e = 0 := by
  classical
  let S := Finset.univ.filter live
  constructor
  · intro acc
    have hm : t ∈ Submodule.span K (v '' (S : Set (Fin E))) := by simpa [S] using acc
    obtain ⟨a,ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).mp hm
    refine ⟨fun j => if j ∈ S then a j else 0,?_,?_⟩
    · simpa [ite_smul,← Finset.sum_filter] using ha
    · intro e he
      simp [S,he]
  · rintro ⟨a,ha,supp⟩
    rw [← ha]
    apply Submodule.sum_mem
    intro i _
    by_cases h : live i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,h,rfl⟩)
    · rw [supp i h,zero_smul]
      exact Submodule.zero_mem _

/-- With all fixed-on rows kept and fixed-off rows removed, a row has either a
single optional switch index, or no switch. The span gate may have arbitrary
dimension and any number of rows per switch. -/
theorem direct_hub_bound {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    {E d R : ℕ} (v : Fin E → Row d) (t : Row d) (lab : Fin E → Option I)
    (size : ∀ i : I, (Finset.univ.filter (fun e => lab e = some i)).card ≤ R)
    (single : ∀ i : I, t ∈ Submodule.span K (v '' {e | lab e ≠ some i}))
    (pair : ∀ i j : I, i ≠ j → t ∉ Submodule.span K
        (v '' {e | lab e ≠ some i ∧ lab e ≠ some j})) :
    Fintype.card I ≤ 2 ^ R := by
  classical
  let F : (Fin E → K) →+ Row d := {
    toFun := fun a => ∑ e, a e • v e
    map_zero' := by simp
    map_add' := by intro a b; simp [add_smul,Finset.sum_add_distrib] }
  let A (i : I) := Finset.univ.filter (fun e => lab e = some i)
  let emb (i : I) : A i ↪ Fin R :=
    (Fintype.equivFin (A i)).toEmbedding.trans
      (Fin.castLEEmb (by simpa [A] using size i))
  let pick (i : I) (r : Fin R) : Option (A i) :=
    if h : ∃ e : A i, emb i e = r then some h.choose else none
  have recover (i : I) (e : A i) : pick i (emb i e) = some e := by
    have h : ∃ a : A i, emb i a = emb i e := ⟨e,rfl⟩
    simp only [pick,dif_pos h]
    exact congrArg some ((emb i).injective h.choose_spec)
  let P (i : I) : (Fin E → K) →+ (Fin R → K) := {
    toFun := fun a r => match pick i r with | some e => a e | none => 0
    map_zero' := by ext r; cases eq : pick i r <;> simp [eq]
    map_add' := by intro a b; ext r; cases eq : pick i r <;> simp [eq] }
  have iffzero (a : Fin E → K) (i : I) :
      P i a = 0 ↔ ∀ e, lab e = some i → a e = 0 := by
    constructor
    · intro h e he
      let j : A i := ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
      have z := congrFun h (emb i j)
      change (match pick i (emb i j) with | some u => a u | none => 0) = 0 at z
      rw [recover] at z
      exact z
    · intro h
      ext r
      change (match pick i r with | some u => a u | none => 0) = 0
      cases eq : pick i r with
      | none => rfl
      | some e => exact h e (Finset.mem_filter.mp e.property).2
  have bound := threshold_price F P t (fun i => by
    obtain ⟨a,fa,hs⟩ := (coeff_iff v t _).mp (single i)
    exact ⟨a,fa,(iffzero a i).mpr (fun e h => hs e (fun q => q h))⟩) (by
    intro a fa i j zi zj
    by_contra ne
    apply pair i j ne
    apply (coeff_iff v t _).mpr
    refine ⟨a,fa,?_⟩
    intro e he
    by_cases h : lab e = some i
    · exact (iffzero a i).mp zi e h
    · by_cases h' : lab e = some j
      · exact (iffzero a j).mp zj e h'
      · exact False.elim (he ⟨h,h'⟩))
  simpa [K,Fintype.card_fun] using bound

end PEqualNP.Outside.L_clb_564_aux

namespace PEqualNP.Outside.L_clb_564_aux

/-- The scalar interface used when replacing every input row of a span gate by
a disjoint child span program. The unused (zero scalar) ports impose no demand. -/
theorem glued {E d d' : ℕ} (v : Fin E → Row d) (t : Row d)
    (child : Fin E → Row d') (W : Fin E → Submodule K (Row d')) :
    t ∈ Submodule.span K (v '' {e | child e ∈ W e}) ↔
      ∃ a : Fin E → K, (∑ e, a e • v e) = t ∧ ∀ e, a e • child e ∈ W e := by
  rw [coeff_iff]
  constructor
  · rintro ⟨a,atarget,support⟩
    refine ⟨a,atarget,?_⟩
    intro e
    by_cases h : child e ∈ W e
    · exact (W e).smul_mem _ h
    · rw [support e h,zero_smul]
      exact (W e).zero_mem
  · rintro ⟨a,atarget,feasible⟩
    refine ⟨a,atarget,?_⟩
    intro e missing
    by_contra nz
    have z := (W e).smul_mem (a e)⁻¹ (feasible e)
    exact missing (by simpa [smul_smul,nz] using z)

end PEqualNP.Outside.L_clb_564_aux

namespace PEqualNP.Outside.L_clb_564_aux

/-- A saturating certificate model for the restricted threshold. Over F₂^R this
corresponds to R switched scalar rows per symbol. -/
theorem sharp_hub_system {I B : Type*} [AddCommGroup B] (base : I) (key : I ↪ B)
    (live : I → Prop) :
    (∃ u : I → B, (∀ i, u i - u base = key i - key base) ∧
      ∀ i, ¬ live i → u i = 0) ↔
    ∀ i j, ¬ live i → ¬ live j → i = j := by
  classical
  constructor
  · rintro ⟨u,eq,z⟩ i j hi hj
    apply key.injective
    have h' : key i - key base = key j - key base := by
      rw [← eq i,← eq j,z i hi,z j hj]
    exact sub_left_inj.mp h'
  · intro unique
    by_cases h : ∃ j, ¬ live j
    · obtain ⟨j,hj⟩ := h
      refine ⟨fun i => key i - key j,fun i => by abel,?_⟩
      intro i hi
      rw [unique i j hi hj,sub_self]
    · exact ⟨fun i => key i,fun _ => rfl,fun i hi => False.elim (h ⟨i,hi⟩)⟩

end PEqualNP.Outside.L_clb_564_aux
