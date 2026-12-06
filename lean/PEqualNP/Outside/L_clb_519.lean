import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_519_aux

private lemma card_colorings_eq (q c : ℕ) (E : Finset (Sym2 (Fin q))) :
    {χ : Fin q → Fin c | ∀ i j : Fin q, Sym2.mk i j ∈ E → χ i = χ j}.ncard =
      c ^ Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))).ConnectedComponent := by
  classical
  set G : SimpleGraph (Fin q) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))
  set S : Set (Fin q → Fin c) := {χ : Fin q → Fin c | ∀ i j : Fin q, Sym2.mk i j ∈ E → χ i = χ j}
  have hreach : ∀ (χ : Fin q → Fin c), χ ∈ S → ∀ u v : Fin q, G.Reachable u v → χ u = χ v := by
    intro χ hχ u v hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => rfl
    | @cons a b d hab _ ih =>
      have he : Sym2.mk a b ∈ E := by
        have h1 : Sym2.mk a b ∈ (E : Set (Sym2 (Fin q))) := hab.1
        exact h1
      exact (hχ a b he).trans ih
  let e : S ≃ (G.ConnectedComponent → Fin c) :=
    { toFun := fun χ cc =>
        Quot.lift (fun u => χ.1 u) (fun u v h => hreach χ.1 χ.2 u v h) cc
      invFun := fun f =>
        ⟨fun u => f (G.connectedComponentMk u), by
          intro i j hij
          by_cases hne : i = j
          · subst hne; rfl
          · have hadj : G.Adj i j := ⟨hij, hne⟩
            exact congrArg f (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)⟩
      left_inv := fun χ => by
        ext u
        rfl
      right_inv := fun f => by
        funext cc
        refine Quot.inductionOn cc (fun u => rfl) }
  rw [Set.ncard_eq_toFinset_card' S]
  have h1 : S.toFinset.card = Nat.card S := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card' S]
  rw [h1, Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i * f i ≤ (∑ i ∈ s, f i) * (∑ i ∈ s, f i) := by
  calc
    ∑ i ∈ s, f i * f i
      ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) := by
        apply Finset.sum_le_sum
        intro i hi
        exact Nat.mul_le_mul_left (f i) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
    _ = (∑ i ∈ s, f i) * (∑ j ∈ s, f j) := by
        rw [Finset.sum_mul]

private lemma edge_and_incident_bounds (q : ℕ) (E : Finset (Sym2 (Fin q)))
    (hloopless : ∀ e ∈ E, ¬ e.IsDiag) :
    E.card ≤ (q - Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))).ConnectedComponent + 1) *
      (q - Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))).ConnectedComponent) / 2 ∧
    (Finset.univ.filter (fun i : Fin q => ∃ e ∈ E, i ∈ e)).card ≤
      2 * (q - Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))).ConnectedComponent) := by
  classical
  set G : SimpleGraph (Fin q) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))
  haveI : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  set C : ℕ := Fintype.card G.ConnectedComponent
  have hC_eq : Nat.card G.ConnectedComponent = C := Nat.card_eq_fintype_card
  rw [hC_eq]
  let V : G.ConnectedComponent → Finset (Fin q) :=
    fun cc => Finset.univ.filter (fun u : Fin q => G.connectedComponentMk u = cc)
  have hV_pos : ∀ cc : G.ConnectedComponent, 1 ≤ (V cc).card := by
    intro cc
    obtain ⟨u, hu⟩ := Quot.exists_rep cc
    have huV : u ∈ V cc := by
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hu
    exact Finset.card_pos.mpr ⟨u, huV⟩
  have hV_sum : ∑ cc : G.ConnectedComponent, (V cc).card = q := by
    have hpart : (Finset.univ : Finset (Fin q)).card =
        ∑ cc ∈ (Finset.univ : Finset G.ConnectedComponent), (V cc).card := by
      simpa [V] using Finset.card_eq_sum_card_fiberwise
        (f := fun u : Fin q => G.connectedComponentMk u)
        (s := (Finset.univ : Finset (Fin q)))
        (t := (Finset.univ : Finset G.ConnectedComponent))
        (fun _ _ => Finset.mem_univ _)
    simpa [Fintype.card_fin] using hpart.symm
  have hC_le_q : C ≤ q := by
    have h1 : ∑ _cc : G.ConnectedComponent, (1 : ℕ) ≤ ∑ cc : G.ConnectedComponent, (V cc).card :=
      Finset.sum_le_sum (fun cc _ => hV_pos cc)
    simpa [C, hV_sum] using h1
  have hsum_pred : ∑ cc : G.ConnectedComponent, ((V cc).card - 1) = q - C := by
    have h1 : (∑ cc : G.ConnectedComponent, ((V cc).card - 1)) +
        (∑ _cc : G.ConnectedComponent, (1 : ℕ)) = ∑ cc : G.ConnectedComponent, (V cc).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun cc _ => ?_)
      have hp := hV_pos cc
      omega
    have h2 : ∑ _cc : G.ConnectedComponent, (1 : ℕ) = C := by simp [C]
    rw [h2, hV_sum] at h1
    omega
  constructor
  ·
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    let P : Finset (Fin q × Fin q) :=
      Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ Sym2.mk p.1 p.2 ∈ E)
    have hP_card : P.card = E.card * 2 := by
      have hfib : P.card = ∑ e ∈ E, (P.filter (fun p => Sym2.mk p.1 p.2 = e)).card := by
        apply Finset.card_eq_sum_card_fiberwise
        intro p hp
        simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp.2
      rw [hfib]
      have h2 : ∀ e ∈ E, (P.filter (fun p => Sym2.mk p.1 p.2 = e)).card = 2 := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by
            intro h
            apply hloopless (Sym2.mk u v) he
            subst h
            exact Sym2.mk_isDiag_iff.mpr rfl
          have hset : P.filter (fun p => Sym2.mk p.1 p.2 = Sym2.mk u v) = {(u, v), (v, u)} := by
            ext ⟨a, b⟩
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
            constructor
            · rintro ⟨⟨_, _⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
              · left; exact ⟨rfl, rfl⟩
              · right; exact ⟨rfl, rfl⟩
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨huv, he⟩, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨⟨huv.symm, by simpa [Sym2.eq_swap] using he⟩, Or.inr ⟨rfl, rfl⟩⟩
          rw [hset, Finset.card_pair]
          intro hpair
          exact huv (Prod.mk.inj hpair).1
      rw [Finset.sum_congr rfl h2]
      simp
    have hP_sub : P ⊆ (Finset.univ : Finset G.ConnectedComponent).biUnion (fun cc => (V cc).offDiag) := by
      intro ⟨u, v⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_biUnion]
      refine ⟨G.connectedComponentMk u, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_offDiag]
      have hadj : G.Adj u v := ⟨hp.2, hp.1⟩
      refine ⟨?_, ?_, hp.1⟩
      · simp [V]
      · simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
    have hP_le : P.card ≤ ∑ cc : G.ConnectedComponent, ((V cc).card * ((V cc).card - 1)) := by
      calc
        P.card ≤ ((Finset.univ : Finset G.ConnectedComponent).biUnion (fun cc => (V cc).offDiag)).card :=
          Finset.card_le_card hP_sub
        _ ≤ ∑ cc : G.ConnectedComponent, ((V cc).offDiag).card := Finset.card_biUnion_le
        _ = ∑ cc : G.ConnectedComponent, ((V cc).card * ((V cc).card - 1)) := by
          refine Finset.sum_congr rfl (fun cc _ => ?_)
          rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hsum_le : ∑ cc : G.ConnectedComponent, ((V cc).card * ((V cc).card - 1)) ≤ (q - C + 1) * (q - C) := by
      let a : G.ConnectedComponent → ℕ := fun cc => (V cc).card - 1
      have hrew : ∑ cc : G.ConnectedComponent, ((V cc).card * ((V cc).card - 1)) =
          (∑ cc : G.ConnectedComponent, a cc * a cc) + (∑ cc : G.ConnectedComponent, a cc) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun cc _ => ?_)
        have hp := hV_pos cc
        have hVeq : (V cc).card = a cc + 1 := by simp only [a]; omega
        change (V cc).card * a cc = a cc * a cc + a cc
        rw [hVeq, Nat.add_mul, Nat.one_mul]
      rw [hrew]
      have hsq := sum_sq_le_sq_sum (Finset.univ : Finset G.ConnectedComponent) a
      have ha : ∑ cc : G.ConnectedComponent, a cc = q - C := hsum_pred
      rw [ha] at hsq ⊢
      calc
        (∑ cc : G.ConnectedComponent, a cc * a cc) + (q - C)
          ≤ (q - C) * (q - C) + (q - C) := Nat.add_le_add_right hsq _
        _ = (q - C + 1) * (q - C) := by ring
    omega
  ·
    let I : Finset (Fin q) := Finset.univ.filter (fun i : Fin q => ∃ e ∈ E, i ∈ e)
    have hI_fib : I.card = ∑ cc : G.ConnectedComponent, (I.filter (fun u => G.connectedComponentMk u = cc)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro _ _; exact Finset.mem_univ _
    rw [hI_fib, ← hsum_pred, Finset.mul_sum]
    refine Finset.sum_le_sum (fun cc _ => ?_)
    by_cases h2 : 2 ≤ (V cc).card
    · have hsub : I.filter (fun u => G.connectedComponentMk u = cc) ⊆ V cc := by
        intro u hu
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.2
      have hle : (I.filter (fun u => G.connectedComponentMk u = cc)).card ≤ (V cc).card :=
        Finset.card_le_card hsub
      omega
    · have hemp : I.filter (fun u => G.connectedComponentMk u = cc) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu with ⟨⟨e, heE, hue⟩, hucc⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : x ≠ y := by
            intro h; apply hloopless (Sym2.mk x y) heE; subst h; exact Sym2.mk_isDiag_iff.mpr rfl
          have hmem : u = x ∨ u = y := Sym2.mem_iff.mp hue
          have hex : ∃ v : Fin q, v ≠ u ∧ G.Adj u v := by
            rcases hmem with rfl | rfl
            · exact ⟨y, hxy.symm, ⟨heE, hxy⟩⟩
            · exact ⟨x, hxy, ⟨by simpa [Sym2.eq_swap] using heE, hxy.symm⟩⟩
          rcases hex with ⟨v, hvu, hadj⟩
          have huV : u ∈ V cc := by simp [V, hucc]
          have hvV : v ∈ V cc := by
            simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hucc]
            exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
          have hpair : ({u, v} : Finset (Fin q)) ⊆ V cc := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hge2 : 2 ≤ (V cc).card := by
            calc 2 = ({u, v} : Finset (Fin q)).card := (Finset.card_pair hvu.symm).symm
              _ ≤ (V cc).card := Finset.card_le_card hpair
          omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _

private lemma exists_dual_zmod2 (d : ℕ) (S : Set (Fin d → ZMod 2)) (t : Fin d → ZMod 2)
    (ht : t ∉ Submodule.span (ZMod 2) S) :
    ∃ w : Fin d → ZMod 2, (∑ i : Fin d, w i * t i = 1) ∧ (∀ u ∈ S, ∑ i : Fin d, w i * u i = 0) := by
  classical
  set M : Submodule (ZMod 2) (Fin d → ZMod 2) := Submodule.span (ZMod 2) S
  set q : (Fin d → ZMod 2) ⧸ M := Submodule.Quotient.mk t
  have hq : q ≠ 0 := by
    intro h0
    exact ht ((Submodule.Quotient.mk_eq_zero M).mp h0)
  let f : ZMod 2 →ₗ[ZMod 2] ((Fin d → ZMod 2) ⧸ M) := LinearMap.toSpanSingleton (ZMod 2) _ q
  have hker : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    change c • q = 0 at hc
    rcases smul_eq_zero.mp hc with h | h
    · exact h
    · exact absurd h hq
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  let φ : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 := g.comp M.mkQ
  let w : Fin d → ZMod 2 := fun i => φ (Pi.single i 1)
  have hφ : ∀ x : Fin d → ZMod 2, φ x = ∑ i : Fin d, w i * x i := by
    intro x
    have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨w, ?_, ?_⟩
  · rw [← hφ t]
    have h1 : φ t = (g.comp f) 1 := by
      simp [φ, f, LinearMap.toSpanSingleton_apply, q]
    rw [h1, hg]
    rfl
  · intro u hu
    rw [← hφ u]
    have huM : u ∈ M := Submodule.subset_span hu
    simp [φ, (Submodule.Quotient.mk_eq_zero M).mpr huM]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma ncard_biUnion_le_sum {α β : Type*} [Finite α] (s : Finset β) (f : β → Set α) :
    (⋃ b ∈ s, f b).ncard ≤ ∑ b ∈ s, (f b).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    have hun : (⋃ x ∈ insert b s, f x) = f b ∪ (⋃ x ∈ s, f x) := by
      ext a; simp
    rw [hun, Finset.sum_insert hb]
    calc
      (f b ∪ ⋃ x ∈ s, f x).ncard ≤ (f b).ncard + (⋃ x ∈ s, f x).ncard := Set.ncard_union_le _ _
      _ ≤ (f b).ncard + ∑ x ∈ s, (f x).ncard := Nat.add_le_add_left ih _

private lemma card_ksets_containing_pair (q k : ℕ) (u v : Fin q) (huv : u ≠ v) :
    {K : Finset (Fin q) | K.card = k ∧ u ∈ K ∧ v ∈ K}.ncard ≤ (q - 2).choose (k - 2) := by
  classical
  set S : Set (Finset (Fin q)) := {K : Finset (Fin q) | K.card = k ∧ u ∈ K ∧ v ∈ K}
  by_cases hk : k < 2
  · have hemp : S = ∅ := by
      ext K
      simp only [S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hcard hu hv
      have hsub : ({u, v} : Finset (Fin q)) ⊆ K := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hge2 : 2 ≤ K.card := by
        calc 2 = ({u, v} : Finset (Fin q)).card := (Finset.card_pair huv).symm
          _ ≤ K.card := Finset.card_le_card hsub
      omega
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _
  · push_neg at hk
    set U : Finset (Fin q) := Finset.univ \ {u, v}
    have hU_card : U.card = q - 2 := by
      have hsub : ({u, v} : Finset (Fin q)) ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, Finset.card_pair huv]
    let T : Finset (Finset (Fin q)) := U.powersetCard (k - 2)
    have hT_card : T.card = (q - 2).choose (k - 2) := by
      rw [Finset.card_powersetCard, hU_card]
    have hmaps : Set.MapsTo (fun K : Finset (Fin q) => K \ {u, v}) S (T : Set (Finset (Fin q))) := by
      intro K hK
      rcases hK with ⟨hcard, hu, hv⟩
      simp only [T, Finset.mem_coe, Finset.mem_powersetCard]
      constructor
      · intro z hz
        simp only [Finset.mem_sdiff] at hz
        simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact hz.2
      · have hsub : ({u, v} : Finset (Fin q)) ⊆ K := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair huv]
    have hinj : Set.InjOn (fun K : Finset (Fin q) => K \ {u, v}) S := by
      intro K₁ hK₁ K₂ hK₂ heq
      dsimp only at heq
      ext z
      by_cases hzu : z = u
      · subst hzu; exact iff_of_true hK₁.2.1 hK₂.2.1
      · by_cases hzv : z = v
        · subst hzv; exact iff_of_true hK₁.2.2 hK₂.2.2
        · have hznot : z ∉ ({u, v} : Finset (Fin q)) := by simp [hzu, hzv]
          have h1 : z ∈ K₁ \ {u, v} ↔ z ∈ K₁ := by simp [hznot]
          have h2 : z ∈ K₂ \ {u, v} ↔ z ∈ K₂ := by simp [hznot]
          rw [← h1, ← h2, heq]
    calc
      S.ncard ≤ (T : Set (Finset (Fin q))).ncard :=
        Set.ncard_le_ncard_of_injOn _ hmaps hinj (Set.toFinite _)
      _ = T.card := Set.ncard_coe_finset T
      _ = (q - 2).choose (k - 2) := hT_card

end PEqualNP.Outside.L_clb_519_aux

theorem PEqualNP.Outside.L_clb_519 :
  ∀ (q c k a d : ℕ) (v : Fin a → (Fin d → ZMod 2)) (t : Fin d → ZMod 2) (lab : Fin a → Fin q × Fin q),
    (∀ E : Finset (Sym2 (Fin q)),
      {χ : Fin q → Fin c | ∀ i j : Fin q, Sym2.mk i j ∈ E → χ i = χ j}.ncard =
        c ^ Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))).ConnectedComponent) ∧
    (∀ E : Finset (Sym2 (Fin q)), (∀ e ∈ E, ¬ e.IsDiag) →
      E.card ≤ (q - Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))).ConnectedComponent + 1) *
        (q - Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))).ConnectedComponent) / 2 ∧
      (Finset.univ.filter (fun i : Fin q => ∃ e ∈ E, i ∈ e)).card ≤
        2 * (q - Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))).ConnectedComponent)) ∧
    ((∀ j : Fin a, (lab j).1 ≠ (lab j).2) →
      {χ : Fin q → Fin c | t ∉ Submodule.span (ZMod 2)
          (Set.image v {j : Fin a | χ (lab j).1 ≠ χ (lab j).2})}.ncard ≤
        ∑ E ∈ (Finset.univ.filter (fun w : Fin d → ZMod 2 => ∑ i : Fin d, w i * t i = 1)).image
            (fun w : Fin d → ZMod 2 =>
              (Finset.univ.filter (fun j : Fin a => ∑ i : Fin d, w i * v j i = 1)).image
                (fun j : Fin a => Sym2.mk (lab j).1 (lab j).2)),
          c ^ Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))).ConnectedComponent) ∧
    ((∀ j : Fin a, (lab j).1 ≠ (lab j).2) →
      ∀ w : Fin d → ZMod 2, ∑ i : Fin d, w i * t i = 1 →
        {K : Finset (Fin q) | K.card = k ∧ t ∈ Submodule.span (ZMod 2)
            (Set.image v {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K})}.ncard ≤
          (q - Nat.card (SimpleGraph.fromEdgeSet (((Finset.univ.filter
                (fun j : Fin a => ∑ i : Fin d, w i * v j i = 1)).image
                (fun j : Fin a => Sym2.mk (lab j).1 (lab j).2) : Finset (Sym2 (Fin q))) : Set (Sym2 (Fin q)))).ConnectedComponent + 1) *
            (q - Nat.card (SimpleGraph.fromEdgeSet (((Finset.univ.filter
                (fun j : Fin a => ∑ i : Fin d, w i * v j i = 1)).image
                (fun j : Fin a => Sym2.mk (lab j).1 (lab j).2) : Finset (Sym2 (Fin q))) : Set (Sym2 (Fin q)))).ConnectedComponent) / 2 *
            (q - 2).choose (k - 2)) := by
  classical
  intro q c k a d v t lab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E
    exact PEqualNP.Outside.L_clb_519_aux.card_colorings_eq q c E
  · intro E hloopless
    exact PEqualNP.Outside.L_clb_519_aux.edge_and_incident_bounds q E hloopless
  · intro _hlab
    set W_img : Finset (Finset (Sym2 (Fin q))) :=
      (Finset.univ.filter (fun w : Fin d → ZMod 2 => ∑ i : Fin d, w i * t i = 1)).image
        (fun w : Fin d → ZMod 2 =>
          (Finset.univ.filter (fun j : Fin a => ∑ i : Fin d, w i * v j i = 1)).image
            (fun j : Fin a => Sym2.mk (lab j).1 (lab j).2))
    have hsub :
        {χ : Fin q → Fin c | t ∉ Submodule.span (ZMod 2)
            (Set.image v {j : Fin a | χ (lab j).1 ≠ χ (lab j).2})} ⊆
        ⋃ E ∈ W_img, {χ : Fin q → Fin c | ∀ i j : Fin q, Sym2.mk i j ∈ E → χ i = χ j} := by
      intro χ hχ
      simp only [Set.mem_setOf_eq] at hχ
      obtain ⟨w, hwt, hw0⟩ := PEqualNP.Outside.L_clb_519_aux.exists_dual_zmod2 d _ t hχ
      set Ew : Finset (Sym2 (Fin q)) :=
        (Finset.univ.filter (fun j : Fin a => ∑ i : Fin d, w i * v j i = 1)).image
          (fun j : Fin a => Sym2.mk (lab j).1 (lab j).2)
      have hEw : Ew ∈ W_img := by
        simp only [W_img, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨w, hwt, rfl⟩
      rw [Set.mem_iUnion₂]
      refine ⟨Ew, hEw, ?_⟩
      intro i₁ i₂ hmem
      simp only [Ew, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨j, hwj, heq⟩
      have hlab_eq : χ (lab j).1 = χ (lab j).2 := by
        by_contra hne
        have hzero : ∑ i : Fin d, w i * v j i = 0 := hw0 (v j) ⟨j, hne, rfl⟩
        rw [hzero] at hwj
        exact zero_ne_one hwj
      rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
        exact hlab_eq
      · rw [← h1, ← h2]
        exact hlab_eq.symm
    calc
      {χ : Fin q → Fin c | t ∉ Submodule.span (ZMod 2)
          (Set.image v {j : Fin a | χ (lab j).1 ≠ χ (lab j).2})}.ncard
        ≤ (⋃ E ∈ W_img, {χ : Fin q → Fin c | ∀ i j : Fin q, Sym2.mk i j ∈ E → χ i = χ j}).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ∑ E ∈ W_img, {χ : Fin q → Fin c | ∀ i j : Fin q, Sym2.mk i j ∈ E → χ i = χ j}.ncard :=
          PEqualNP.Outside.L_clb_519_aux.ncard_biUnion_le_sum W_img _
      _ = ∑ E ∈ W_img, c ^ Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))).ConnectedComponent := by
          refine Finset.sum_congr rfl (fun E _ => PEqualNP.Outside.L_clb_519_aux.card_colorings_eq q c E)
  · intro hlab w hwt
    set Ew : Finset (Sym2 (Fin q)) :=
      (Finset.univ.filter (fun j : Fin a => ∑ i : Fin d, w i * v j i = 1)).image
        (fun j : Fin a => Sym2.mk (lab j).1 (lab j).2)
    have hloopless : ∀ e ∈ Ew, ¬ e.IsDiag := by
      intro e he
      simp only [Ew, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨j, _, rfl⟩
      rw [Sym2.mk_isDiag_iff]
      exact hlab j
    have hsub :
        {K : Finset (Fin q) | K.card = k ∧ t ∈ Submodule.span (ZMod 2)
            (Set.image v {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K})} ⊆
        ⋃ e ∈ Ew, {K : Finset (Fin q) | K.card = k ∧ ∀ u ∈ e, u ∈ K} := by
      intro K hK
      rcases hK with ⟨hcard, htspan⟩
      have hex : ∃ j : Fin a, ((lab j).1 ∈ K ∧ (lab j).2 ∈ K) ∧ ∑ i : Fin d, w i * v j i = 1 := by
        by_contra hnone
        push_neg at hnone
        let φ : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun x => ∑ i : Fin d, w i * x i
            map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c x => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => by ring) }
        have hle : Submodule.span (ZMod 2) (Set.image v {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K}) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]
          rintro _ ⟨j, hjK, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          change ∑ i : Fin d, w i * v j i = 0
          rcases PEqualNP.Outside.L_clb_519_aux.zmod2_eq_zero_or_one (∑ i : Fin d, w i * v j i) with h0 | h1
          · exact h0
          · exact absurd h1 (hnone j hjK)
        have ht0 : φ t = 0 := LinearMap.mem_ker.mp (hle htspan)
        change ∑ i : Fin d, w i * t i = 0 at ht0
        rw [ht0] at hwt
        exact zero_ne_one hwt
      rcases hex with ⟨j, ⟨hj1, hj2⟩, hwj⟩
      rw [Set.mem_iUnion₂]
      refine ⟨Sym2.mk (lab j).1 (lab j).2, ?_, hcard, ?_⟩
      · simp only [Ew, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, hwj, rfl⟩
      · intro u hu
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
    have hbound_e : ∀ e ∈ Ew,
        {K : Finset (Fin q) | K.card = k ∧ ∀ u ∈ e, u ∈ K}.ncard ≤ (q - 2).choose (k - 2) := by
      intro e he
      have hnd := hloopless e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by
          intro h; apply hnd; subst h; exact Sym2.mk_isDiag_iff.mpr rfl
        have hset : {K : Finset (Fin q) | K.card = k ∧ ∀ z ∈ Sym2.mk u v, z ∈ K} =
            {K : Finset (Fin q) | K.card = k ∧ u ∈ K ∧ v ∈ K} := by
          ext K
          simp only [Set.mem_setOf_eq, Sym2.mem_iff]
          constructor
          · rintro ⟨hc, hall⟩; exact ⟨hc, hall u (Or.inl rfl), hall v (Or.inr rfl)⟩
          · rintro ⟨hc, hu, hv⟩; refine ⟨hc, ?_⟩; rintro z (rfl | rfl) <;> assumption
        rw [hset]
        exact PEqualNP.Outside.L_clb_519_aux.card_ksets_containing_pair q k u v huv
    have hE_bound := (PEqualNP.Outside.L_clb_519_aux.edge_and_incident_bounds q Ew hloopless).1
    calc
      {K : Finset (Fin q) | K.card = k ∧ t ∈ Submodule.span (ZMod 2)
          (Set.image v {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K})}.ncard
        ≤ (⋃ e ∈ Ew, {K : Finset (Fin q) | K.card = k ∧ ∀ u ∈ e, u ∈ K}).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ∑ e ∈ Ew, {K : Finset (Fin q) | K.card = k ∧ ∀ u ∈ e, u ∈ K}.ncard :=
          PEqualNP.Outside.L_clb_519_aux.ncard_biUnion_le_sum Ew _
      _ ≤ ∑ _e ∈ Ew, (q - 2).choose (k - 2) := Finset.sum_le_sum hbound_e
      _ = Ew.card * (q - 2).choose (k - 2) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hE_bound
