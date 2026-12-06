import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2428_aux

private def respects {X J G : Type} (p : J → X → G) (w : J → Equiv.Perm X) :=
  ∀ j x, p j (w j x) = p j x

private abbrev Ensemble {X J G : Type} (p : J → X → G) :=
  {w : J → Equiv.Perm X // respects p w}

private def invariance {X J : Type} (w : J → Equiv.Perm X) (S : Finset X) :=
  ∀ j x, w j x ∈ S ↔ x ∈ S

private def fixed {X J : Type} (w : J → Equiv.Perm X) (x : X) :=
  ∀ j, w j x = x

private def step {X J : Type} (w : J → Equiv.Perm X) (x y : X) :=
  ∃ j, w j x = y ∨ w j y = x

private def coherent {X J : Type} (w : J → Equiv.Perm X) :=
  ∀ x y, Relation.ReflTransGen (step w) x y

private noncomputable def prob {X J G : Type} (p : J → X → G) (Q : Ensemble p → Prop) : ℚ :=
  (Nat.card {w : Ensemble p // Q w} : ℚ)/(Nat.card (Ensemble p) : ℚ)

private theorem prob_congr {X J G : Type} (p : J → X → G) (Q R : Ensemble p → Prop)
    (h : ∀ w, Q w ↔ R w) : prob p Q = prob p R := by
  have h₀ : Q = R := funext (fun w => propext (h w))
  rw [h₀]

private theorem count_as {X : Type} (S : Finset X) (Q : X → Prop) (h : ∀ x, x ∈ S ↔ Q x) :
    Nat.card {x // Q x} = S.card := by
  let e : {x // Q x} ≃ ↥S :=
    { toFun := fun x => ⟨x.val,(h x.val).mpr x.property⟩
      invFun := fun x => ⟨x.val,(h x.val).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

private theorem count_filter {X : Type} [Fintype X] (S : Finset X) (Q : X → Prop)
    [DecidablePred Q] :Nat.card {x // x ∈ S ∧ Q x} = (S.filter Q).card :=
  count_as _ _ (fun x => Finset.mem_filter)

private theorem count_univ {X : Type} [Fintype X] (Q : X → Prop) [DecidablePred Q] :
    Nat.card {x // Q x} = (Finset.univ.filter Q).card :=
  count_as _ _ (by intro x; simp)

private noncomputable def equiv_fibers {X G : Type} (q : X → G) :
    {p : Equiv.Perm X // ∀ x, q (p x) = q x} ≃ (∀ g : G, Equiv.Perm {x // q x = g}) where
  toFun p g := p.val.subtypePerm (fun x => by rw [p.property x])
  invFun v := ⟨(Equiv.sigmaFiberEquiv q).permCongr (Equiv.sigmaCongrRight v),by
    intro x
    exact (v (q x) ⟨x,rfl⟩).property⟩
  left_inv p := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv v := by
    funext g
    apply Equiv.ext
    rintro ⟨x,hx⟩
    subst g
    rfl

private theorem perm_card {X : Type} [Finite X] :
    Nat.card (Equiv.Perm X) = (Nat.card X).factorial := by
  classical
  letI := Fintype.ofFinite X
  simp [Nat.card_eq_fintype_card,Fintype.card_perm]

private theorem all_card {X J G : Type} [Finite X] [Fintype J] [Fintype G]
    (p : J → X → G) :
    Nat.card (Ensemble p) = ∏ j : J, ∏ g : G, (Nat.card {x : X // p j x = g}).factorial := by
  change Nat.card {w : J → Equiv.Perm X // ∀ j x, p j (w j x) = p j x} = _
  rw [Nat.card_congr (@Equiv.subtypePiEquivPi J (fun _ => Equiv.Perm X)
    (fun j b => ∀ x, p j (b x) = p j x)),Nat.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  rw [Nat.card_congr (equiv_fibers (p j)),Nat.card_pi]
  simp_rw [perm_card]

private noncomputable def base_block {X J G : Type} [Fintype X]
    (p : J → X → G) (j : J) (g : G) : Finset X := by
  classical
  exact Finset.univ.filter (fun x => p j x = g)

private theorem mem_base {X J G : Type} [Fintype X] (p : J → X → G) (j : J) (g : G) (x : X) :
    x ∈ base_block p j g ↔ p j x = g := by simp [base_block]

private theorem block_card {X J G : Type} [Fintype X] (p : J → X → G) (j : J) (g : G) :
    Nat.card {x : X // p j x = g} = (base_block p j g).card :=
  count_as _ _ (mem_base p j g)

private noncomputable def inside {X J G : Type} [Fintype X] (p : J → X → G)
    (S : Finset X) (j : J) (g : G) : Finset X := by
  classical
  exact (base_block p j g).filter (· ∈ S)

private theorem mem_inside {X J G : Type} [Fintype X] (p : J → X → G)
    (S : Finset X) (j : J) (g : G) (x : X) :
    x ∈ inside p S j g ↔ p j x = g ∧ x ∈ S := by simp [inside,mem_base]

private noncomputable def denom {X J G : Type} [Fintype X] [Fintype J] [Fintype G]
    (p : J → X → G) (S : Finset X) :=
  ∏ j : J, ∏ g : G, Nat.choose (base_block p j g).card (inside p S j g).card

private theorem denom_pos {X J G : Type} [Fintype X] [Fintype J] [Fintype G]
    (p : J → X → G) (S : Finset X) : 0 < denom p S := by
  unfold denom
  refine Finset.prod_pos (fun j _ => Finset.prod_pos (fun g _ => Nat.choose_pos ?_))
  apply Finset.card_le_card
  intro x hx
  exact (mem_base _ _ _ _).mpr ((mem_inside _ _ _ _ _).mp hx).1

private noncomputable def augment {X J G : Type} (p : J → X → G) (S : Finset X)
    (j : J) (x : X) : G × Bool := by
  classical
  exact (p j x,decide (x ∈ S))

private theorem augment_spec {X J G : Type} (p : J → X → G) (S : Finset X)
    (w : J → Equiv.Perm X) :
    respects (augment p S) w ↔ respects p w ∧ invariance w S := by
  classical
  constructor
  · intro h
    refine ⟨fun j x => congrArg (fun b : G × Bool => b.1) (h j x),?_⟩
    intro j x
    have he := congrArg (fun b : G × Bool => b.2) (h j x)
    exact by simpa only [augment,decide_eq_decide] using he
  · rintro ⟨hp,hS⟩ j x
    apply Prod.ext (hp j x)
    exact by simpa only [augment,decide_eq_decide] using hS j x

private def augment_equiv {X J G : Type} (p : J → X → G) (S : Finset X) :
    {w : Ensemble p // invariance w.val S} ≃ Ensemble (augment p S) where
  toFun w := ⟨w.val.val,(augment_spec p S w.val.val).mpr ⟨w.val.property,w.property⟩⟩
  invFun w := ⟨⟨w.val,((augment_spec p S w.val).mp w.property).1⟩,
    ((augment_spec p S w.val).mp w.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem all_pos {X J G : Type} [Finite X] [Finite J] (p : J → X → G) :
    0 < Nat.card (Ensemble p) := by
  haveI : Nonempty (Ensemble p) := ⟨⟨fun _ => Equiv.refl _,fun _ _ => rfl⟩⟩
  exact Nat.card_pos

private theorem augmented_card {X J G : Type} [Fintype X] [Fintype J] [Fintype G]
    (p : J → X → G) (S : Finset X) :
    Nat.card (Ensemble (augment p S))*denom p S = Nat.card (Ensemble p) := by
  classical
  rw [all_card (augment p S),all_card p]
  unfold denom
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.prod_prod_type,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  let B := base_block p j g
  let I := inside p S j g
  let U := B.filter (· ∉ S)
  have hi : I ⊆ B := Finset.filter_subset _ _
  have hc : I.card + U.card = B.card := by
    change ((B.filter (· ∈ S)).card+ (B.filter (· ∉ S)).card = B.card)
    exact Finset.card_filter_add_card_filter_not (s := B) (· ∈ S)
  have hU : U.card = B.card-I.card := by omega
  have h₁ : Nat.card {x : X // augment p S j x = (g,true)} = I.card := by
    apply count_as
    intro x
    simp [I,mem_inside,augment,Prod.ext_iff]
  have h₂ : Nat.card {x : X // augment p S j x = (g,false)} = U.card := by
    apply count_as
    intro x
    simp [U,mem_base,B,augment,Prod.ext_iff]
  have h := Nat.choose_mul_factorial_mul_factorial (Finset.card_le_card hi)
  rw [Fintype.prod_bool,h₁,h₂,block_card]
  change (I.card.factorial * U.card.factorial) * (B.card.choose I.card) = B.card.factorial
  rw [hU]
  calc
    _ = (B.card.choose I.card) * I.card.factorial * (B.card-I.card).factorial := by ring
    _ = _ := h

private theorem cut_prob {X J G : Type} [Fintype X] [Fintype J] [Fintype G]
    (p : J → X → G) (S : Finset X) :
    prob p (fun w => invariance w.val S) = 1/(denom p S : ℚ) := by
  unfold prob
  rw [Nat.card_congr (augment_equiv p S)]
  have ha : (Nat.card (Ensemble p) : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (all_pos p))
  have hd : (denom p S : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (denom_pos p S))
  apply (div_eq_div_iff ha hd).mpr
  simp only [one_mul]
  exact_mod_cast augmented_card p S

private theorem identical_single {X J : Type} [DecidableEq X] (w : J → Equiv.Perm X) (x : X) :
    invariance w {x} ↔ fixed w x := by
  constructor
  · intro h j
    exact Finset.mem_singleton.mp ((h j x).mpr (Finset.mem_singleton_self _))
  · intro h j y
    simp only [Finset.mem_singleton]
    exact ⟨fun he => (w j).injective (he.trans (h j).symm),fun he => he.symm ▸ h j⟩

private theorem single_prob {X J G : Type} [Fintype X] [Fintype J] [Fintype G]
    (p : J → X → G) (x : X) :
    prob p (fun w => fixed w.val x) =
      (1 : ℚ)/(∏ j : J, ((base_block p j (p j x)).card : ℚ)) := by
  classical
  rw [prob_congr p _ _ (fun w => (identical_single w.val x).symm),cut_prob]
  have hD : denom p {x} = ∏ j : J, (base_block p j (p j x)).card := by
    unfold denom
    apply Finset.prod_congr rfl
    intro j _
    have hI (g : G) : (inside p {x} j g).card = if p j x = g then 1 else 0 := by
      have he : inside p {x} j g = ({x} : Finset X).filter (fun y => p j y = g) := by
        ext y
        rw [mem_inside,Finset.mem_filter,and_comm]
      by_cases hg : p j x = g <;> simp [he,Finset.filter_singleton,hg]
    rw [Finset.prod_eq_single (p j x)]
    · rw [hI,ite_eq_left rfl,Nat.choose_one_right]
    · intro g _ hg
      rw [hI,ite_eq_right (Ne.symm hg),Nat.choose_zero_right]
    · simp
  rw [hD,Nat.cast_prod]

private noncomputable def candidates (X : Type) [Fintype X] : Finset (Finset X) := by
  classical
  exact Finset.univ.filter (fun S => 2 ≤ S.card ∧ 2*S.card ≤ Fintype.card X)

private theorem mem_candidates {X : Type} [Fintype X] (S : Finset X) :
    S ∈ candidates X ↔ 2 ≤ S.card ∧ 2*S.card ≤ Fintype.card X := by simp [candidates]

private theorem nontrivial_cut {X J : Type} [Fintype X]
    (w : J → Equiv.Perm X) (h : ¬ coherent w) :
    ∃ S : Finset X, 0 < S.card ∧ 2*S.card ≤ Fintype.card X ∧ invariance w S := by
  classical
  obtain ⟨x,hx⟩ := not_forall.mp (show ¬ ∀ x, ∀ y, Relation.ReflTransGen (step w) x y from h)
  obtain ⟨y,hn⟩ := not_forall.mp hx
  let U := Finset.univ.filter (fun z => Relation.ReflTransGen (step w) x z)
  have hu (z : X) : z ∈ U ↔ Relation.ReflTransGen (step w) x z := by simp [U]
  have hU : invariance w U := by
    intro j z
    rw [hu,hu]
    exact ⟨fun h => h.tail ⟨j,Or.inr rfl⟩,fun h => h.tail ⟨j,Or.inl rfl⟩⟩
  by_cases hs : 2*U.card ≤ Fintype.card X
  · exact ⟨U,Finset.card_pos.mpr ⟨x,(hu x).mpr .refl⟩,hs,hU⟩
  · refine ⟨Uᶜ,Finset.card_pos.mpr ⟨y,Finset.mem_compl.mpr (fun hh => hn ((hu y).mp hh))⟩,?_,?_⟩
    · rw [Finset.card_compl]
      omega
    · intro j z
      simpa only [Finset.mem_compl] using not_congr (hU j z)

private theorem fixed_disconnect {X J : Type} [Fintype X] (hX : 2 ≤ Fintype.card X)
    (w : J → Equiv.Perm X) (x : X) (hx : fixed w x) : ¬ coherent w := by
  classical
  intro hw
  have h (z : X) : x = z := by
    have hp := hw x z
    induction hp with
    | refl => rfl
    | tail _ hstep ih =>
      rcases hstep with ⟨j,h | h⟩
      · rwa [← ih,hx j] at h
      · exact (w j).injective ((hx j).trans (ih.trans h.symm))
  haveI : Subsingleton X := ⟨fun y z => (h y).symm.trans (h z)⟩
  have hh := Fintype.card_le_one_iff_subsingleton.mpr (show Subsingleton X by infer_instance)
  omega

private theorem tally {Z X : Type} [Fintype Z]
    (S : Finset X) (E : Z → X → Prop) [∀ z x, Decidable (E z x)] :
    (∑ w : Z, (S.filter (E w)).card) = ∑ x ∈ S, Nat.card {w : Z // E w x} := by
  calc
    _ = ∑ w : Z, ∑ x ∈ S, if E w x then (1:ℕ) else 0 := by
      simp only [Finset.sum_boole,Nat.cast_id]
    _ = ∑ x ∈ S, ∑ w : Z, if E w x then (1:ℕ) else 0 := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_boole,Nat.cast_id,count_univ]

private theorem choose_two_lower (n : ℕ) : n ≤ 1+n.choose 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    omega

set_option maxHeartbeats 800000 in
private theorem sandwich {X J G : Type} [Fintype X] [Fintype J] [Fintype G]
    (p : J → X → G) (hX : 4 ≤ Fintype.card X) :
    |prob p (fun w => ¬ coherent w.val) - ∑ x : X, prob p (fun w => fixed w.val x)| ≤
      ∑ S ∈ candidates X, prob p (fun w => invariance w.val S) := by
  classical
  let A := Ensemble p
  letI : Fintype A := Fintype.ofFinite A
  let F (w : A) : Finset X := Finset.univ.filter (fun x => fixed w.val x)
  let U (w : A) := (candidates X).filter (fun S => invariance w.val S)
  let B (w : A) : ℕ := if ¬coherent w.val then 1 else 0
  have hF (w : A) (x : X) : x ∈ F w ↔ fixed w.val x := by simp [F]
  have hu (w : A) : B w ≤ (F w).card+(U w).card := by
    by_cases hw : coherent w.val
    · simp [B,hw]
    rw [show B w = 1 from ite_eq_left hw]
    obtain ⟨S,hS,hhalf,hpres⟩ := nontrivial_cut w.val hw
    by_cases hs : S.card = 1
    · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hs
      have hp : 0 < (F w).card := Finset.card_pos.mpr ⟨x,(hF _ _).mpr ((identical_single w.val x).mp hpres)⟩
      omega
    · have hp : 0 < (U w).card := Finset.card_pos.mpr
        ⟨S,Finset.mem_filter.mpr ⟨(mem_candidates _).mpr ⟨by omega,hhalf⟩,hpres⟩⟩
      omega
  have hl (w : A) : (F w).card ≤ B w+(U w).card := by
    by_cases hw : coherent w.val
    · have he : F w = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact fixed_disconnect (by omega) w.val x ((hF _ _).mp hx) hw
      simp [he]
    rw [show B w = 1 from ite_eq_left hw]
    have he : (F w).powersetCard 2 ⊆ U w := by
      intro S hS
      obtain ⟨hs,hcard⟩ := Finset.mem_powersetCard.mp hS
      refine Finset.mem_filter.mpr ⟨(mem_candidates _).mpr ⟨by omega,by omega⟩,?_⟩
      intro j x
      constructor
      · intro hx
        have hh := (hF _ _).mp (hs hx) j
        have e : w.val j x = x := (w.val j).injective hh
        exact e ▸ hx
      · intro hx
        have hh := (hF _ _).mp (hs hx) j
        rwa [hh]
    have hcard := Finset.card_le_card he
    rw [Finset.card_powersetCard] at hcard
    exact (choose_two_lower _).trans (by omega)
  have hB : (∑ w : A, B w) = Nat.card {w : A // ¬ coherent w.val} := by
    simp only [B,Finset.sum_boole,Nat.cast_id,count_univ]
  have hsumF : (∑ w : A, (F w).card) = ∑ x : X, Nat.card {w : A // fixed w.val x} :=
    tally Finset.univ (fun (w : A) x => fixed w.val x)
  have hsumU : (∑ w : A, (U w).card) = ∑ S ∈ candidates X, Nat.card {w : A // invariance w.val S} :=
    tally (candidates X) (fun (w : A) S => invariance w.val S)
  have hg₁ := Finset.sum_le_sum (s := (Finset.univ : Finset A)) (fun w _ => hu w)
  have hg₂ := Finset.sum_le_sum (s := (Finset.univ : Finset A)) (fun w _ => hl w)
  rw [Finset.sum_add_distrib,hB,hsumF,hsumU] at hg₁ hg₂
  have ha : 0 < (Nat.card A : ℚ) := by exact_mod_cast all_pos p
  have h₁ : prob p (fun w => ¬coherent w.val) ≤
      (∑ x : X, prob p (fun w => fixed w.val x)) +
        ∑ S ∈ candidates X, prob p (fun w => invariance w.val S) := by
    simp only [prob,← Finset.sum_div,← add_div]
    apply (div_le_div_iff_of_pos_right ha).mpr
    exact_mod_cast hg₁
  have h₂ : (∑ x : X, prob p (fun w => fixed w.val x)) ≤
      prob p (fun w => ¬coherent w.val) + ∑ S ∈ candidates X, prob p (fun w => invariance w.val S) := by
    simp only [prob,← Finset.sum_div,← add_div]
    apply (div_le_div_iff_of_pos_right ha).mpr
    exact_mod_cast hg₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private abbrev Sheets (d t : ℕ) := Fin d × Fin t
private abbrev Profile (d t : ℕ) := Fin d → Fin (t+1)

private def lifted {d h u t : ℕ} (p : Fin h → Fin d → Fin u) (j : Fin h) (x : Sheets d t) :=
  p j x.1

private def inject_sheet {d t : ℕ} (i : Fin d) : Fin t ↪ Sheets d t :=
  ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩

private def sheetset {d t : ℕ} (S : Finset (Sheets d t)) (i : Fin d) : Finset (Fin t) :=
  Finset.univ.filter (fun j => (i,j) ∈ S)

private def combine {d t : ℕ} (A : Fin d → Finset (Fin t)) : Finset (Sheets d t) :=
  Finset.univ.biUnion (fun i => (A i).map (inject_sheet i))

private theorem mem_combine {d t : ℕ} (A : Fin d → Finset (Fin t)) (x : Sheets d t) :
    x ∈ combine A ↔ x.2 ∈ A x.1 := by
  obtain ⟨i,j⟩ := x
  rw [combine,Finset.mem_biUnion]
  constructor
  · rintro ⟨k,_,hk⟩
    obtain ⟨z,hz,he⟩ := Finset.mem_map.mp hk
    change (k,z) = (i,j) at he
    cases he
    exact hz
  · exact fun h => ⟨i,Finset.mem_univ _,Finset.mem_map.mpr ⟨j,h,rfl⟩⟩

private def combined_equiv (d t : ℕ) : (Fin d → Finset (Fin t)) ≃ Finset (Sheets d t) where
  toFun := combine
  invFun := sheetset
  left_inv A := by ext i j; simp [sheetset,mem_combine]
  right_inv S := by ext ⟨i,j⟩; simp [mem_combine,sheetset]

private theorem restricted_card {d t : ℕ} (A : Fin d → Finset (Fin t)) (B : Finset (Fin d)) :
    ((combine A).filter (fun x => x.1 ∈ B)).card = ∑ i ∈ B, (A i).card := by
  let f (i : Fin d) := (A i).map (inject_sheet i)
  have hf : ((combine A).filter (fun x => x.1 ∈ B)) = B.biUnion f := by
    ext x
    obtain ⟨i,j⟩ := x
    rw [Finset.mem_filter,mem_combine,Finset.mem_biUnion]
    constructor
    · exact fun ⟨h,h'⟩ => ⟨i,h',Finset.mem_map.mpr ⟨j,h,rfl⟩⟩
    · rintro ⟨k,hk,hm⟩
      obtain ⟨z,hz,he⟩ := Finset.mem_map.mp hm
      change (k,z) = (i,j) at he
      cases he
      exact ⟨hz,hk⟩
  rw [hf,Finset.card_biUnion]
  · simp only [f,Finset.card_map]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hi
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hj
    exact hij (congrArg Prod.fst (hu.trans hv.symm))

private theorem total_card {d t : ℕ} (A : Fin d → Finset (Fin t)) :
    (combine A).card = ∑ i, (A i).card := by
  simpa using restricted_card A Finset.univ

private theorem block_lifted_card {d h u t : ℕ} (p : Fin h → Fin d → Fin u) (j : Fin h) (g : Fin u) :
    (base_block (lifted (t := t) p) j g).card = (base_block p j g).card*t := by
  have hh : base_block (lifted (t := t) p) j g = base_block p j g ×ˢ (Finset.univ : Finset (Fin t)) := by
    ext x
    obtain ⟨i,l⟩ := x
    simp [mem_base,Finset.mem_product,lifted]
  simp only [hh,Finset.card_product,Finset.card_univ,Fintype.card_fin]

private theorem inside_lifted_card {d h u t : ℕ} (p : Fin h → Fin d → Fin u)
    (A : Fin d → Finset (Fin t)) (j : Fin h) (g : Fin u) :
    (inside (lifted p) (combine A) j g).card = ∑ i ∈ base_block p j g, (A i).card := by
  have hh : inside (lifted p) (combine A) j g =
      (combine A).filter (fun x => x.1 ∈ base_block p j g) := by
    ext x
    simp [mem_inside,mem_base,lifted,and_comm]
  rw [hh,restricted_card]

private def shape {d t : ℕ} (A : Fin d → Finset (Fin t)) : Profile d t :=
  fun i => ⟨(A i).card,(Finset.card_le_univ (A i)).trans_lt (by simp)⟩

private def mass {d t : ℕ} (A : Profile d t) : ℕ := ∑ i, (A i).val

private def copies {d t : ℕ} (A : Profile d t) : ℕ := ∏ i, t.choose (A i).val

private noncomputable def prod_blocks {d h u t : ℕ} (p : Fin h → Fin d → Fin u) (A : Profile d t) :=
  ∏ j, ∏ g, Nat.choose ((base_block p j g).card*t) (∑ i ∈ base_block p j g, (A i).val)

private theorem prod_blocks_pos {d h u t : ℕ} (p : Fin h → Fin d → Fin u) (A : Profile d t) :
    0 < prod_blocks p A := by
  unfold prod_blocks
  refine Finset.prod_pos (fun j _ => Finset.prod_pos (fun g _ => Nat.choose_pos ?_))
  calc
    _ ≤ ∑ _i ∈ base_block p j g, t := Finset.sum_le_sum (fun i _ => by have := (A i).isLt; omega)
    _ = _ := by simp

private theorem shape_count {d t : ℕ} (A : Profile d t) :
    Nat.card {U : Fin d → Finset (Fin t) // shape U = A} = copies A := by
  classical
  let e : {U : Fin d → Finset (Fin t) // shape U = A} ≃
      {U : Fin d → Finset (Fin t) // ∀ i, (U i).card = (A i).val} :=
    Equiv.subtypeEquivRight (fun U => ⟨fun h i => congrArg (fun a : Profile d t => (a i).val) h,
      fun h => funext (fun i => Fin.ext (h i))⟩)
  rw [Nat.card_congr e,Nat.card_congr (@Equiv.subtypePiEquivPi (Fin d)
    (fun _ => Finset (Fin t)) (fun i U => U.card = (A i).val)),Nat.card_pi]
  unfold copies
  apply Finset.prod_congr rfl
  intro i _
  rw [count_as ((Finset.univ : Finset (Fin t)).powersetCard (A i).val) _
    (by intro U; simp [Finset.mem_powersetCard]),Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

private noncomputable def feasible {d t : ℕ} : Finset (Profile d t) := by
  classical
  exact Finset.univ.filter (fun A => 2 ≤ mass A ∧ 2*mass A ≤ d*t)

private theorem mem_feasible {d t : ℕ} (A : Profile d t) :
    A ∈ feasible ↔ 2 ≤ mass A ∧ 2*mass A ≤ d*t := by simp [feasible]

private noncomputable def weight {d h u t : ℕ} (p : Fin h → Fin d → Fin u) (A : Profile d t) : ℚ :=
  (copies A : ℚ)/(prod_blocks p A : ℚ)

private theorem weight_nonneg {d h u t : ℕ} (p : Fin h → Fin d → Fin u) (A : Profile d t) :
    0 ≤ weight p A := div_nonneg (by positivity) (by positivity)

private theorem tail_profile {d h u t : ℕ} (p : Fin h → Fin d → Fin u) :
    (∑ S ∈ candidates (Sheets d t), prob (lifted p) (fun w => invariance w.val S)) =
      ∑ A ∈ (feasible : Finset (Profile d t)), weight p A := by
  classical
  let Q := (Finset.univ : Finset (Fin d → Finset (Fin t)))
  have he : ∀ U : Fin d → Finset (Fin t), shape U ∈ feasible ↔ combine U ∈ candidates (Sheets d t) := by
    intro U
    simp only [mem_feasible,mem_candidates,mass,shape,total_card,Fintype.card_prod,Fintype.card_fin]
  calc
    _ = ∑ S : Finset (Sheets d t), if S ∈ candidates (Sheets d t) then
          prob (lifted p) (fun w => invariance w.val S) else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    _ = ∑ U : Fin d → Finset (Fin t), if combine U ∈ candidates (Sheets d t) then
          prob (lifted p) (fun w => invariance w.val (combine U)) else 0 :=
      (Equiv.sum_comp (combined_equiv d t) _).symm
    _ = ∑ U ∈ Q.filter (fun U => shape U ∈ feasible), 1/(prod_blocks p (shape U) : ℚ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro U _
      by_cases hU : shape U ∈ feasible
      · rw [ite_eq_left ((he U).mp hU),ite_eq_left hU,cut_prob]
        have hd : denom (lifted p) (combine U) = prod_blocks p (shape U) := by
          unfold denom prod_blocks
          simp only [block_lifted_card,inside_lifted_card,shape]
        rw [hd]
      · rw [ite_eq_right (fun h => hU ((he U).mpr h)),ite_eq_right hU]
    _ = ∑ A ∈ feasible, ∑ U ∈ Q.filter (fun U => shape U = A), 1/(prod_blocks p (shape U) : ℚ) :=
      (Finset.sum_fiberwise_eq_sum_filter Q feasible shape _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      have hs : (Q.filter (fun U => shape U = A)).card = copies A := by
        rw [← count_univ,shape_count]
      have hterm (U : Fin d → Finset (Fin t)) (hu : U ∈ Q.filter (fun U => shape U = A)) :
          (1 : ℚ)/(prod_blocks p (shape U) : ℚ) = 1/(prod_blocks p A : ℚ) := by
        rw [(Finset.mem_filter.mp hu).2]
      rw [Finset.sum_congr rfl hterm,Finset.sum_const,nsmul_eq_mul,hs,weight]
      ring

private theorem singles_exact {d h u t : ℕ} (p : Fin h → Fin d → Fin u) (ht : 0 < t)
    (hh : 1 ≤ h) :
    (∑ x : Sheets d t, prob (lifted p) (fun w => fixed w.val x)) =
      (∑ i : Fin d, (1:ℚ)/(∏ j, ((base_block p j (p j i)).card : ℚ))) / (t : ℚ)^(h-1) := by
  have ht₀ : (0 : ℚ) < t := by exact_mod_cast ht
  rw [Fintype.sum_prod_type,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [single_prob,show ∀ j (z : Fin t), lifted p j (i,z) = p j i from fun _ _ => rfl,
    block_lifted_card,Nat.cast_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hPow : (t : ℚ)^h = (t : ℚ)^(h-1)*(t : ℚ) := by
    rw [← pow_succ]
    congr 1
    omega
  have hD : (∏ j, ((base_block p j (p j i)).card : ℚ)) ≠ 0 := by
    apply ne_of_gt
    refine Finset.prod_pos (fun j _ => ?_)
    have hc : 0 < (base_block p j (p j i)).card := Finset.card_pos.mpr ⟨i,(mem_base p j _ i).mpr rfl⟩
    exact_mod_cast hc
  rw [hPow]
  field_simp

private theorem choose_add_lower (a b i j : ℕ) :
    a.choose i * b.choose j ≤ (a+b).choose (i+j) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _) (show (i,j) ∈ Finset.HasAntidiagonal.antidiagonal (i+j) by simp)

private theorem choose_many {I : Type} (S : Finset I) (f : I → ℕ) (t : ℕ) :
    (∏ x ∈ S, t.choose (f x)) ≤ (S.card*t).choose (∑ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,Finset.card_insert_of_notMem ha,Nat.add_mul,one_mul]
    exact (Nat.mul_le_mul_left _ ih).trans (by simpa only [Nat.add_comm (S.card*t) t] using
      (choose_add_lower t (S.card*t) (f a) (∑ x ∈ S, f x)))

private theorem copies_pos {d t : ℕ} (A : Profile d t) : 0 < copies A :=
  Finset.prod_pos (fun i _ => Nat.choose_pos (by have := (A i).isLt; omega))

private theorem packed_lower {d h u t : ℕ} (p : Fin h → Fin d → Fin u) (A : Profile d t) :
    (copies A)^h ≤ prod_blocks p A := by
  classical
  have hpow : (copies A)^h = ∏ _ : Fin h, copies A := by simp
  rw [hpow]
  unfold prod_blocks
  apply Finset.prod_le_prod'
  intro j _
  unfold copies
  have he : (∏ i : Fin d, t.choose (A i).val) =
      ∏ g : Fin u, ∏ i ∈ base_block p j g, t.choose (A i).val := by
    have hB (g : Fin u) : base_block p j g = Finset.univ.filter (fun i => p j i = g) := by
      ext i
      simp only [mem_base,Finset.mem_filter,Finset.mem_univ,true_and]
    symm
    simp_rw [hB]
    simpa only [Finset.mem_univ,Finset.filter_true] using Finset.prod_fiberwise_eq_prod_filter
      (Finset.univ : Finset (Fin d)) (Finset.univ : Finset (Fin u)) (p j) (fun i => t.choose (A i).val)
  rw [he]
  exact Finset.prod_le_prod' (fun g _ => choose_many (base_block p j g) (fun i => (A i).val) t)

private def Phi (t a : ℕ) (k : Fin (t+1)) : ℚ :=
  1/(t.choose k.val : ℚ)^a

private theorem choose_pos_fin {t : ℕ} (k : Fin (t+1)) : 0 < (t.choose k.val : ℚ) := by
  exact_mod_cast Nat.choose_pos (show k.val ≤ t by have := k.isLt; omega)

private theorem phi_nonneg (t a : ℕ) (k : Fin (t+1)) : 0 ≤ Phi t a k := by
  unfold Phi
  exact one_div_nonneg.mpr (le_of_lt (pow_pos (choose_pos_fin k) _))

private theorem profile_product {d h u t : ℕ} (p : Fin h → Fin d → Fin u)
    (hh : 1 ≤ h) (A : Profile d t) :
    weight p A ≤ ∏ i, Phi t (h-1) (A i) := by
  have hp : 0 < (copies A : ℚ) := by exact_mod_cast copies_pos A
  have hd : 0 < (prod_blocks p A : ℚ) := by exact_mod_cast prod_blocks_pos p A
  have he : (∏ i, Phi t (h-1) (A i)) = 1/(copies A : ℚ)^(h-1) := by
    simp only [Phi,copies,Nat.cast_prod,one_div,← Finset.prod_inv_distrib,← Finset.prod_pow]
  rw [he,weight]
  apply (div_le_div_iff₀ hd (pow_pos hp _)).mpr
  simp only [one_mul,← pow_succ']
  rw [show h-1+1=h by omega]
  exact_mod_cast packed_lower p A

private theorem choose_half (n k : ℕ) :
    ∀ l ≤ k, k ≤ n/2 → n.choose l ≤ n.choose k := by
  induction k with
  | zero =>
    intro l hl _
    have he : l = 0 := by omega
    simp [he]
  | succ k ih =>
    intro l hl hk
    by_cases he : l = k+1
    · simp [he]
    exact (ih l (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem choose_inside {n k l : ℕ} (hk : l ≤ k) (hl : k+l ≤ n) :
    n.choose l ≤ n.choose k := by
  by_cases hm : k ≤ n/2
  · exact choose_half n k l hk hm
  · rw [← Nat.choose_symm (show k ≤ n by omega)]
    exact choose_half n (n-k) l (by omega) (by omega)

private theorem choose_power_lower {n k l : ℕ} {v : ℚ} (h₀ : 0 ≤ v)
    (hv : v ≤ (n+1-l : ℕ)) (hk : l ≤ k) (hl : k+l ≤ n) :
    v^l / (l.factorial : ℚ) ≤ (n.choose k : ℚ) :=
  (div_le_div_of_nonneg_right (pow_le_pow_left₀ h₀ hv _) (by positivity)).trans
    ((Nat.pow_le_choose (α := ℚ) l n).trans (by exact_mod_cast choose_inside hk hl))

private abbrev endp {t : ℕ} (k : Fin (t+1)) := k.val=0 ∨ k.val=t
private abbrev rim {t : ℕ} (k : Fin (t+1)) := k.val=1 ∨ k.val=t-1
private abbrev middle {t : ℕ} (k : Fin (t+1)) := 2 ≤ k.val ∧ k.val+2 ≤ t
private abbrev near {t : ℕ} (k : Fin (t+1)) := k.val ≤ 1 ∨ t-1 ≤ k.val
private abbrev inner {t : ℕ} (k : Fin (t+1)) := 0 < k.val ∧ k.val < t

private def Psi (t a : ℕ) (k : Fin (t+1)) : ℚ :=
  if middle k then (t : ℚ)^(2*a)*Phi t a k else 0

private def Xi (t a : ℕ) (k : Fin (t+1)) : ℚ :=
  if inner k then (t : ℚ)^a*Phi t a k else 0

private def Eta (t : ℕ) (k : Fin (t+1)) : ℚ :=
  if near k then 1 else 0

private theorem psi_nonneg (t a : ℕ) (k : Fin (t+1)) : 0 ≤ Psi t a k := by
  unfold Psi
  split
  · exact mul_nonneg (by positivity) (phi_nonneg _ _ _)
  · rfl

private theorem xi_nonneg (t a : ℕ) (k : Fin (t+1)) : 0 ≤ Xi t a k := by
  unfold Xi
  split
  · exact mul_nonneg (by positivity) (phi_nonneg _ _ _)
  · rfl

private theorem eta_nonneg (t : ℕ) (k : Fin (t+1)) : 0 ≤ Eta t k := by
  unfold Eta
  split <;> norm_num

private theorem count_values {t : ℕ} (P : Fin (t+1) → Prop) [DecidablePred P] (S : Finset ℕ)
    (hc : ∀ k, P k → k.val ∈ S) :
    (Finset.univ.filter P).card ≤ S.card := by
  apply Finset.card_le_card_of_injOn Fin.val
  · intro k hk
    exact hc _ (Finset.mem_filter.mp hk).2
  · exact Fin.val_injective.injOn

private theorem pair_upper (x y : ℕ) : ({x,y} : Finset ℕ).card ≤ 2 :=
  (Finset.card_insert_le x {y}).trans (by simp)

private theorem indicator (t : ℕ) (P : Fin (t+1) → Prop) [DecidablePred P] (c : ℚ) :
    (∑ k : Fin (t+1), if P k then c else 0) = ((Finset.univ.filter P).card : ℚ)*c := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

private theorem phi_le_one (t a : ℕ) (k : Fin (t+1)) : Phi t a k ≤ 1 := by
  rw [Phi,div_le_iff₀ (pow_pos (choose_pos_fin k) _),one_mul]
  have he : (1 : ℚ) ≤ (t.choose k.val : ℚ) := by
    exact_mod_cast (Nat.choose_pos (show k.val ≤ t by have := k.isLt; omega))
  exact one_le_pow₀ he

private theorem phi_inner (t a : ℕ) (ha : 1 ≤ a) (k : Fin (t+1)) (hk : inner k) :
    Phi t a k ≤ 1/(t : ℚ) := by
  have ht : (0 : ℚ) < t := by exact_mod_cast (show 0 < t by omega)
  have hc : t ≤ t.choose k.val := by
    simpa only [Nat.choose_one_right] using choose_inside (n := t) (k := k.val) (l := 1) (by omega) (by omega)
  apply one_div_le_one_div_of_le ht
  have h : (1 : ℚ) ≤ (t.choose k.val : ℚ) := by
    exact_mod_cast (show 1 ≤ t.choose k.val by omega)
  calc
    _ ≤ (t.choose k.val : ℚ) := by exact_mod_cast hc
    _ = (t.choose k.val : ℚ)^1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ h ha

private theorem phi_sum (t a : ℕ) (ht : 6 ≤ t) (ha : 1 ≤ a) :
    (∑ k : Fin (t+1), Phi t a k) ≤ 4 := by
  have hc : (Finset.univ.filter (@endp t)).card ≤ 2 :=
    (count_values _ {0,t} (by intro k h; simpa only [Finset.mem_insert,Finset.mem_singleton] using h)).trans
      (pair_upper 0 t)
  have hq : (0 : ℚ) < t := by exact_mod_cast (show 0<t by omega)
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hu : (t+1 : ℚ)*(1/(t : ℚ)) ≤ 2 := by rw [mul_one_div,div_le_iff₀ hq]; linarith
  have hs : (∑ k : Fin (t+1), if endp k then (1:ℚ) else 0) ≤ 2 := by
    rw [indicator,mul_one]
    exact_mod_cast hc
  calc
    _ ≤ ∑ k : Fin (t+1), ((if endp k then (1:ℚ) else 0) + 1/(t : ℚ)) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases h : endp k
      · rw [ite_eq_left h]
        exact (phi_le_one t a k).trans (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right h,zero_add]
        have hk := k.isLt
        exact phi_inner t a ha k (by omega)
    _ = (∑ k : Fin (t+1), if endp k then (1:ℚ) else 0) + (t+1 : ℚ)*(1/(t : ℚ)) := by
      simp [Finset.sum_add_distrib,nsmul_eq_mul]
    _ ≤ _ := by linarith

private theorem psi_at_two (t a : ℕ) (ht : 6 ≤ t) (k : Fin (t+1)) (hk : middle k) :
    Psi t a k ≤ (8 : ℚ)^a := by
  have hhalf : (t : ℚ)/2 ≤ (t+1-2 : ℕ) := by
    have h : t+1-2 = t-1 := by omega
    rw [h,Nat.cast_sub (by omega)]
    push_cast
    have : (6:ℚ) ≤ t := by exact_mod_cast ht
    linarith
  have he := choose_power_lower (n := t) (k := k.val) (l := 2) (by positivity) hhalf hk.1 hk.2
  norm_num at he
  have hh : (t : ℚ)^2 ≤ 8*(t.choose k.val : ℚ) := by nlinarith
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ (t : ℚ)^2) hh a
  rw [← pow_mul,mul_pow] at hl
  rw [Psi,ite_eq_left hk,Phi,mul_one_div,div_le_iff₀ (pow_pos (choose_pos_fin k) _)]
  exact hl

private theorem psi_inside (t a : ℕ) (ht : 6 ≤ t) (ha : 1 ≤ a) (k : Fin (t+1))
    (hk : 3 ≤ k.val ∧ k.val+3 ≤ t) :
    Psi t a k ≤ (48 : ℚ)^a/(t : ℚ) := by
  have hhalf : (t : ℚ)/2 ≤ (t+1-3 : ℕ) := by
    rw [show t+1-3 = t-2 by omega,Nat.cast_sub (by omega)]
    push_cast
    have : (6:ℚ) ≤ t := by exact_mod_cast ht
    linarith
  have he := choose_power_lower (n := t) (k := k.val) (l := 3) (by positivity) hhalf hk.1 hk.2
  norm_num at he
  have hh : (t : ℚ)^3 ≤ 48*(t.choose k.val : ℚ) := by nlinarith
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ (t : ℚ)^3) hh a
  rw [← pow_mul,mul_pow] at hl
  have h1 : (1 : ℚ) ≤ t := by exact_mod_cast (show 1≤t by omega)
  have hq : (0 : ℚ) < t := by exact_mod_cast (show 0<t by omega)
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hta : (t : ℚ) ≤ (t : ℚ)^a := by simpa only [pow_one] using pow_le_pow_right₀ (a := (t : ℚ)) h1 ha
  rw [Psi,ite_eq_left (show middle k by omega),Phi,mul_one_div]
  apply (div_le_div_iff₀ (pow_pos (choose_pos_fin k) _) hq).mpr
  calc
    _ ≤ (t : ℚ)^(2*a)*(t : ℚ)^a := mul_le_mul_of_nonneg_left hta (by positivity)
    _ = (t : ℚ)^(3*a) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := hl

private def boundPsi (a : ℕ) := 2*8^a + 2*48^a

private theorem psi_sum (t a : ℕ) (ht : 6 ≤ t) (ha : 1 ≤ a) :
    (∑ k : Fin (t+1), Psi t a k) ≤ (boundPsi a : ℚ) := by
  let E (k : Fin (t+1)) := k.val=2 ∨ k.val=t-2
  have hc : (Finset.univ.filter E).card ≤ 2 :=
    (count_values _ {2,t-2} (by intro k h; simpa [E] using h)).trans (pair_upper 2 (t-2))
  have hq : (0 : ℚ) < t := by exact_mod_cast (show 0<t by omega)
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hw : (∑ k : Fin (t+1), if E k then (8:ℚ)^a else 0) ≤ 2*(8:ℚ)^a := by
    rw [indicator]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have hcst : (t+1 : ℚ)*((48:ℚ)^a/(t : ℚ)) ≤ 2*(48:ℚ)^a := by
    have hu : (t+1 : ℚ)/(t : ℚ) ≤ 2 := by rw [div_le_iff₀ hq]; linarith
    calc
      _ = ((t+1 : ℚ)/(t : ℚ))*(48:ℚ)^a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity)
  calc
    _ ≤ ∑ k : Fin (t+1), ((if E k then (8:ℚ)^a else 0) + (48:ℚ)^a/(t : ℚ)) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : middle k
      · by_cases he : E k
        · rw [ite_eq_left he]
          exact (psi_at_two t a ht k hk).trans (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right he,zero_add]
          dsimp [E] at he
          exact psi_inside t a ht ha k (by omega)
      · rw [Psi,ite_eq_right hk]
        exact add_nonneg (by split <;> positivity) (by positivity)
    _ = (∑ k : Fin (t+1), if E k then (8:ℚ)^a else 0) + (t+1 : ℚ)*((48:ℚ)^a/(t : ℚ)) := by
      simp [Finset.sum_add_distrib,nsmul_eq_mul]
    _ ≤ _ := by push_cast [boundPsi]; linarith

private theorem xi_sum (t a : ℕ) (ht : 6 ≤ t) (ha : 1 ≤ a) :
    (∑ k : Fin (t+1), Xi t a k) ≤ ((2+boundPsi a : ℕ) : ℚ) := by
  have hc : (Finset.univ.filter (@rim t)).card ≤ 2 :=
    (count_values _ {1,t-1} (by intro k h; simpa using h)).trans (pair_upper 1 (t-1))
  have hr : (∑ k : Fin (t+1), if rim k then (1:ℚ) else 0) ≤ 2 := by
    rw [indicator,mul_one]
    exact_mod_cast hc
  have ht₁ : (1 : ℚ) ≤ t := by exact_mod_cast (show 1≤t by omega)
  have ht₀ : (0 : ℚ) < t := by exact_mod_cast (show 0<t by omega)
  have hs := psi_sum t a ht ha
  calc
    _ ≤ ∑ k : Fin (t+1), ((if rim k then (1:ℚ) else 0) + Psi t a k) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hi : inner k
      · by_cases hm : middle k
        · rw [Xi,ite_eq_left hi,Psi,ite_eq_left hm]
          have hp := pow_le_pow_right₀ (a := (t : ℚ)) ht₁ (show a≤2*a by omega)
          exact (mul_le_mul_of_nonneg_right hp (phi_nonneg _ _ _)).trans (le_add_of_nonneg_left (by positivity))
        · have hR : rim k := by omega
          have hC : t.choose k.val = t := by
            rcases hR with hR | hR
            · rw [hR,Nat.choose_one_right]
            · rw [hR,Nat.choose_symm (show 1≤t by omega),Nat.choose_one_right]
          rw [Xi,ite_eq_left hi,ite_eq_left hR,Phi,hC,mul_one_div,div_self (ne_of_gt (pow_pos ht₀ _))]
          linarith [psi_nonneg t a k]
      · rw [Xi,ite_eq_right hi]
        exact add_nonneg (by positivity) (psi_nonneg _ _ _)
    _ = _ + _ := Finset.sum_add_distrib
    _ ≤ _ := by push_cast; linarith

private theorem eta_sum (t : ℕ) (ht : 6 ≤ t) :
    (∑ k : Fin (t+1), Eta t k) ≤ 4 := by
  have he : ({0,1,t-1,t} : Finset ℕ).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (pair_upper _ _) _)) _)
  have hc : (Finset.univ.filter (@near t)).card ≤ 4 := (count_values _ {0,1,t-1,t} (by
    intro k h
    have hk := k.isLt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega)).trans he
  simp only [Eta]
  rw [indicator,mul_one]
  exact_mod_cast hc

private def K (d a : ℕ) := d+2*a

private theorem crossed_types {d h u t : ℕ} (p : Fin h → Fin d → Fin u) (A : Profile d t)
    (ht : 6 ≤ t)
    (hconn : ∀ x y, Relation.ReflTransGen (fun i k => ∃ j, p j i = p j k) x y)
    (hn : ∀ i, near (A i)) (lo : ∃ i, (A i).val ≤ 1) (hi : ∃ i, t-1 ≤ (A i).val) :
    ∃ j i k, p j i = p j k ∧ (A i).val ≤ 1 ∧ t-1 ≤ (A k).val := by
  obtain ⟨x,hx⟩ := lo
  obtain ⟨y,hy⟩ := hi
  by_contra h
  have hp := hconn x y
  have hk : (A y).val ≤ 1 := by
    clear hy
    induction hp with
    | refl => exact hx
    | @tail v w _ he ih =>
      obtain ⟨j,hj⟩ := he
      rcases hn w with hw | hw
      · exact hw
      · exact (h ⟨j,v,w,hj,ih,hw⟩).elim
  omega

private theorem no_two_low {d t : ℕ} (A : Profile d t) (ht : 6 ≤ t)
    (hsize : 2 ≤ mass A)
    (hn : ∀ i, near (A i)) (h₂ : ¬ ∃ i j, i ≠ j ∧ inner (A i) ∧ inner (A j)) :
    ∃ i, t-1 ≤ (A i).val := by
  classical
  by_contra! hh
  have hl (i : Fin d) : (A i).val ≤ 1 := (hn i).resolve_right (by have := hh i; omega)
  by_cases h₁ : ∃ i, 0 < (A i).val
  · obtain ⟨i,hi⟩ := h₁
    have hc : mass A = (A i).val := by
      unfold mass
      refine Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)
      by_contra! hj
      exact h₂ ⟨j,i,hji,⟨by omega,by have := hl j; omega⟩,⟨hi,by have := hl i; omega⟩⟩
    have := hl i
    omega
  · have hf (i : Fin d) : (A i).val = 0 := by
      have hn := not_exists.mp h₁ i
      omega
    simp only [mass,hf,Finset.sum_const_zero] at hsize
    omega

private theorem not_all_high {d t : ℕ} (hd : 0 < d) (ht : 6 ≤ t) (A : Profile d t)
    (hsize : 2*mass A ≤ d*t) (hn : ∀ i, near (A i)) : ∃ i, (A i).val ≤ 1 := by
  by_contra! hl
  have hh (i : Fin d) : t-1 ≤ (A i).val := (hn i).resolve_left (by have := hl i; omega)
  have hmass : d*(t-1) ≤ mass A := by
    unfold mass
    calc
      _ = ∑ _i : Fin d, (t-1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hh i)
  have hc : d*(2*(t-1)) ≤ d*t := calc
    _ = 2*(d*(t-1)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 2 hmass).trans hsize
  exact (not_lt_of_ge hc) (Nat.mul_lt_mul_of_pos_left (by omega) hd)

private theorem near_choose {t : ℕ} (ht : 6 ≤ t) (k : Fin (t+1)) (h : near k) :
    t.choose k.val ≤ t := by
  have hk := k.isLt
  have hn : k.val=0 ∨ k.val=1 ∨ k.val=t-1 ∨ k.val=t := by omega
  rcases hn with h₀ | h₁ | h₂ | h₃
  · simp [h₀]; omega
  · simp [h₁]
  · rw [h₂,Nat.choose_symm (show 1≤t by omega),Nat.choose_one_right]
  · simp [h₃]; omega

private theorem mixed_bound {d h u t : ℕ} (p : Fin h → Fin d → Fin u) (a : ℕ)
    (ht : 6 ≤ t) (hT : K d a+1 ≤ t) (A : Profile d t) (hn : ∀ i, near (A i))
    (hm : ∃ j i k, p j i = p j k ∧ (A i).val ≤ 1 ∧ t-1 ≤ (A k).val) :
    weight p A * (t : ℚ)^(2*a) ≤ ((K d a).factorial : ℚ) := by
  classical
  obtain ⟨j,i,k,hcol,hi,hk⟩ := hm
  let g := p j i
  let B := base_block p j g
  let n := B.card*t
  let m := ∑ l ∈ B, (A l).val
  have hbi : i ∈ B := (mem_base p j g i).mpr rfl
  have hbk : k ∈ B := (mem_base p j g k).mpr hcol.symm
  have htA (i : Fin d) : (A i).val ≤ t := by have := (A i).isLt; omega
  have hm1 : t-1 ≤ m := hk.trans
    (Finset.single_le_sum (f := fun l => (A l).val) (fun _ _ => Nat.zero_le _) hbk)
  have he : n = m + ∑ l ∈ B, (t-(A l).val) := by
    calc
      _ = ∑ _l ∈ B, t := by simp [n]
      _ = ∑ l ∈ B, ((A l).val+(t-(A l).val)) := Finset.sum_congr rfl
        (fun l _ => (Nat.add_sub_of_le (htA l)).symm)
      _ = _ := Finset.sum_add_distrib
  have hm2 : t-1 ≤ n-m := by
    have hb : t-(A i).val ≤ ∑ l ∈ B, (t-(A l).val) :=
      Finset.single_le_sum (f := fun l => t-(A l).val) (fun _ _ => Nat.zero_le _) hbi
    omega
  have hN : t ≤ n+1-K d a := by omega
  have hnb : (t : ℚ)^(K d a)/((K d a).factorial : ℚ) ≤ (n.choose m : ℚ) :=
    choose_power_lower (by positivity) (by exact_mod_cast hN) (by omega) (by omega)
  let T (j' : Fin h) (g' : Fin u) :=
    (((base_block p j' g').card)*t).choose (∑ i ∈ base_block p j' g', (A i).val)
  have hTpos (j' : Fin h) (g' : Fin u) : 1 ≤ T j' g' := by
    apply Nat.choose_pos
    calc
      _ ≤ ∑ _i ∈ base_block p j' g', t := Finset.sum_le_sum (fun i _ => htA i)
      _ = _ := by simp
  have hd : n.choose m ≤ prod_blocks p A := calc
    _ = T j g := rfl
    _ ≤ ∏ g' : Fin u, T j g' := Finset.single_le_prod (fun g' _ => hTpos j g') (Finset.mem_univ g)
    _ ≤ ∏ j' : Fin h, ∏ g' : Fin u, T j' g' :=
      Finset.single_le_prod (fun j' _ => Finset.one_le_prod (fun g' _ => hTpos j' g')) (Finset.mem_univ j)
  have hC : (copies A : ℚ) ≤ (t : ℚ)^d := by
    exact_mod_cast (calc
      copies A ≤ ∏ _i : Fin d, t := Finset.prod_le_prod' (fun i _ => near_choose ht (A i) (hn i))
      _ = t^d := by simp)
  have hp : 0 < (prod_blocks p A : ℚ) := by exact_mod_cast prod_blocks_pos p A
  have hf : 0 < ((K d a).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos (K d a)
  have h₁ := hnb.trans (show (n.choose m : ℚ) ≤ (prod_blocks p A : ℚ) by exact_mod_cast hd)
  rw [div_le_iff₀ hf] at h₁
  rw [weight,div_mul_eq_mul_div,div_le_iff₀ hp]
  calc
    _ ≤ (t : ℚ)^d * (t : ℚ)^(2*a) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (t : ℚ)^(K d a) := (pow_add ..).symm
    _ ≤ _ := by simpa [mul_comm] using h₁

private def Jcost (a : ℕ) := max 4 (2+boundPsi a)

private def allowance (d a : ℕ) :=
  d*(Jcost a)^d + d*d*(Jcost a)^d + (K d a).factorial*4^d

private def M₁ {d t : ℕ} (a : ℕ) (A : Profile d t) (i : Fin d) : ℚ :=
  ∏ j, if j=i then Psi t a (A j) else Phi t a (A j)

private def M₂ {d t : ℕ} (a : ℕ) (A : Profile d t) (i j : Fin d) : ℚ :=
  if i=j then 0 else ∏ k, if k=i ∨ k=j then Xi t a (A k) else Phi t a (A k)

private def M₃ {d t : ℕ} (A : Profile d t) : ℚ :=
  ∏ k, Eta t (A k)

private theorem M₁_nonneg {d t : ℕ} (a : ℕ) (A : Profile d t) (i : Fin d) :
    0 ≤ M₁ a A i := by
  unfold M₁
  apply Finset.prod_nonneg
  intro j _
  split
  · exact psi_nonneg _ _ _
  · exact phi_nonneg _ _ _

private theorem M₂_nonneg {d t : ℕ} (a : ℕ) (A : Profile d t) (i j : Fin d) :
    0 ≤ M₂ a A i j := by
  unfold M₂
  split
  · rfl
  apply Finset.prod_nonneg
  intro k _
  split
  · exact xi_nonneg _ _ _
  · exact phi_nonneg _ _ _

private theorem M₃_nonneg {d t : ℕ} (A : Profile d t) : 0 ≤ M₃ A :=
  Finset.prod_nonneg (fun _ _ => eta_nonneg _ _)

private theorem M₁_scale {d t : ℕ} (a : ℕ) (A : Profile d t) (i : Fin d) (hi : middle (A i)) :
    M₁ a A i = (t : ℚ)^(2*a)*∏ j, Phi t a (A j) := by
  let X := (t : ℚ)^(2*a)
  have h (j : Fin d) : (if j=i then Psi t a (A j) else Phi t a (A j)) =
      (if j=i then X else 1)*Phi t a (A j) := by
    by_cases hj : j=i
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,Psi,ite_eq_left hi]
    · simp [hj]
  unfold M₁
  simp_rw [h,Finset.prod_mul_distrib]
  have he : (∏ j : Fin d, if j = i then X else 1) = X := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [he]

private theorem M₂_scale {d t : ℕ} (a : ℕ) (A : Profile d t)
    (i j : Fin d) (hne : i ≠ j) (hi : inner (A i)) (hj : inner (A j)) :
    M₂ a A i j = (t : ℚ)^(2*a)*∏ k, Phi t a (A k) := by
  let X := (t : ℚ)^a
  have h (k : Fin d) : (if k=i ∨ k=j then Xi t a (A k) else Phi t a (A k)) =
      (if k=i ∨ k=j then X else 1)*Phi t a (A k) := by
    by_cases hk : k=i ∨ k=j
    · have hK : inner (A k) := hk.elim (fun h => h.symm ▸ hi) (fun h => h.symm ▸ hj)
      rw [ite_eq_left hk,ite_eq_left hk,Xi,ite_eq_left hK]
    · simp [hk]
  unfold M₂
  rw [ite_eq_right hne]
  simp_rw [h,Finset.prod_mul_distrib]
  let G (k : Fin d) := if k=i ∨ k=j then X else 1
  have he : (∏ k : Fin d, G k) = X*X := by
    rw [← Finset.prod_erase_mul Finset.univ G (Finset.mem_univ i)]
    have he' : (∏ k ∈ (Finset.univ.erase i), G k) = G j := by
      apply Finset.prod_eq_single j
      · intro k hk hk'
        simp [G,Finset.ne_of_mem_erase hk,hk']
      · intro hc
        exact (hc (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩)).elim
    simp [he',G]
  change (∏ k : Fin d, G k)*(∏ k, Phi t a (A k)) = _
  rw [he,← pow_add,show a+a=2*a by omega]

private theorem dominate {d h u t : ℕ} (p : Fin h → Fin d → Fin u) (a : ℕ)
    (ha : a = h-1) (hh : 2 ≤ h) (hd : 0 < d) (ht : 6 ≤ t) (hT : K d a+1 ≤ t)
    (conn : ∀ x y, Relation.ReflTransGen (fun i k => ∃ j, p j i = p j k) x y)
    (A : Profile d t) (hA : A ∈ feasible) :
    weight p A * (t : ℚ)^(2*a) ≤ (∑ i, M₁ a A i) + (∑ i, ∑ j, M₂ a A i j) +
      ((K d a).factorial : ℚ)*M₃ A := by
  classical
  have hp : weight p A * (t : ℚ)^(2*a) ≤ (t : ℚ)^(2*a)*∏ i, Phi t a (A i) := by
    rw [mul_comm (weight p A)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [ha]
    exact profile_product p (by omega) A
  have h₁ : 0 ≤ ∑ i, M₁ a A i := Finset.sum_nonneg (fun _ _ => M₁_nonneg ..)
  have h₂ : 0 ≤ ∑ i, ∑ j, M₂ a A i j := Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => M₂_nonneg ..))
  have h₃ : 0 ≤ ((K d a).factorial : ℚ)*M₃ A := mul_nonneg (by positivity) (M₃_nonneg A)
  by_cases hm : ∃ i, middle (A i)
  · obtain ⟨i,hi⟩ := hm
    rw [← M₁_scale a A i hi] at hp
    have h := Finset.single_le_sum (f := fun i => M₁ a A i)
      (fun _ _ => M₁_nonneg ..) (Finset.mem_univ i)
    linarith
  by_cases hI : ∃ i j, i ≠ j ∧ inner (A i) ∧ inner (A j)
  · obtain ⟨i,j,hij,hi,hj⟩ := hI
    rw [← M₂_scale a A i j hij hi hj] at hp
    have h₄ := Finset.single_le_sum (f := fun j => M₂ a A i j)
      (fun _ _ => M₂_nonneg ..) (Finset.mem_univ j)
    have h₅ := Finset.single_le_sum (f := fun i => ∑ j, M₂ a A i j)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => M₂_nonneg ..)) (Finset.mem_univ i)
    linarith
  have hnear (i : Fin d) : near (A i) := by have := not_exists.mp hm i; omega
  have hsize := (mem_feasible A).mp hA
  have hl := not_all_high hd ht A hsize.2 hnear
  have hH := no_two_low A ht hsize.1 hnear hI
  have hmix := mixed_bound p a ht hT A hnear (crossed_types p A ht conn hnear hl hH)
  have hM : M₃ A = 1 := by simp [M₃,Eta,hnear]
  rw [hM,mul_one]
  linarith

private theorem box_sum {d t : ℕ} (g : Fin d → Fin (t+1) → ℚ) (c : ℚ)
    (hg : ∀ i x, 0 ≤ g i x) (hc : ∀ i, (∑ x, g i x) ≤ c) :
    (∑ A : Profile d t, ∏ i, g i (A i)) ≤ c^d := by
  have he := Finset.sum_prod_piFinset (Finset.univ : Finset (Fin (t+1))) g
  rw [Fintype.piFinset_univ] at he
  rw [he]
  calc
    _ ≤ ∏ _i : Fin d, c := Finset.prod_le_prod₀
      (fun i _ => Finset.sum_nonneg (fun x _ => hg i x)) (fun i _ => hc i)
    _ = _ := by simp

private theorem tail_bound {d h u t : ℕ} (p : Fin h → Fin d → Fin u) (hd : 0 < d) (hh : 2 ≤ h)
    (ht : 6 ≤ t) (hT : K d (h-1)+1 ≤ t)
    (conn : ∀ x y, Relation.ReflTransGen (fun i k => ∃ j, p j i = p j k) x y) :
    (∑ A ∈ (feasible : Finset (Profile d t)), weight p A) * (t : ℚ)^(2*(h-1)) ≤ (allowance d (h-1) : ℚ) := by
  classical
  let a := h-1
  let U := (feasible : Finset (Profile d t))
  let c := (Jcost a : ℚ)
  let b := ((K d a).factorial : ℚ)
  have ha : 1 ≤ a := by omega
  have hc₁ : (4:ℚ) ≤ c := by
    change (4:ℚ) ≤ (max 4 (2+boundPsi a) : ℕ)
    exact_mod_cast (le_max_left (4:ℕ) (2+boundPsi a))
  have hc₂ : ((2+boundPsi a : ℕ) : ℚ) ≤ c := by
    change ((2+boundPsi a : ℕ):ℚ) ≤ (max 4 (2+boundPsi a) : ℕ)
    exact_mod_cast (le_max_right (4:ℕ) (2+boundPsi a))
  have hc₃ : (boundPsi a : ℚ) ≤ c := by push_cast at hc₂; linarith
  have hsum₁ (i : Fin d) : (∑ A : Profile d t, M₁ a A i) ≤ c^d := by
    apply box_sum (fun j x => if j=i then Psi t a x else Phi t a x) c
    · intro j x
      split
      · exact psi_nonneg _ _ _
      · exact phi_nonneg _ _ _
    · intro j
      by_cases hj : j=i
      · simpa only [ite_eq_left hj] using (psi_sum t a ht ha).trans hc₃
      · simpa only [ite_eq_right hj] using (phi_sum t a ht ha).trans hc₁
  have hsum₂ (i j : Fin d) : (∑ A : Profile d t, M₂ a A i j) ≤ c^d := by
    by_cases he : i=j
    · simp [M₂,he,c]
    unfold M₂
    simp only [ite_eq_right he]
    apply box_sum (fun k x => if k=i ∨ k=j then Xi t a x else Phi t a x) c
    · intro k x
      split
      · exact xi_nonneg _ _ _
      · exact phi_nonneg _ _ _
    · intro k
      by_cases hk : k=i ∨ k=j
      · simpa only [ite_eq_left hk] using (xi_sum t a ht ha).trans hc₂
      · simpa only [ite_eq_right hk] using (phi_sum t a ht ha).trans hc₁
  have hsum₃ : (∑ A : Profile d t, M₃ A) ≤ (4:ℚ)^d :=
    box_sum (fun (_ : Fin d) x => Eta t x) 4 (fun _ _ => eta_nonneg _ _) (fun _ => eta_sum t ht)
  let g (A : Profile d t) := (∑ i, M₁ a A i) + (∑ i, ∑ j, M₂ a A i j) + b*M₃ A
  have hterm (A : Profile d t) : 0 ≤ g A := by
    exact add_nonneg (add_nonneg (Finset.sum_nonneg (fun _ _ => M₁_nonneg ..))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => M₂_nonneg ..))))
      (mul_nonneg (by positivity) (M₃_nonneg A))
  have hA₁ : (∑ A : Profile d t, ∑ i, M₁ a A i) ≤ (d : ℚ)*c^d := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i : Fin d, c^d := Finset.sum_le_sum (fun i _ => hsum₁ i)
      _ = _ := by simp [nsmul_eq_mul]
  have hA₂ : (∑ A : Profile d t, ∑ i, ∑ j, M₂ a A i j) ≤ (d : ℚ)*d*c^d := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ i : Fin d, (∑ A : Profile d t, ∑ j, M₂ a A i j) = ∑ j, ∑ A : Profile d t, M₂ a A i j
      from fun _ => Finset.sum_comm]
    calc
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, c^d :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hsum₂ i j))
      _ = _ := by simp [nsmul_eq_mul,mul_assoc]
  calc
    _ = ∑ A ∈ U, weight p A * (t : ℚ)^(2*a) := Finset.sum_mul ..
    _ ≤ ∑ A ∈ U, g A := Finset.sum_le_sum (fun A hA => dominate p a rfl hh hd ht hT conn A hA)
    _ ≤ ∑ A : Profile d t, g A := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun A _ _ => hterm A)
    _ = (∑ A : Profile d t, ∑ i, M₁ a A i) + (∑ A : Profile d t, ∑ i, ∑ j, M₂ a A i j) +
          b*(∑ A : Profile d t, M₃ A) := by
      simp only [g,Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by
      have hA₃ := mul_le_mul_of_nonneg_left hsum₃ (show 0 ≤ b by positivity)
      push_cast [allowance]
      change _ ≤ (d : ℚ)*c^d + d*d*c^d + b*4^d
      linarith

private noncomputable def coefficient {d h u : ℕ} (p : Fin h → Fin d → Fin u) : ℚ :=
  ∑ i : Fin d, (1:ℚ)/(∏ j, ((base_block p j (p j i)).card : ℚ))

private theorem bound {d h u : ℕ} (p : Fin h → Fin d → Fin u) (hd : 0 < d) (hh : 2 ≤ h)
    (conn : ∀ x y, Relation.ReflTransGen (fun i k => ∃ j, p j i = p j k) x y) :
    ∃ M T : ℕ, 1 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      |prob (lifted (t := t) p) (fun w => ¬coherent w.val) - coefficient p/(t : ℚ)^(h-1)| *
        (t : ℚ)^(2*(h-1)) ≤ (M : ℚ) := by
  let T := max 6 (K d (h-1)+1)
  refine ⟨allowance d (h-1),T,(by omega : 1 ≤ 6).trans (le_max_left _ _),?_⟩
  intro t ht
  have ht₀ : 6 ≤ t := (le_max_left _ _).trans ht
  have hT : K d (h-1)+1 ≤ t := (le_max_right _ _).trans ht
  have hS : 4 ≤ Fintype.card (Sheets d t) := by
    simp only [Sheets,Fintype.card_prod,Fintype.card_fin]
    have h1 := Nat.mul_le_mul_right t (show 1≤d by omega)
    simp only [one_mul] at h1
    omega
  have hSnd := sandwich (lifted (t := t) p) hS
  rw [singles_exact p (by omega : 0<t) (by omega),tail_profile p] at hSnd
  exact (mul_le_mul_of_nonneg_right hSnd (by positivity)).trans (tail_bound p hd hh ht₀ hT conn)

private theorem convert_failure {d h u t : ℕ} (p : Fin h → Fin d → Fin u)
    (A B : Finset (Fin h → Equiv.Perm (Sheets d t)))
    (hA : ∀ w, w ∈ A ↔ respects (lifted p) w)
    (hB : ∀ w, w ∈ B ↔ respects (lifted p) w ∧ ¬coherent w) :
    (B.card : ℚ)/A.card = prob (lifted (t := t) p) (fun w => ¬coherent w.val) := by
  let q := lifted (t := t) p
  let e : {w : Ensemble q // ¬coherent w.val} ≃
      {w : Fin h → Equiv.Perm (Sheets d t) // respects q w ∧ ¬coherent w} :=
    { toFun := fun w => ⟨w.val.val,w.val.property,w.property⟩
      invFun := fun w => ⟨⟨w.val,w.property.1⟩,w.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [prob,Nat.card_congr e,count_as B _ hB,count_as A _ hA]

end PEqualNP.Outside.L_lib_2428_aux

theorem PEqualNP.Outside.L_lib_2428 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d h u : Nat), 0 < d → 2 ≤ h → ∀ part : Fin h → Fin d → Fin u,
  (∀ x y, Relation.ReflTransGen (fun i k => ∃ j, part j i = part j k) x y) →
  let deg := fun (j : Fin h) (i : Fin d) =>
    (Finset.univ.filter (fun k : Fin d => part j k = part j i)).card
  let coeff : ℚ := ∑ i : Fin d, (1 : ℚ) / (∏ j : Fin h, (deg j i : ℚ))
  let failure := fun (t : Nat) =>
    let S := Fin d × Fin t
    let all := Finset.univ.filter (fun w : Fin h → Equiv.Perm S =>
      ∀ j x, part j (w j x).1 = part j x.1)
    let bad := all.filter (fun w => ¬ ∀ x y,
      Relation.ReflTransGen (fun s v => ∃ j, w j s = v ∨ w j v = s) x y)
    (bad.card : ℚ) / (all.card : ℚ)
  ∃ (M T : Nat), 1 ≤ T ∧ ∀ t : Nat, T ≤ t →
    |failure t - coeff / (t : ℚ)^(h-1)| * (t : ℚ)^(2*(h-1)) ≤ (M : ℚ) := by
  intro d h u hd hh part conn deg coeff failure
  classical
  have he (j : Fin h) (i : Fin d) : deg j i =
      (PEqualNP.Outside.L_lib_2428_aux.base_block part j (part j i)).card := by
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,PEqualNP.Outside.L_lib_2428_aux.mem_base]
  have hc : coeff = PEqualNP.Outside.L_lib_2428_aux.coefficient part := by
    simp only [coeff,PEqualNP.Outside.L_lib_2428_aux.coefficient,he]
  have hf (t : ℕ) :
      failure t = PEqualNP.Outside.L_lib_2428_aux.prob
        (PEqualNP.Outside.L_lib_2428_aux.lifted (t := t) part)
        (fun w => ¬ PEqualNP.Outside.L_lib_2428_aux.coherent w.val) := by
    apply PEqualNP.Outside.L_lib_2428_aux.convert_failure part
    · intro w
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,PEqualNP.Outside.L_lib_2428_aux.respects,
        PEqualNP.Outside.L_lib_2428_aux.lifted]
    · intro w
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,PEqualNP.Outside.L_lib_2428_aux.respects,
        PEqualNP.Outside.L_lib_2428_aux.lifted,PEqualNP.Outside.L_lib_2428_aux.coherent] <;> rfl
  simp only [hf,hc]
  exact PEqualNP.Outside.L_lib_2428_aux.bound part hd hh conn
