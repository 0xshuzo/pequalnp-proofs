import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3339_aux

private def proper {v : ℕ} (G : SimpleGraph (Fin v)) (c : Fin v → Fin 3) :=
  ∀ i j, G.Adj i j → c i ≠ c j

private noncomputable def profile {n v k : ℕ} (p : Fin n → Fin v) (b : Fin v → Fin k)
    (S : Finset (Fin n)) (j : Fin k) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (S.filter (fun i => b (p i)=j)).card

private lemma profile_sum {n v k : ℕ} (p : Fin n → Fin v) (b : Fin v → Fin k)
    (S : Finset (Fin n)) : ∑ j : Fin k, profile p b S j = S.card := by
  have he (j : Fin k) : profile p b S j = (S.filter (fun i => b (p i) = j)).card := by
    unfold profile
    congr 1
    ext i
    simp only [Finset.mem_filter]
  simp_rw [he]
  simpa using Finset.sum_card_fiberwise_eq_card_filter S Finset.univ (fun i => b (p i))

private lemma glue {n t v k r : ℕ} (G : SimpleGraph (Fin v)) (p : Fin n → Fin v)
    (hG : ∀ S : Finset (Fin n), S.card ≤ t ↔
      ∃ (c : Fin v → Fin 3) (a : Fin 3), proper G c ∧ ∀ i ∈ S, c (p i) ≠ a)
    (X : Finset (Fin v)) (b : Fin v → Fin k)
    (hX : ∀ i ∉ X, ∀ j ∉ X, G.Adj i j → b i = b j)
    (W A B : Finset (Fin n)) (hW : W.card+r=t)
    (hA : A.card=r) (hB : B.card=r) (hWA : Disjoint W A) (hWB : Disjoint W B)
    (c₁ c₂ : Fin v → Fin 3) (hc₁ : proper G c₁) (hc₂ : proper G c₂)
    (hs₁ : ∀ i ∈ W∪A, c₁ (p i) ≠ 0) (hs₂ : ∀ i ∈ W∪B, c₂ (p i) ≠ 0)
    (hEq : ∀ x ∈ X, c₁ x = c₂ x) :
    profile p b A = profile p b B := by
  classical
  let chooseA (j : Fin k) := profile p b B j ≤ profile p b A j
  let U := (A.filter (fun i => chooseA (b (p i)))) ∪ (B.filter (fun i => ¬chooseA (b (p i))))
  let c (x : Fin v) := if chooseA (b x) then c₁ x else c₂ x
  have eq₁ (x : Fin v) (hx : x ∈ X) : c x = c₁ x := by
    simp [c,hEq x hx]
  have eq₂ (x : Fin v) (hx : x ∈ X) : c x = c₂ x := by
    simp [c,hEq x hx]
  have hc : proper G c := by
    intro x y hx
    by_cases h₁ : x ∈ X
    · by_cases h : chooseA (b y)
      · simpa only [eq₁ x h₁,c,h,ite_true] using hc₁ x y hx
      · simpa only [eq₂ x h₁,c,h,ite_false] using hc₂ x y hx
    · by_cases h₂ : y ∈ X
      · by_cases h : chooseA (b x)
        · simpa only [eq₁ y h₂,c,h,ite_true] using hc₁ x y hx
        · simpa only [eq₂ y h₂,c,h,ite_false] using hc₂ x y hx
      · have he := hX x h₁ y h₂ hx
        change (if chooseA (b x) then c₁ x else c₂ x) ≠ (if chooseA (b y) then c₁ y else c₂ y)
        rw [← he]
        split
        · exact hc₁ x y hx
        · exact hc₂ x y hx
  have hC : ∀ i ∈ W∪U, c (p i) ≠ 0 := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · by_cases hh : chooseA (b (p i))
      · simpa [c,hh] using hs₁ i (Finset.mem_union_left _ hi)
      · simpa [c,hh] using hs₂ i (Finset.mem_union_left _ hi)
    · rcases Finset.mem_union.mp hi with hi | hi
      · obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hi
        simpa [c,hh] using hs₁ i (Finset.mem_union_right _ hi)
      · obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hi
        simpa [c,hh] using hs₂ i (Finset.mem_union_right _ hi)
  have hdis : Disjoint W U := by
    apply Finset.disjoint_left.mpr
    intro i hx hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.disjoint_left.mp hWA hx (Finset.mem_filter.mp hy).1
    · exact Finset.disjoint_left.mp hWB hx (Finset.mem_filter.mp hy).1
  have hsize := (hG (W∪U)).2 ⟨c,0,hc,hC⟩
  rw [Finset.card_union_of_disjoint hdis] at hsize
  have he (j : Fin k) : profile p b U j =
      if chooseA j then profile p b A j else profile p b B j := by
    by_cases hh : chooseA j
    · simp only [hh,ite_true,profile]
      congr 1
      ext i
      by_cases e : b (p i)=j <;> simp [U,e,hh]
    · simp only [hh,ite_false,profile]
      congr 1
      ext i
      by_cases e : b (p i)=j <;> simp [U,e,hh]
  have gle₁ (j : Fin k) : profile p b A j ≤ profile p b U j := by
    rw [he]
    split
    · exact le_rfl
    · rename_i h
      exact (lt_of_not_ge h).le
  have gle₂ (j : Fin k) : profile p b B j ≤ profile p b U j := by
    rw [he]
    split
    · assumption
    · exact le_rfl
  have hsU : U.card=r := by
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) => gle₁ j)
    rw [profile_sum,profile_sum,hA] at hs
    omega
  have eq₁' : ∑ j : Fin k, profile p b A j = ∑ j : Fin k, profile p b U j := by
    rw [profile_sum,profile_sum,hA,hsU]
  have eq₂' : ∑ j : Fin k, profile p b B j = ∑ j : Fin k, profile p b U j := by
    rw [profile_sum,profile_sum,hB,hsU]
  funext j
  exact ((Finset.sum_eq_sum_iff_of_le (fun i _ => gle₁ i)).1 eq₁' j (Finset.mem_univ _)).trans
    (((Finset.sum_eq_sum_iff_of_le (fun i _ => gle₂ i)).1 eq₂' j (Finset.mem_univ _)).symm)

private def rot (b : Bool) : Equiv.Perm (Fin 3) := if b then Equiv.swap 1 2 else Equiv.refl _

private lemma rot_zero (b : Bool) : rot b 0 = 0 := by cases b <;> decide

private lemma rot_move (i : Fin 3) : i ≠ 0 → rot true i ≠ i := by
  fin_cases i <;> decide

private lemma main (n t v : ℕ) (G : SimpleGraph (Fin v)) (p : Fin n → Fin v)
    (hG : ∀ S : Finset (Fin n), S.card ≤ t ↔
      ∃ (c : Fin v → Fin 3) (a : Fin 3), proper G c ∧ ∀ i ∈ S, c (p i) ≠ a)
    (X : Finset (Fin v)) (k : ℕ) (b : Fin v → Fin k)
    (hX : ∀ i ∉ X, ∀ j ∉ X, G.Adj i j → b i=b j)
    (T : Finset (Fin n)) (r : ℕ) (hr : r ≤ t) (hT : t-r ≤ n-T.card) :
    2 * (((T.powersetCard r).image (profile p b)).card) ≤ 3^X.card+1 := by
  classical
  have hc : t-r ≤ (Tᶜ).card := by simpa [Finset.card_compl] using hT
  obtain ⟨W,hW,hWc⟩ := Finset.exists_subset_card_eq hc
  let P := (T.powersetCard r).image (profile p b)
  have choice (s : (↑P : Type)) :
      ∃ A : Finset (Fin n), A ⊆ T ∧ A.card=r ∧ profile p b A = s.val := by
    obtain ⟨A,hA,he⟩ := Finset.mem_image.mp s.2
    exact ⟨A,(Finset.mem_powersetCard.mp hA).1,(Finset.mem_powersetCard.mp hA).2,he⟩
  let sel (s : (↑P : Type)) := Classical.choose (choice s)
  have sels (s : (↑P : Type)) : sel s ⊆ T ∧ (sel s).card=r ∧ profile p b (sel s)=s.val :=
    Classical.choose_spec (choice s)
  have dis (s : (↑P : Type)) : Disjoint W (sel s) := by
    apply Finset.disjoint_left.mpr
    intro i hi h
    exact (Finset.mem_compl.mp (hW hi)) ((sels s).1 h)
  have col (s : (↑P : Type)) : ∃ c : Fin v → Fin 3,
      proper G c ∧ ∀ i ∈ W∪sel s, c (p i) ≠ 0 := by
    have h : (W∪sel s).card ≤ t := by rw [Finset.card_union_of_disjoint (dis s),hWc,(sels s).2.1]; omega
    obtain ⟨c,a,hc,ha⟩ := (hG _).1 h
    refine ⟨fun x => Equiv.swap a 0 (c x), ?_,?_⟩
    · exact fun u v h => (Equiv.swap a 0).injective.ne (hc u v h)
    · intro i hi
      have h := (Equiv.swap a 0).injective.ne (ha i hi)
      simpa using h
  let c (s : (↑P : Type)) := Classical.choose (col s)
  have cs (s : (↑P : Type)) : proper G (c s) ∧ ∀ i ∈ W∪sel s, c s (p i) ≠ 0 :=
    Classical.choose_spec (col s)
  let bd (s : (↑P : Type)) (z : Bool) (x : (↑X : Type)) : Fin 3 := rot z (c s x.val)
  let orbit (s : (↑P : Type)) := Finset.univ.image (bd s)
  have inj (s u : (↑P : Type)) (z w : Bool) (eq : bd s z = bd u w) : s=u := by
    let c₁ x := rot z (c s x)
    let c₂ x := rot w (c u x)
    have h₁ : proper G c₁ := fun x y h => (rot z).injective.ne ((cs s).1 x y h)
    have h₂ : proper G c₂ := fun x y h => (rot w).injective.ne ((cs u).1 x y h)
    have h₁' (i) (hi : i ∈ W∪sel s) : c₁ (p i) ≠ 0 := by
      simpa [c₁,rot_zero] using (rot z).injective.ne ((cs s).2 i hi)
    have h₂' (i) (hi : i ∈ W∪sel u) : c₂ (p i) ≠ 0 := by
      simpa [c₂,rot_zero] using (rot w).injective.ne ((cs u).2 i hi)
    have hx (x : Fin v) (hx : x ∈ X) : c₁ x=c₂ x := congrFun eq ⟨x,hx⟩
    have h := glue G p hG X b hX W (sel s) (sel u) (by omega)
      (sels s).2.1 (sels u).2.1 (dis s) (dis u) c₁ c₂ h₁ h₂ h₁' h₂' hx
    exact Subtype.ext ((sels s).2.2.symm.trans (h.trans (sels u).2.2))
  have od (s u : (↑P : Type)) (hne : s ≠ u) : Disjoint (orbit s) (orbit u) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hx
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hy
    exact hne (inj s u z w (hz.trans hw.symm))
  let Z := (Finset.univ : Finset (↑P : Type)).filter (fun s => ∀ x : (↑X : Type), c s x.val = 0)
  have hZ : Z.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs u hu
    apply inj s u false false
    funext x
    have he₁ := (Finset.mem_filter.mp hs).2 x
    have he₂ := (Finset.mem_filter.mp hu).2 x
    simp [bd,he₁,he₂]
  have hsum (s : (↑P : Type)) : 2 ≤ (orbit s).card + if s ∈ Z then 1 else 0 := by
    by_cases hs : s ∈ Z
    · have ho : 0 < (orbit s).card := Finset.card_pos.mpr
        ⟨bd s false,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      simp only [hs,ite_true]
      omega
    · have hnot : ¬ ∀ x : (↑X : Type), c s x.val=0 := by simpa [Z] using hs
      obtain ⟨x,hx⟩ := not_forall.mp hnot
      have hd : Function.Injective (bd s) := by
        intro z w h
        have he := congrFun h x
        cases z <;> cases w <;> try rfl
        · exact (rot_move _ hx (by simpa [bd,rot] using he.symm)).elim
        · exact (rot_move _ hx (by simpa [bd,rot] using he)).elim
      have ho : (orbit s).card = 2 := by
        change (Finset.univ.image (bd s)).card = 2
        rw [Finset.card_image_of_injective _ hd]
        simp
      simp [ho,hs]
  have total := Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset (↑P : Type))) => hsum s)
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at total
  have hZ' : (Finset.univ.filter (fun s : (↑P : Type) => s ∈ Z)) = Z := by ext s; simp
  rw [hZ'] at total
  have horbit := Finset.card_biUnion (s := (Finset.univ : Finset (↑P : Type)))
    (t := orbit) (fun s _ u _ hne => od s u hne)
  have hN : (Finset.univ.biUnion orbit).card ≤ 3^X.card := by
    simpa [Fintype.card_fun] using Finset.card_le_univ (Finset.univ.biUnion orbit)
  have hl : (∑ _s : (↑P : Type), (2 : ℕ)) = 2*P.card := by simp [Nat.mul_comm]
  have hr' : (∑ _s ∈ Z, (1 : ℕ)) = Z.card := by simp
  rw [hl,hr'] at total
  rw [horbit] at hN
  exact total.trans (Nat.add_le_add hN hZ)

private lemma image_inst {α β : Type} (d₁ d₂ : DecidableEq β) (f : α → β) (s : Finset α) :
    @Finset.image _ _ d₁ f s = @Finset.image _ _ d₂ f s := by
  ext y
  simp only [Finset.mem_image]

end PEqualNP.Outside.L_lib_3339_aux

theorem PEqualNP.Outside.L_lib_3339 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n t v : Nat) (G : SimpleGraph (Fin v)) (p : Fin n → Fin v),
  Function.Injective p →
  (∀ S : Finset (Fin n), S.card ≤ t ↔
    ∃ (c : Fin v → Fin 3) (a : Fin 3), (∀ i j, G.Adj i j → c i ≠ c j) ∧
      ∀ i ∈ S, c (p i) ≠ a) →
  ∀ (X : Finset (Fin v)) (k : Nat) (b : Fin v → Fin k),
    (∀ i ∉ X, ∀ j ∉ X, G.Adj i j → b i = b j) →
    ∀ (T : Finset (Fin n)) (r : Nat), r ≤ T.card → r ≤ t → t-r ≤ n-T.card →
      let profile := fun (S : Finset (Fin n)) (j : Fin k) =>
        (S.filter (fun i => b (p i) = j)).card
      2 * (((T.powersetCard r).image profile).card) ≤ 3^X.card + 1 := by
  dsimp
  intro n t v G p _ hG X k b hX T r _ hr hT
  rw [PEqualNP.Outside.L_lib_3339_aux.image_inst _ (inferInstance : DecidableEq (Fin k → ℕ))]
  exact PEqualNP.Outside.L_lib_3339_aux.main n t v G p hG X k b hX T r hr hT
