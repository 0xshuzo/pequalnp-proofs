import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2228_aux

theorem sub_min_le {x y z : Nat} (h : x ≤ z+y) : x-min y x ≤ z := by omega

theorem tight {x y i k t : Nat} (hx : t ≤ x) (hy : t ≤ y) (hi : i ≤ t) (hk : k ≤ t)
    (h : x+y = i+k) : x ≤ t ∧ y ≤ t := by omega

noncomputable local instance (priority := 2000) propDec (P : Prop) : Decidable P :=
  Classical.propDecidable P

noncomputable def errors {k : Nat} (u : Fin k → Bool) (z : Fin k → Option Bool) : Finset (Fin k) :=
  Finset.univ.filter (fun i => z i ≠ none ∧ z i ≠ some (u i))

noncomputable def distance {k : Nat} (u v : Fin k → Bool) : Finset (Fin k) :=
  Finset.univ.filter (fun i => u i ≠ v i)

noncomputable def blanks {k : Nat} (z : Fin k → Option Bool) : Finset (Fin k) :=
  Finset.univ.filter (fun i => z i = none)

theorem common_bound {k f g : Nat} {u v : Fin k → Bool} {z : Fin k → Option Bool}
    (he : (blanks z).card ≤ g) (hu : (errors u z).card ≤ f) (hv : (errors v z).card ≤ f) :
    (distance u v).card ≤ 2*f+g := by
  have hsub : distance u v ⊆ (errors u z ∪ errors v z) ∪ blanks z := by
    intro i hi
    simp only [distance, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [errors, blanks, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases z i <;> simp
    grind
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_union_le (errors u z ∪ errors v z) (blanks z)
  have h₃ := Finset.card_union_le (errors u z) (errors v z)
  rw [two_mul]
  exact h₁.trans (h₂.trans (Nat.add_le_add (h₃.trans (Nat.add_le_add hu hv)) he))

theorem common_report {k f g : Nat} (u v : Fin k → Bool) (h : (distance u v).card ≤ 2*f+g) :
    ∃ z, (blanks z).card ≤ g ∧ (errors u z).card ≤ f ∧ (errors v z).card ≤ f := by
  let D := distance u v
  have hD : D.card ≤ 2*f+g := h
  obtain ⟨E,hED,hE⟩ := Finset.exists_subset_card_eq (s := D) (n := min g D.card) (min_le_right ..)
  let B := D \ E
  have hB : B.card ≤ 2*f := by
    dsimp [B]
    rw [Finset.card_sdiff_of_subset hED, hE]
    exact sub_min_le hD
  obtain ⟨S,hSB,hS⟩ := Finset.exists_subset_card_eq (s := B) (n := min f B.card) (min_le_right ..)
  let z (i : Fin k) := if i ∈ E then none else if i ∈ S then some (v i) else some (u i)
  refine ⟨z, ?_, ?_, ?_⟩
  · have hsub : blanks z ⊆ E := by
      intro i hi
      by_contra hn
      have hz : z i = none := (Finset.mem_filter.mp hi).2
      by_cases hs : i ∈ S <;> simp [z,hn,hs] at hz
    calc
      (blanks z).card ≤ E.card := Finset.card_le_card hsub
      _ ≤ g := hE ▸ min_le_left ..
  · have hsub : errors u z ⊆ S := by
      intro i hi
      by_contra hs
      have hz := (Finset.mem_filter.mp hi).2
      by_cases he : i ∈ E <;> simp [z,he,hs] at hz
    calc
      (errors u z).card ≤ S.card := Finset.card_le_card hsub
      _ ≤ f := hS ▸ min_le_left ..
  · have hsub : errors v z ⊆ B \ S := by
      intro i hi
      have hz := (Finset.mem_filter.mp hi).2
      by_cases he : i ∈ E
      · simp [z,he] at hz
      by_cases hs : i ∈ S
      · simp [z,he,hs] at hz
      have hd : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [z,he,hs] using hz⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hd,he⟩,hs⟩
    calc
      (errors v z).card ≤ (B \ S).card := Finset.card_le_card hsub
      _ ≤ f := by rw [Finset.card_sdiff_of_subset hSB,hS]; exact sub_min_le (by simpa [two_mul] using hB)

theorem modular {n k : Nat} (I K : Finset (Fin n)) (p : Fin k → Fin n)
    (y : Fin k → Option Bool) :
    (errors (fun i => decide (p i ∈ I ∩ K)) y).card +
      (errors (fun i => decide (p i ∈ I ∪ K)) y).card =
    (errors (fun i => decide (p i ∈ I)) y).card +
      (errors (fun i => decide (p i ∈ K)) y).card := by
  have asSum (u : Fin k → Bool) : (errors u y).card =
      ∑ i : Fin k, if y i ≠ none ∧ y i ≠ some (u i) then 1 else 0 :=
    (Finset.sum_boole (R := Nat) (fun i : Fin k => y i ≠ none ∧ y i ≠ some (u i))
      Finset.univ).symm
  simp only [asSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : p i ∈ I <;> by_cases hk : p i ∈ K <;>
    simp [Finset.mem_inter, Finset.mem_union,hi,hk,add_comm]

theorem togglePair {n : Nat} (F : Finset (Finset (Fin n)))
    (closed : ∀ I ∈ F, ∀ K ∈ F, I ∩ K ∈ F ∧ I ∪ K ∈ F)
    (x : Fin n) (hpos : (F.filter (fun I => x ∈ I)).Nonempty)
    (hneg : (F.filter (fun I => x ∉ I)).Nonempty) :
    ∃ I ∈ F, ∃ K ∈ F, I ≠ K ∧ ∀ j : Fin n,
      (decide (j ∈ I) ≠ decide (j ∈ K)) ↔
        F.filter (fun J => j ∈ J) = F.filter (fun J => x ∈ J) := by
  obtain ⟨I,hi,hmin⟩ := Finset.exists_min_image _ Finset.card hpos
  obtain ⟨S,hs,hmax⟩ := Finset.exists_max_image _ Finset.card hneg
  obtain ⟨hi,hxi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hs,hxs⟩ := Finset.mem_filter.mp hs
  have hin {U} (hu : U ∈ F) (hx : x ∈ U) : I ⊆ U := by
    have h' := hmin (I ∩ U) (Finset.mem_filter.mpr
      ⟨(closed I hi U hu).1,Finset.mem_inter.mpr ⟨hxi,hx⟩⟩)
    have he : I ∩ U = I := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h'
    exact he ▸ Finset.inter_subset_right
  have hout {U} (hu : U ∈ F) (hx : x ∉ U) : U ⊆ S := by
    have h' := hmax (U ∪ S) (Finset.mem_filter.mpr
      ⟨(closed U hu S hs).2, fun he => (Finset.mem_union.mp he).elim hx hxs⟩)
    have he : S = U ∪ S := Finset.eq_of_subset_of_card_le Finset.subset_union_right h'
    exact he.symm ▸ Finset.subset_union_left
  refine ⟨I,hi,I ∩ S,(closed I hi S hs).1,fun he => hxs (Finset.mem_inter.mp (he ▸ hxi)).2,?_⟩
  intro j
  have hd : (decide (j ∈ I) ≠ decide (j ∈ I ∩ S)) ↔ j ∈ I ∧ j ∉ S := by
    by_cases hi' : j ∈ I <;> by_cases hs' : j ∈ S <;> simp [Finset.mem_inter,hi',hs']
  rw [hd]
  constructor
  · rintro ⟨hji,hjs⟩
    ext U
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hu,hj⟩ => ⟨hu,by by_contra hx; exact hjs (hout hu hx hj)⟩,
      fun ⟨hu,hx⟩ => ⟨hu,hin hu hx hji⟩⟩
  · intro he
    have hh : I ∈ F.filter (fun J => j ∈ J) := by rw [he]; exact Finset.mem_filter.mpr ⟨hi,hxi⟩
    refine ⟨(Finset.mem_filter.mp hh).2, ?_⟩
    intro hj
    have hh : S ∈ F.filter (fun J => x ∈ J) := by rw [← he]; exact Finset.mem_filter.mpr ⟨hs,hj⟩
    exact hxs (Finset.mem_filter.mp hh).2

end PEqualNP.Outside.L_lib_2228_aux

theorem PEqualNP.Outside.L_lib_2228 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (le : Fin n → Fin n → Prop),
  (∀ x, le x x) → (∀ x y z, le x y → le y z → le x z) →
  (∀ x y, le x y → le y x → x = y) →
  let U := Finset (Fin n)
  let ideal := fun (I : U) => ∀ x y, le x y → y ∈ I → x ∈ I
  ∀ (a : Nat) (p : Fin a → Fin n) (y : Fin a → Option Bool),
    let bit := fun (I : U) (x : Fin n) => decide (x ∈ I)
    let err := fun (I : U) => (Finset.univ.filter (fun i : Fin a =>
      y i ≠ none ∧ y i ≠ some (bit I (p i)))).card
    ∀ t : Nat,
      let ok := fun (I : U) => ideal I ∧ err I ≤ t
      let reports := fun (b : Nat) (q : Fin b → Fin n) (f g : Nat)
          (z : Fin b → Option Bool) (I : U) =>
        (Finset.univ.filter (fun i : Fin b => z i = none)).card ≤ g ∧
        (Finset.univ.filter (fun i : Fin b => z i ≠ none ∧ z i ≠ some (bit I (q i)))).card ≤ f
      (∃ I : U, ok I) → (∀ I : U, ideal I → t ≤ err I) →
      let F := Finset.univ.filter ok
      let column := fun (x : Fin n) => F.filter (fun I => x ∈ I)
      let varying :=  Finset.univ.filter (fun x : Fin n =>
        (column x).Nonempty ∧ column x ≠ F)
      ∀ (b f g : Nat),
        (∃ (k : Nat) (q : Fin k → Fin n), k ≤ b ∧
          ∀ (z : Fin k → Option Bool) (I K : U), ok I → ok K →
            reports k q f g z I → reports k q f g z K → I = K) ↔
        (2*f+g+1)*(varying.image column).card ≤ b := by
  intro n le _ _ _ U ideal a p y bit err t ok reports _ hmin F column varying b f g
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let cols := varying.image column
  let d := 2*f+g+1
  have memF (I : U) : I ∈ F ↔ ok I := by simp [F]
  have memCol (I : U) (i : Fin n) : I ∈ column i ↔ ok I ∧ i ∈ I := by
    simp [column,memF]
  have closed (I : U) (hi : I ∈ F) (K : U) (hk : K ∈ F) : I ∩ K ∈ F ∧ I ∪ K ∈ F := by
    obtain ⟨hi,hei⟩ := (memF I).mp hi
    obtain ⟨hk,hek⟩ := (memF K).mp hk
    have h₁ : ideal (I ∩ K) := fun x y h hxy =>
      Finset.mem_inter.mpr ⟨hi _ _ h (Finset.mem_inter.mp hxy).1,
        hk _ _ h (Finset.mem_inter.mp hxy).2⟩
    have h₂ : ideal (I ∪ K) := fun x y h hxy => Finset.mem_union.mpr
      ((Finset.mem_union.mp hxy).imp (hi _ _ h) (hk _ _ h))
    have he : err (I ∩ K) + err (I ∪ K) = err I + err K :=
      L_lib_2228_aux.modular I K p y
    have h₃ := hmin _ h₁
    have h₄ := hmin _ h₂
    have h := L_lib_2228_aux.tight h₃ h₄ hei hek he
    exact ⟨(memF _).mpr ⟨h₁,h.1⟩,(memF _).mpr ⟨h₂,h.2⟩⟩
  constructor
  · rintro ⟨k,q,hkb,unique⟩
    have hits : ∀ R ∈ cols, d ≤ (Finset.univ.filter (fun i : Fin k => column (q i) = R)).card := by
      intro R hR
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hR
      obtain ⟨hpos,hne⟩ := (Finset.mem_filter.mp hx).2
      have hneg : (F.filter (fun I => x ∉ I)).Nonempty := by
        by_contra no
        apply hne
        ext I
        simp only [column, Finset.mem_filter]
        refine ⟨And.left, fun hi => ⟨hi,?_⟩⟩
        by_contra hxi
        exact no ⟨I,Finset.mem_filter.mpr ⟨hi,hxi⟩⟩
      obtain ⟨I,hi,K,hk,hne,hpair⟩ := L_lib_2228_aux.togglePair F closed x hpos hneg
      have hdist : L_lib_2228_aux.distance (fun i => bit I (q i)) (fun i => bit K (q i)) =
          Finset.univ.filter (fun i : Fin k => column (q i) = column x) := by
        ext i
        simp only [L_lib_2228_aux.distance, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hpair (q i)
      by_contra! h
      have hm : (L_lib_2228_aux.distance (fun i => bit I (q i)) (fun i => bit K (q i))).card ≤ 2*f+g := by
        rw [hdist]
        exact Nat.le_of_lt_succ h
      obtain ⟨z,he,h₁,h₂⟩ := L_lib_2228_aux.common_report _ _ hm
      exact hne (unique z I K ((memF _).mp hi) ((memF _).mp hk) ⟨he,h₁⟩ ⟨he,h₂⟩)
    calc
      d*cols.card = ∑ R ∈ cols, d := by simp [Nat.mul_comm]
      _ ≤ ∑ R ∈ cols, (Finset.univ.filter (fun i : Fin k => column (q i) = R)).card :=
        Finset.sum_le_sum hits
      _ = (Finset.univ.filter (fun i : Fin k => column (q i) ∈ cols)).card := by
        convert Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin k))
          cols (fun i => column (q i)) using 1
        congr 1
        ext i
        simp only [Finset.mem_filter]
      _ ≤ k := by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i => column (q i) ∈ cols)
      _ ≤ b := hkb
  · intro hbudget
    let k := d*cols.card
    let e : Fin k ≃ Fin d × cols := Fintype.equivOfCardEq (by simp [k])
    have existsRep (R : cols) : ∃ x : Fin n, x ∈ varying ∧ column x = R.val :=
      Finset.mem_image.mp R.property
    choose rep hrep using existsRep
    let q (i : Fin k) := rep (e i).2
    refine ⟨k,q,hbudget,?_⟩
    intro z I K hi hk hI hK
    by_contra hne
    have diff : ∃ x : Fin n, bit I x ≠ bit K x := by
      by_contra! he
      apply hne
      ext x
      exact decide_eq_decide.mp (he x)
    obtain ⟨x,hx⟩ := diff
    have varying_of (A B : U) (ha : ok A) (hb : ok B) (hax : x ∈ A) (hbx : x ∉ B) :
        x ∈ varying := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨A,(memCol _ _).mpr ⟨ha,hax⟩⟩,?_⟩
      intro he
      exact hbx ((memCol B x).mp (he.symm ▸ (memF B).mpr hb)).2
    have hxv : x ∈ varying := by
      by_cases hi' : x ∈ I <;> by_cases hk' : x ∈ K
      · exact (hx (by simp [bit,hi',hk'])).elim
      · exact varying_of _ _ hi hk hi' hk'
      · exact varying_of _ _ hk hi hk' hi'
      · exact (hx (by simp [bit,hi',hk'])).elim
    let R : cols := ⟨column x,Finset.mem_image_of_mem _ hxv⟩
    have colRep := (hrep R).2
    have same (U' : U) (hu : ok U') : bit U' (rep R) = bit U' x := by
      have hm : U' ∈ column (rep R) ↔ U' ∈ column x := by rw [colRep]
      simpa [memCol, hu, bit, decide_eq_decide] using hm
    let D := L_lib_2228_aux.distance (fun i => bit I (q i)) (fun i => bit K (q i))
    have hcard : d ≤ D.card := by
      have hf : Function.Injective (fun i : Fin d => e.symm (i,R)) := fun i j h =>
        congrArg Prod.fst (e.symm.injective h)
      have hmaps (i : Fin d) : e.symm (i,R) ∈ D := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        change bit I (q (e.symm (i,R))) ≠ bit K (q (e.symm (i,R)))
        simpa [q,same _ hi,same _ hk] using hx
      simpa using Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin d))) (t := D)
        (fun i => e.symm (i,R)) (fun i _ => hmaps i) hf.injOn
    have hd : D.card ≤ 2*f+g := L_lib_2228_aux.common_bound hI.1 hI.2 hK.2
    exact Nat.not_succ_le_self _ (hcard.trans hd)
