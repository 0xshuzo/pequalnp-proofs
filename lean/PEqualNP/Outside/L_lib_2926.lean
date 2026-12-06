import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2926

open Finset

private theorem pairOf {m : ℕ} {s : Finset (Fin m)} {a b : Fin m}
    (hs : s.card = 2) (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) : s = {a,b} := by
  exact (eq_of_subset_of_card_le (show {a,b} ⊆ s by
    intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    (by simp [hs, hab])).symm

private theorem capacity {m n : ℕ} (E : Finset (Fin n × Fin n))
    (L : Fin n × Fin n → Finset (Fin m)) (hc : ∀ p ∈ E, (L p).card = 2)
    (hi : ∀ p ∈ E, ∀ q ∈ E, L p = L q → p = q) (a : Fin m) :
    (E.filter fun p => a ∈ L p).card ≤ m := by
  classical
  let F := E.filter fun p => a ∈ L p
  have other (p) (hp : p ∈ F) : ∃ b, b ≠ a ∧ b ∈ L p := by
    obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (hc p (mem_filter.mp hp).1)
    by_cases hx : x = a
    · exact ⟨y, by grind, by simp [he]⟩
    · exact ⟨x,hx,by simp [he]⟩
  let f (p) := if h : p ∈ F then (other p h).choose else a
  have lab (p) (hp : p ∈ F) : L p = {f p,a} := by
    simp only [f, dite_eq_left hp]
    exact pairOf (hc p (mem_filter.mp hp).1) (other p hp).choose_spec.1
      (other p hp).choose_spec.2 (mem_filter.mp hp).2
  have h := card_le_card_of_injOn (s := F) (t := univ) f (by intro; simp) (by
    intro p hp q hq he
    exact hi p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 (by rw [lab p hp, lab q hq, he]))
  simpa [F] using h

private theorem rect {m k n : ℕ} (hk : 6 ≤ k) (hm : k < m)
    (E : Finset (Fin n × Fin n)) (L : Fin n × Fin n → Finset (Fin m))
    (hc : ∀ p ∈ E, (L p).card = 2)
    (realize : ∀ S : Finset (Fin m), S.card = k →
      ∃ row col : Fin n → Fin 3, ∀ p ∈ E, (row p.1 = col p.2 ↔ L p ⊆ S))
    {i j u v : Fin n} (hij : (i,j) ∈ E) (hi : (i,v) ∈ E)
    (hj : (u,j) ∈ E) (hu : (u,v) ∈ E) {a : Fin m} (ha : a ∈ L (i,j))
    (h1 : a ∉ L (i,v)) (h2 : a ∉ L (u,j)) : a ∈ L (u,v) := by
  classical
  by_contra h3
  let U := L (i,v) ∪ L (u,j) ∪ L (u,v)
  have hu' : U.card ≤ k := by
    dsimp [U]
    exact (card_union_le ..).trans (by
      have := card_union_le (L (i,v)) (L (u,j))
      rw [hc _ hi, hc _ hj] at this
      rw [hc _ hu]; omega)
  have sub : U ⊆ univ.erase a := by
    intro b hb
    exact mem_erase.mpr ⟨fun h => by subst b; simp [U,h1,h2,h3] at hb, mem_univ _⟩
  obtain ⟨S,hUS,hS,hkS⟩ := exists_subsuperset_card_eq sub hu' (by simp; omega)
  obtain ⟨r,c,h⟩ := realize S hkS
  have l₁ := (h _ hi).2 (fun b hb => hUS (by simp [U,hb]))
  have l₂ := (h _ hj).2 (fun b hb => hUS (by simp [U,hb]))
  have l₃ := (h _ hu).2 (fun b hb => hUS (by simp [U,hb]))
  exact (notMem_erase a univ) (hS ((h _ hij).1 (l₁.trans (l₃.symm.trans l₂)) ha))

private theorem badLines {n d : ℕ} (H : Finset (Fin n × Fin n)) (hh : H.card ≤ d*d)
    (f : Fin n × Fin n → Fin n × Fin n) (hf : Function.Injective f) :
    (univ.filter fun i : Fin n =>
      d < (univ.filter fun j : Fin n => f (i,j) ∈ H).card).card ≤ d := by
  classical
  let B := univ.filter fun i : Fin n => d < (univ.filter fun j : Fin n => f (i,j) ∈ H).card
  let T := (B ×ˢ (univ : Finset (Fin n))).filter fun p => f p ∈ H
  have ht := card_le_card_of_injOn (s := T) (t := H) f
    (fun _ hp => (mem_filter.mp hp).2) hf.injOn
  have hl : (d+1)*B.card ≤ T.card := by
    rw [card_eq_sum_card_fiberwise (t := B) (f := Prod.fst)
      (fun p (hp : p ∈ T) => (mem_product.mp (mem_filter.mp hp).1).1)]
    calc
      _ = ∑ _i ∈ B, (d+1) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => by
        have h := (mem_filter.mp hi).2
        exact Nat.le_trans h (card_le_card_of_injOn (fun j => (i,j)) (by
          intro j hj
          simp [T,hi,(mem_filter.mp hj).2]) (fun _ _ _ _ e => (Prod.mk.inj e).2))
  change B.card ≤ d
  by_contra! h
  have := Nat.mul_le_mul (Nat.le_refl (d+1)) h
  nlinarith

private theorem lineName {m n d t : ℕ} [Nonempty (Fin m)] (hn : 4*d+2*t+2 ≤ n)
    (E : Finset (Fin n × Fin n)) (L : Fin n × Fin n → Finset (Fin m))
    (hc : ∀ p ∈ E, (L p).card = 2) (hi : ∀ p ∈ E, ∀ q ∈ E, L p = L q → p = q)
    (f : Fin n → Fin n × Fin n) (hf : Function.Injective f) :
    ∃ b : Fin m, ∀ a : Fin m,
      n ≤ (univ.filter fun j => f j ∈ E ∧ a ∈ L (f j)).card + 2*d+t → a = b := by
  classical
  let F (a : Fin m) := univ.filter fun j => f j ∈ E ∧ a ∈ L (f j)
  by_cases h : ∃ b, n ≤ (F b).card + 2*d+t
  · obtain ⟨b,hb⟩ := h
    refine ⟨b,fun a ha => ?_⟩
    change n ≤ (F a).card + 2*d+t at ha
    by_contra hab
    have hsmall : (F a ∩ F b).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      have lab (j) (hj : j ∈ F a ∩ F b) : f j ∈ E ∧ L (f j) = {a,b} := by
        obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
        obtain ⟨he,ha'⟩ := (mem_filter.mp h₁).2
        exact ⟨he,pairOf (hc _ he) hab ha' (mem_filter.mp h₂).2.2⟩
      exact hf (hi _ (lab x hx).1 _ (lab y hy).1 ((lab x hx).2.trans (lab y hy).2.symm))
    have hcard := card_union_add_card_inter (F a) (F b)
    have bound := card_le_univ (F a ∪ F b)
    simp only [Fintype.card_fin] at bound
    omega
  · exact ⟨Classical.arbitrary _,fun a ha => False.elim (h ⟨a,ha⟩)⟩

private theorem heavy {m n d t : ℕ} (hm : m ≤ t*t)
    (E : Finset (Fin n × Fin n)) (L : Fin n × Fin n → Finset (Fin m))
    (hh : Eᶜ.card ≤ d*d) (a : Fin m) (hcap : (E.filter fun p => a ∈ L p).card ≤ m)
    (i j : Fin n)
    (hi : (univ.filter fun v : Fin n => (i,v) ∉ E).card ≤ d)
    (hj : (univ.filter fun u : Fin n => (u,j) ∉ E).card ≤ d)
    (hr : ∀ u v, (i,v) ∈ E → (u,j) ∈ E → (u,v) ∈ E →
      a ∉ L (i,v) → a ∉ L (u,j) → a ∈ L (u,v)) :
    n ≤ (univ.filter fun v : Fin n => (i,v) ∈ E ∧ a ∈ L (i,v)).card + 2*d+t ∨
    n ≤ (univ.filter fun u : Fin n => (u,j) ∈ E ∧ a ∈ L (u,j)).card + 2*d+t := by
  classical
  let miss (f : Fin n → Fin n × Fin n) := univ.filter fun x => f x ∈ E ∧ a ∉ L (f x)
  have split (f : Fin n → Fin n × Fin n) :
      n ≤ (univ.filter fun x => f x ∉ E).card + (miss f).card +
        (univ.filter fun x => f x ∈ E ∧ a ∈ L (f x)).card := by
    let A := univ.filter fun x => f x ∉ E
    let C := univ.filter fun x => f x ∈ E ∧ a ∈ L (f x)
    have h : (univ : Finset (Fin n)) ⊆ A ∪ miss f ∪ C := by
      intro x _
      by_cases e : f x ∈ E <;> by_cases l : a ∈ L (f x) <;> simp [A,miss,C,e,l]
    have h' := card_le_card h
    simp only [card_univ,Fintype.card_fin] at h'
    exact h'.trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  let R := miss fun u => (u,j)
  let C := miss fun v => (i,v)
  have sub : R ×ˢ C ⊆ Eᶜ ∪ E.filter (fun p => a ∈ L p) := by
    rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨hue,hu'⟩ := (mem_filter.mp hu).2
    obtain ⟨hve,hv'⟩ := (mem_filter.mp hv).2
    by_cases e : (u,v) ∈ E
    · exact mem_union_right _ (mem_filter.mpr ⟨e,hr _ _ hve hue e hv' hu'⟩)
    · exact mem_union_left _ (mem_compl.mpr e)
  have h := (card_le_card sub).trans (card_union_le ..)
  rw [card_product] at h
  by_contra! hn
  have s₁ := split fun u => (u,j)
  have s₂ := split fun v => (i,v)
  have hR : d+t+1 ≤ R.card := by dsimp only [R]; omega
  have hC : d+t+1 ≤ C.card := by dsimp only [C]; omega
  have := Nat.mul_le_mul hR hC
  nlinarith

private theorem many {n d : ℕ} (G N : Finset (Fin n)) (hg : Gᶜ.card ≤ d)
    (hn : Nᶜ.card ≤ d) : n ≤ (G ∩ N).card + 2*d := by
  have h := card_union_le Gᶜ Nᶜ
  rw [← compl_inter] at h
  have h' := card_compl_add_card (G ∩ N)
  simp only [Fintype.card_fin] at h'
  omega

end PEqualNP.Outside.L_lib_2926

open Finset PEqualNP.Outside.L_lib_2926

theorem PEqualNP.Outside.L_lib_2926 : (∀ m k n d t : ℕ, 6 ≤ k → k < m → m ≤ t*t →
  m+1+6*d+2*t ≤ 2*n → 4*d+2*t+2 ≤ n →
  ∀ (E : Finset (Fin n × Fin n)) (L : Fin n × Fin n → Finset (Fin m)),
    (∀ p ∈ E, (L p).card = 2) →
    (∀ p ∈ E, ∀ q ∈ E, L p = L q → p = q) →
    (∀ S : Finset (Fin m), S.card = k →
      ∃ row col : Fin n → Fin 3, ∀ p ∈ E, (row p.1 = col p.2 ↔ L p ⊆ S)) →
    d*d + E.card < n*n) := by
  classical
  intro m k n d t hk hkm hm hbudget hn E L hc hi realize
  by_contra! h
  have hh : Eᶜ.card ≤ d*d := by
    have h' := card_compl_add_card E
    simp only [Fintype.card_prod,Fintype.card_fin] at h'
    omega
  let RN (i : Fin n) := univ.filter fun j : Fin n => (i,j) ∈ E
  let CN (j : Fin n) := univ.filter fun i : Fin n => (i,j) ∈ E
  let R := univ.filter fun i : Fin n => (RN i)ᶜ.card ≤ d
  let C := univ.filter fun j : Fin n => (CN j)ᶜ.card ≤ d
  have comp {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P] :
      (univ.filter P)ᶜ = univ.filter fun x => ¬ P x := by ext; simp
  have rb : Rᶜ.card ≤ d := by
    simpa [R,RN,comp,not_le] using badLines Eᶜ hh id Function.injective_id
  have cb : Cᶜ.card ≤ d := by
    simpa [C,CN,comp,not_le] using badLines Eᶜ hh Prod.swap Prod.swap_injective
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  choose r hr using fun i : Fin n => lineName hn E L hc hi (fun j => (i,j))
    (fun _ _ he => (Prod.mk.inj he).2)
  choose c hcol using fun j : Fin n => lineName hn E L hc hi (fun i => (i,j))
    (fun _ _ he => (Prod.mk.inj he).1)
  have lab {i j : Fin n} (ir : i ∈ R) (jc : j ∈ C) (e : (i,j) ∈ E) :
      L (i,j) = {r i,c j} := by
    apply eq_of_subset_of_card_le
    · intro a ha
      have h₁ := (mem_filter.mp ir).2
      have h₂ := (mem_filter.mp jc).2
      rw [show (RN i)ᶜ = _ from comp _] at h₁
      rw [show (CN j)ᶜ = _ from comp _] at h₂
      rcases heavy hm E L hh a (capacity E L hc hi a) i j h₁ h₂
        (fun _ _ ei ej eu => rect hk hkm E L hc realize e ei ej eu ha) with h' | h'
      · simp [hr i a h']
      · simp [hcol j a h']
    · rw [hc _ e]; exact card_insert_le .. |>.trans (by simp)
  have re : R.Nonempty := by
    have h' := card_compl_add_card R
    simp only [Fintype.card_fin] at h'
    exact card_pos.mp (by omega)
  have ce : C.Nonempty := by
    have h' := card_compl_add_card C
    simp only [Fintype.card_fin] at h'
    exact card_pos.mp (by omega)
  obtain ⟨i,ir,j,jc,pivot⟩ : ∃ i ∈ R, ∃ j ∈ C,
      r i = c j ∨ ∀ u ∈ R, ∀ v ∈ C, r u ≠ c v := by
    by_cases ex : ∃ u ∈ R, ∃ v ∈ C, r u = c v
    · obtain ⟨u,hu,v,hv,e⟩ := ex; exact ⟨u,hu,v,hv,Or.inl e⟩
    · push Not at ex
      exact ⟨re.choose,re.choose_spec,ce.choose,ce.choose_spec,Or.inr ex⟩
  let A := R ∩ CN j
  let B := C ∩ RN i
  have ha := many R (CN j) rb (mem_filter.mp jc).2
  have hb := many C (RN i) cb (mem_filter.mp ir).2
  have la (u) (hu : u ∈ A) : (u,j) ∈ E ∧ L (u,j) = {r u,c j} := by
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hu
    exact ⟨(mem_filter.mp h₂).2,lab h₁ jc (mem_filter.mp h₂).2⟩
  have lb (v) (hv : v ∈ B) : (i,v) ∈ E ∧ L (i,v) = {r i,c v} := by
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
    exact ⟨(mem_filter.mp h₂).2,lab ir h₁ (mem_filter.mp h₂).2⟩
  have ca : (A.image r).card = A.card := card_image_of_injOn (by
    intro u hu v hv e
    exact (Prod.mk.inj (hi _ (la u hu).1 _ (la v hv).1 (by rw [(la u hu).2,(la v hv).2,e]))).1)
  have cc : (B.image c).card = B.card := card_image_of_injOn (by
    intro u hu v hv e
    exact (Prod.mk.inj (hi _ (lb u hu).1 _ (lb v hv).1 (by rw [(lb u hu).2,(lb v hv).2,e]))).2)
  have dis : Disjoint (A.image r) (B.image c) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,ev⟩ := mem_image.mp hy
    rcases pivot with ep | hsep
    · have eq := hi _ (la u hu).1 _ (lb v hv).1 (by rw [(la u hu).2,(lb v hv).2,ep,ev,pair_comm])
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have hs := hc _ (la u hu).1
      simp [(la u hu).2,ev] at hs
    · exact hsep _ (mem_inter.mp hu).1 _ (mem_inter.mp hv).1 ev.symm
  have bound := card_le_univ (A.image r ∪ B.image c)
  rw [card_union_of_disjoint dis, ca, cc,Fintype.card_fin] at bound
  change n ≤ A.card + 2*d at ha
  change n ≤ B.card + 2*d at hb
  omega
