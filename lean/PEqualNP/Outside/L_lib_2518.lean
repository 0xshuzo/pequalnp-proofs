import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2518_aux

open Finset
open scoped Classical

abbrev Word (t : ℕ) := Fin t → Bool
abbrev V (t : ℕ) := Sum (Fin t) (Word t × Fin 3)

noncomputable def dist {t : ℕ} (S : Finset (V t)) (s : Word t) : ℕ :=
  (univ.filter (fun j : Fin t => decide (Sum.inl j ∈ S) ≠ s j)).card

noncomputable def term {t : ℕ} (S : Finset (V t)) (s : Word t) : ℤ :=
  1 + if Sum.inr (s, (0 : Fin 3)) ∈ S ∧ Sum.inr (s, (1 : Fin 3)) ∈ S
      then (dist S s : ℤ) - 1 else 0

noncomputable def loss {t : ℕ} (S : Finset (V t)) : ℤ := ∑ s : Word t, term S s

noncomputable def quad {t : ℕ} (S : Finset (V t)) (i j : V t) : ℤ :=
  loss (insert i (insert j S)) - loss (insert i S) - loss (insert j S) + loss S

def PairAt {t : ℕ} (s : Word t) (u v : Word t × Fin 3) :=
  (u = (s,0) ∧ v = (s,1)) ∨ (u = (s,1) ∧ v = (s,0))

lemma dist_insert {t : ℕ} (S : Finset (V t)) (u : Word t × Fin 3) (s : Word t) :
    dist (insert (Sum.inr u) S) s = dist S s := by simp [dist]

lemma term_ignored {t : ℕ} (S : Finset (V t)) (s : Word t) (u : Word t × Fin 3)
    (h : ¬(u = (s,0) ∨ u = (s,1))) : term (insert (Sum.inr u) S) s = term S s := by
  simp [term, dist_insert, Ne.symm (fun e => h (Or.inl e)), Ne.symm (fun e => h (Or.inr e))]

lemma term_delta {t : ℕ} (S : Finset (V t)) (s : Word t) (u v : Word t × Fin 3)
    (hu : Sum.inr u ∉ S) (hv : Sum.inr v ∉ S) (hne : u ≠ v) :
    term (insert (Sum.inr u) (insert (Sum.inr v) S)) s -
      term (insert (Sum.inr u) S) s - term (insert (Sum.inr v) S) s + term S s =
      if PairAt s u v then (dist S s : ℤ) - 1 else 0 := by
  classical
  by_cases h₁ : u = (s,0) ∨ u = (s,1)
  · by_cases h₂ : v = (s,0) ∨ v = (s,1)
    · rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact False.elim (hne rfl)
      · simp [term, dist_insert, PairAt, hu, hv]
      · simp [term, dist_insert, PairAt, hu, hv]
      · exact False.elim (hne rfl)
    · have hpair : ¬PairAt s u v := fun h => h₂ (h.elim (Or.inr ∘ And.right) (Or.inl ∘ And.right))
      rw [insert_comm, term_ignored (insert (Sum.inr u) S) s v h₂, term_ignored S s v h₂,
        ite_eq_right hpair]
      ring
  · have hpair : ¬PairAt s u v := fun h => h₁ (h.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left))
    rw [term_ignored (insert (Sum.inr v) S) s u h₁, term_ignored S s u h₁, ite_eq_right hpair]
    ring

lemma quad_eq {t : ℕ} (S : Finset (V t)) (u v : Word t × Fin 3)
    (hu : Sum.inr u ∉ S) (hv : Sum.inr v ∉ S) (hne : u ≠ v) :
    quad S (Sum.inr u) (Sum.inr v) = if PairAt u.1 u v then (dist S u.1 : ℤ) - 1 else 0 := by
  classical
  unfold quad loss
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  calc
    _ = ∑ s : Word t, if PairAt s u v then (dist S s : ℤ) - 1 else 0 :=
      sum_congr rfl (fun s _ => term_delta S s u v hu hv hne)
    _ = _ := by
      apply sum_eq_single u.1
      · intro s _ hs
        apply ite_eq_right
        intro hp
        exact hs (hp.elim (fun h => (congrArg Prod.fst h.1).symm)
          (fun h => (congrArg Prod.fst h.1).symm))
      · simp

def Good (t : ℕ) (D B : Finset (V t)) : Prop :=
  ∀ S : Finset (V t), S ∩ D = B → ∀ i j k : V t,
    i ∉ S ∪ D → j ∉ S ∪ D → k ∉ S ∪ D → i ≠ j → j ≠ k → i ≠ k →
    min (quad S i j) (quad S j k) ≤ quad S i k

def Tree (t : ℕ) : ℕ → Finset (V t) → Finset (V t) → Prop :=
  Nat.rec (motive := fun _ => Finset (V t) → Finset (V t) → Prop) (Good t)
    (fun _ next D B => Good t D B ∨ ∃ i : V t, i ∉ D ∧
      next (insert i D) B ∧ next (insert i D) (insert i B))

noncomputable def bits {t : ℕ} (s : Word t) : Finset (V t) :=
  univ.filter (fun v => Sum.elim (fun j => s j = true) (fun _ => False) v)

noncomputable def selector {t : ℕ} (S : Finset (V t)) : Word t :=
  fun i => decide (Sum.inl i ∈ S)

lemma must_hit {t : ℕ} {D B : Finset (V t)} (h : Good t D B) (sub : B ⊆ D) (s : Word t)
    (agree : ∀ j, Sum.inl j ∈ D → selector B j = s j) :
    ∃ u : Fin 3, Sum.inr (s,u) ∈ D := by
  classical
  by_contra miss
  let S := B ∪ (bits s \ D)
  have hs : S ∩ D = B := by
    ext v
    simp only [S, mem_inter, mem_union, mem_sdiff]
    have h := @sub v
    tauto
  have sS : ∀ j, selector S j = s j := by
    intro j
    by_cases hD : Sum.inl j ∈ D
    · simpa [selector,S,hD] using agree j hD
    · have hB : Sum.inl j ∉ B := fun hh => hD (sub hh)
      cases he : s j <;> simp [selector,S,bits,hD,hB,he]
  have hzero : dist S s = 0 := by
    simp [dist, show ∀ j, decide (Sum.inl j ∈ S) = s j from sS]
  have out (u : Fin 3) : Sum.inr (s,u) ∉ S ∪ D := by
    have hn : Sum.inr (s,u) ∉ D := fun h => miss ⟨u,h⟩
    have hnB : Sum.inr (s,u) ∉ B := fun h => hn (sub h)
    simp [S,bits,hn,hnB]
  have notS (u : Fin 3) : Sum.inr (s,u) ∉ S := fun hh => out u (mem_union_left _ hh)
  have bad := h S hs (Sum.inr (s,0)) (Sum.inr (s,2)) (Sum.inr (s,1))
    (out 0) (out 2) (out 1) (by simp) (by simp) (by simp)
  rw [quad_eq _ _ _ (notS 0) (notS 2) (by simp),
    quad_eq _ _ _ (notS 2) (notS 1) (by simp),
    quad_eq _ _ _ (notS 0) (notS 1) (by simp)] at bad
  simpa [PairAt,hzero] using bad

lemma good_cost {t : ℕ} {D B : Finset (V t)} (h : Good t D B) (sub : B ⊆ D) :
    t+1 ≤ D.card := by
  classical
  let K := univ.filter (fun j : Fin t => Sum.inl j ∈ D)
  let J := (univ : Finset (Fin t)) \ K
  let A : Finset (V t) := K.map ⟨Sum.inl,Sum.inl_injective⟩
  let T := D \ A
  have aSub : A ⊆ D := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    exact (mem_filter.mp hj).2
  let complete (w : J → Bool) (j : Fin t) : Bool :=
    if h : j ∈ J then w ⟨j,h⟩ else selector B j
  have agree (w : J → Bool) (j : Fin t) (hj : Sum.inl j ∈ D) :
      selector B j = complete w j := by simp [complete,J,K,hj]
  have num (w : J → Bool) := must_hit h sub (complete w) (agree w)
  choose g hg using num
  let inj (w : J → Bool) : T := ⟨Sum.inr (complete w,g w),mem_sdiff.mpr ⟨hg w,by simp [A]⟩⟩
  have hi : Function.Injective inj := by
    intro x y he
    have hw : complete x = complete y := congrArg Prod.fst
      (Sum.inr.inj (congrArg Subtype.val he))
    funext j
    simpa [complete,j.2] using congrFun hw j.1
  have jCard : J.card = t-K.card := by simp [J,card_sdiff_of_subset (subset_univ K)]
  have tCard : T.card = D.card-K.card := by simp [T,card_sdiff_of_subset aSub,A]
  have c := Fintype.card_le_of_injective inj hi
  simp [Fintype.card_fun,jCard,tCard] at c
  have powbound (j : ℕ) : j+1 ≤ 2^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      omega
  have p := powbound (t-K.card)
  have kCard : K.card ≤ t := by simpa using card_le_card (subset_univ K)
  have aCard : K.card ≤ D.card := by
    simpa [A] using card_le_card aSub
  omega

lemma tree_cost {t : ℕ} (r : ℕ) {D B : Finset (V t)} (h : Tree t r D B) (sub : B ⊆ D) :
    t+1 ≤ D.card+r := by
  induction r generalizing D B with
  | zero => simpa using good_cost h sub
  | succ r ih =>
    rcases h with h | ⟨i,hi,hleft,_⟩
    · have := good_cost h sub
      omega
    · have hc := ih hleft (sub.trans (subset_insert _ _))
      rw [card_insert_of_notMem hi] at hc
      omega

lemma tree_grows {t : ℕ} (r : ℕ) {D B : Finset (V t)} (h : Tree t r D B) :
    Tree t (r+1) D B := by
  induction r generalizing D B with
  | zero => exact Or.inl h
  | succ r ih =>
    rcases h with h | ⟨i,hi,l,r⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,hi,ih l,ih r⟩

lemma no_two {t : ℕ} {u v w : Word t × Fin 3} (h : PairAt u.1 u v) (h' : PairAt v.1 v w) :
    u = w := by
  rcases h with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;> rcases h' with ⟨hv',hw⟩ | ⟨hv',hw⟩
  · exact False.elim (by have e := congrArg Prod.snd (hv.symm.trans hv'); simp at e)
  · exact hu.trans (by have e := congrArg Prod.fst hv; simpa [e] using hw.symm)
  · exact hu.trans (by have e := congrArg Prod.fst hv; simpa [e] using hw.symm)
  · exact False.elim (by have e := congrArg Prod.snd (hv.symm.trans hv'); simp at e)

lemma all_good {t : ℕ} {D B : Finset (V t)}
    (known : ∀ i : Fin t, Sum.inl i ∈ D)
    (kill : Sum.inr (selector B, (0 : Fin 3)) ∈ D) : Good t D B := by
  classical
  intro S eq i j k hi hj hk hij hjk hik
  have step (j : Fin t) : selector B j = selector S j := by
    have hh : Sum.inl j ∈ B ↔ Sum.inl j ∈ S := by rw [← eq]; simp [known j]
    by_cases h : Sum.inl j ∈ S
    · simp [selector,h,hh.mpr h]
    · have hB : Sum.inl j ∉ B := fun hB => h (hh.mp hB)
      simp [selector,h,hB]
  have out : ∀ {x : V t}, x ∉ S ∪ D → ∃ u, x = Sum.inr u := by
    intro x hx
    cases x with
    | inl a => exact False.elim (hx (mem_union_right _ (known a)))
    | inr u => exact ⟨u,rfl⟩
  obtain ⟨u,rfl⟩ := out hi
  obtain ⟨v,rfl⟩ := out hj
  obtain ⟨w,rfl⟩ := out hk
  have calcq {u v : Word t × Fin 3} (hu : Sum.inr u ∉ S ∪ D) (hv : Sum.inr v ∉ S ∪ D)
      (hn : (Sum.inr u : V t) ≠ Sum.inr v) :
      quad S (Sum.inr u) (Sum.inr v) =
        if PairAt u.1 u v then (dist S u.1 : ℤ) - 1 else 0 :=
    quad_eq S u v (fun h => hu (mem_union_left _ h)) (fun h => hv (mem_union_left _ h))
      (fun h => hn (congrArg Sum.inr h))
  have nn (h : PairAt u.1 u w) : (0 : ℤ) ≤ (dist S u.1 : ℤ) - 1 := by
    have hne : u.1 ≠ selector S := by
      intro hh
      have he : selector B = u.1 := (funext step).trans hh.symm
      rcases h with ⟨hu,_⟩ | ⟨_,hw⟩
      · apply hi
        exact mem_union_right _ (hu.symm ▸ he ▸ kill)
      · apply hk
        exact mem_union_right _ (hw.symm ▸ he ▸ kill)
    have hpos : 0 < dist S u.1 := by
      apply card_pos.mpr
      by_contra empty
      apply hne
      funext a
      by_contra he
      exact empty ⟨a, mem_filter.mpr ⟨mem_univ _, fun e => he e.symm⟩⟩
    omega
  have nn' : 0 ≤ quad S (Sum.inr u) (Sum.inr w) := by
    rw [calcq hi hk hik]
    split
    next h => exact nn h
    next => exact le_rfl
  by_cases uv : PairAt u.1 u v
  · by_cases vw : PairAt v.1 v w
    · exact False.elim (hik (congrArg Sum.inr (no_two uv vw)))
    · have ez : quad S (Sum.inr v) (Sum.inr w) = 0 := (calcq hj hk hjk).trans (ite_eq_right vw)
      exact (min_le_right _ _).trans (ez.symm ▸ nn')
  · have ez : quad S (Sum.inr u) (Sum.inr v) = 0 := (calcq hi hj hij).trans (ite_eq_right uv)
    exact (min_le_left _ _).trans (ez.symm ▸ nn')

lemma query_all {t : ℕ} (J : Finset (Fin t)) :
    ∀ D B, B ⊆ D → (∀ j : Fin t, j ∉ J → Sum.inl j ∈ D) →
      Tree t (J.card+1) D B := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro D B _ hk
    have all (i : Fin t) : Sum.inl i ∈ D := hk i (by simp)
    let k : V t := Sum.inr (selector B,0)
    by_cases hm : k ∈ D
    · exact Or.inl (all_good all hm)
    · have eql : selector (insert k B) = selector B := by
        funext i
        simp [selector,k]
      exact Or.inr ⟨k,hm,
        all_good (fun i => mem_insert_of_mem (all i)) (mem_insert_self _ _),
        all_good (fun i => mem_insert_of_mem (all i)) (by rw [eql]; exact mem_insert_self _ _)⟩
  | @insert i J hm ih =>
    intro D B sub all
    rw [card_insert_of_notMem hm]
    by_cases hi : Sum.inl i ∈ D
    · apply tree_grows
      apply ih D B sub
      intro j hj
      by_cases h : j = i
      · simpa [h] using hi
      · exact all j (by simp [h,hj])
    · have all' (j : Fin t) (hj : j ∉ J) : Sum.inl j ∈ insert (Sum.inl i) D := by
        by_cases h : j = i
        · simp [h]
        · exact mem_insert_of_mem (all j (by simp [h,hj]))
      exact Or.inr ⟨Sum.inl i,hi,
        ih _ _ (sub.trans (subset_insert _ _)) all',
        ih _ _ (insert_subset_insert _ sub) all'⟩

lemma static_cost {t : ℕ} (D : Finset (V t)) (h : ∀ B ⊆ D, Good t D B) :
    2^t ≤ D.card := by
  classical
  have seen (s : Word t) : ∃ u : Fin 3, Sum.inr (s,u) ∈ D := by
    let B := bits s ∩ D
    apply must_hit (h B (fun _ hb => (mem_inter.mp hb).2)) (fun _ hb => (mem_inter.mp hb).2) s
    intro j hj
    cases he : s j <;> simp [selector,B,bits,hj,he]
  choose z hz using seen
  let f (s : Word t) : D := ⟨Sum.inr (s,z s),hz s⟩
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst (Sum.inr.inj (congrArg Subtype.val h))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

lemma claims (t : ℕ) : (∀ r : ℕ, Tree t r ∅ ∅ ↔ t+1 ≤ r) ∧
    ∀ D : Finset (V t), (∀ B ⊆ D, Good t D B) → 2^t ≤ D.card := by
  refine ⟨?_,static_cost⟩
  intro r
  constructor
  · intro h
    simpa using tree_cost r h (empty_subset _)
  · intro hr
    have small : Tree t (t+1) ∅ ∅ := by
      simpa using query_all (univ : Finset (Fin t)) ∅ ∅ (empty_subset _) (by simp)
    have mono : Monotone (fun r => Tree t r ∅ ∅) :=
      monotone_nat_of_le_succ (fun n => tree_grows n)
    exact (show Tree t (t+1) ∅ ∅ → Tree t r ∅ ∅ from mono hr) small

end PEqualNP.Outside.L_lib_2518_aux

theorem PEqualNP.Outside.L_lib_2518 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ t : Nat,
  let V := Sum (Fin t) ((Fin t → Bool) × Fin 3)
  let dist := fun (S : Finset V) (s : Fin t → Bool) =>
    (Finset.univ.filter (fun j : Fin t => decide (Sum.inl j ∈ S) ≠ s j)).card
  let f := fun S : Finset V => ∑ s : Fin t → Bool,
    ((1 : Int) + if Sum.inr (s, (0 : Fin 3)) ∈ S ∧ Sum.inr (s, (1 : Fin 3)) ∈ S
      then (dist S s : Int) - 1 else 0)
  let q := fun (S : Finset V) (i j : V) =>
    f (insert i (insert j S)) - f (insert i S) - f (insert j S) + f S
  let good := fun (D B : Finset V) =>
    ∀ S : Finset V, S ∩ D = B → ∀ i j k : V,
      i ∉ S ∪ D → j ∉ S ∪ D → k ∉ S ∪ D → i ≠ j → j ≠ k → i ≠ k →
      min (q S i j) (q S j k) ≤ q S i k
  let tree := Nat.rec (motive := fun _ => Finset V → Finset V → Prop) good
    (fun _ next D B => good D B ∨ ∃ i : V, i ∉ D ∧
      next (insert i D) B ∧ next (insert i D) (insert i B))
  (∀ r : Nat, tree r ∅ ∅ ↔ t+1 ≤ r) ∧
    ∀ D : Finset V, (∀ B ⊆ D, good D B) → 2^t ≤ D.card := by
  classical
  intro t V dist f q good tree
  have de (S : Finset V) (s : Fin t → Bool) :
      dist S s = PEqualNP.Outside.L_lib_2518_aux.dist S s := by
    unfold dist PEqualNP.Outside.L_lib_2518_aux.dist
    apply congrArg Finset.card
    ext j
    by_cases h : Sum.inl j ∈ S <;> simp [h]
  have fe : f = @PEqualNP.Outside.L_lib_2518_aux.loss t := by
    funext S
    unfold f PEqualNP.Outside.L_lib_2518_aux.loss
    refine Finset.sum_congr (by ext s; simp) (fun s _ => ?_)
    unfold PEqualNP.Outside.L_lib_2518_aux.term
    rw [de]
    by_cases h : Sum.inr (s, (0 : Fin 3)) ∈ S ∧ Sum.inr (s, (1 : Fin 3)) ∈ S <;> simp [h]
  have qe : q = @PEqualNP.Outside.L_lib_2518_aux.quad t := by
    funext S i j
    unfold q PEqualNP.Outside.L_lib_2518_aux.quad
    rw [fe]
    congr!
  have ge : good = PEqualNP.Outside.L_lib_2518_aux.Good t := by
    funext D B
    unfold good PEqualNP.Outside.L_lib_2518_aux.Good
    rw [qe]
    congr!
  have te : tree = PEqualNP.Outside.L_lib_2518_aux.Tree t := by
    unfold tree PEqualNP.Outside.L_lib_2518_aux.Tree
    rw [ge]
    congr!
  rw [te,ge]
  exact PEqualNP.Outside.L_lib_2518_aux.claims t
