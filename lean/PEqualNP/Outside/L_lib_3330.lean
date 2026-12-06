import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3330_aux

private abbrev Graph (n h : Nat) := SimpleGraph (Fin n ⊕ Fin h)
private abbrev Coloring (n h : Nat) := (Fin n ⊕ Fin h) → Fin 3

private noncomputable def select {A : Type} (S : Finset A) (p : A → Prop) : Finset A :=
  @Finset.filter _ p (fun _ => Classical.propDecidable _) S

private theorem mem_select {A : Type} {S : Finset A} {p : A → Prop} {x : A} :
    x ∈ select S p ↔ x ∈ S ∧ p x := by simp only [select,Finset.mem_filter]

private noncomputable def stat {A : Type} [Fintype A] (p : A → Prop) := select Finset.univ p

private theorem mem_stat {A : Type} [Fintype A] {p : A → Prop} {x : A} :
    x ∈ stat p ↔ p x := by simp only [stat,mem_select,Finset.mem_univ,true_and]

private noncomputable def nb {A : Type} [Fintype A] (G : SimpleGraph A) (v : A) := stat (G.Adj v)

private noncomputable def supp {n h : Nat} (G : Graph n h) (x : Fin h) :=
  stat (fun i : Fin n => G.Adj (Sum.inr x) (Sum.inl i))

private noncomputable def priv {n h : Nat} (G : Graph n h) (i : Fin n) :=
  stat (fun x : Fin h => supp G x = {i})

private noncomputable def nei {n h : Nat} (G : Graph n h) (i : Fin n) :=
  stat (fun x : Fin h => i ∈ supp G x)

private noncomputable def multi {n h : Nat} (G : Graph n h) (i : Fin n) :=
  select (nei G i) (fun x => 2 ≤ (supp G x).card)

private theorem mem_nb {A : Type} [Fintype A] {G : SimpleGraph A} {x y : A} :
    y ∈ nb G x ↔ G.Adj x y := mem_stat

private theorem mem_supp {n h : Nat} {G : Graph n h} {i : Fin n} {x : Fin h} :
    i ∈ supp G x ↔ G.Adj (Sum.inr x) (Sum.inl i) := mem_stat

private theorem mem_priv {n h : Nat} {G : Graph n h} {i : Fin n} {x : Fin h} :
    x ∈ priv G i ↔ supp G x = {i} := mem_stat

private theorem mem_nei {n h : Nat} {G : Graph n h} {i : Fin n} {x : Fin h} :
    x ∈ nei G i ↔ i ∈ supp G x := mem_stat

private theorem mem_multi {n h : Nat} {G : Graph n h} {i : Fin n} {x : Fin h} :
    x ∈ multi G i ↔ i ∈ supp G x ∧ 2 ≤ (supp G x).card := by
  simp only [multi,mem_select,mem_nei]

private def proper {n h : Nat} (G : Graph n h) (c : Coloring n h) :=
  ∀ u v, G.Adj u v → c u ≠ c v

private def threshold {n h : Nat} (G : Graph n h) (d s : Nat) :=
  ∀ S : Finset (Fin n), S.card ≤ 2*d+s ↔ ∃ (c : Coloring n h) (a : Fin 3),
    proper G c ∧ ∀ i ∈ S, c (Sum.inl i) ≠ a

private def capped {n h : Nat} (G : Graph n h) :=
  ∀ v : Fin n ⊕ Fin h, (nb G v).card +
    @ite Nat (∃ i : Fin n, v = Sum.inl i) (Classical.propDecidable _) 1 0 ≤ 4

private theorem cap_port {n h : Nat} {G : Graph n h} (hc : capped G) (i : Fin n) :
    (nb G (Sum.inl i)).card ≤ 3 := by
  have he := hc (Sum.inl i)
  rw [ite_eq_left (show ∃ j : Fin n, Sum.inl i = Sum.inl j from ⟨i,rfl⟩)] at he
  omega

private theorem cap_hidden {n h : Nat} {G : Graph n h} (hc : capped G) (x : Fin h) :
    (nb G (Sum.inr x)).card ≤ 4 := (Nat.le_add_right _ _).trans (hc _)

private theorem supp_image {n h : Nat} (G : Graph n h) (x : Fin h) :
    ((supp G x).image (Sum.inl : Fin n → Fin n ⊕ Fin h)) ⊆ nb G (Sum.inr x) := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  exact mem_nb.mpr (mem_supp.mp hi)

private theorem supp_le {n h : Nat} {G : Graph n h} (hc : capped G) (x : Fin h) :
    (supp G x).card ≤ 4 := by
  have he := Finset.card_le_card (supp_image G x)
  rw [Finset.card_image_of_injective _ Sum.inl_injective] at he
  exact he.trans (cap_hidden hc x)

private theorem pure_hidden {n h : Nat} {G : Graph n h} (hc : capped G) (x y : Fin h)
    (he : (supp G x).card = 4) : ¬ G.Adj (Sum.inr x) (Sum.inr y) := by
  have hS := supp_image G x
  have hcard := cap_hidden hc x
  have hx : nb G (Sum.inr x) = (supp G x).image Sum.inl := by
    symm
    refine Finset.eq_of_subset_of_card_le hS ?_
    rw [Finset.card_image_of_injective _ Sum.inl_injective,he]
    exact hcard
  intro hy
  have ht : Sum.inr y ∈ nb G (Sum.inr x) := mem_nb.mpr hy
  rw [hx] at ht
  obtain ⟨_,_,hn⟩ := Finset.mem_image.mp ht
  cases hn

private theorem nei_le {n h : Nat} {G : Graph n h} (hc : capped G) (i : Fin n) :
    (nei G i).card ≤ 3 := by
  have hS : (nei G i).image (Sum.inr : Fin h → Fin n ⊕ Fin h) ⊆ nb G (Sum.inl i) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have hh : G.Adj (Sum.inr y) (Sum.inl i) := mem_supp.mp (mem_nei.mp hy)
    exact mem_nb.mpr hh.symm
  have hh := Finset.card_le_card hS
  rw [Finset.card_image_of_injective _ Sum.inr_injective] at hh
  exact hh.trans (cap_port hc i)

private theorem priv_nei {n h : Nat} {G : Graph n h} {i : Fin n} {x : Fin h} (hx : x ∈ priv G i) :
    x ∈ nei G i := mem_nei.mpr ((mem_priv.mp hx).symm ▸ Finset.mem_singleton_self i)

private theorem multi_le {n h : Nat} {G : Graph n h} (hc : capped G) (i : Fin n) :
    (multi G i).card ≤ 3 :=
  (Finset.card_le_card (fun _ hx => (mem_select.mp hx).1)).trans (nei_le hc i)

private theorem multi_le_two {n h : Nat} {G : Graph n h} (hc : capped G)
    {i : Fin n} {x : Fin h} (hx : x ∈ priv G i) : (multi G i).card ≤ 2 := by
  have hN := nei_le hc i
  have hS : multi G i ⊆ (nei G i).erase x := by
    intro y hy
    obtain ⟨hm,hd⟩ := mem_select.mp hy
    refine Finset.mem_erase.mpr ⟨?_,hm⟩
    intro he
    subst y
    rw [mem_priv.mp hx,Finset.card_singleton] at hd
    omega
  have hh := Finset.card_le_card hS
  rw [Finset.card_erase_of_mem (priv_nei hx)] at hh
  omega

private theorem all_multi_if_no_priv {n h : Nat} {G : Graph n h} {i : Fin n}
    (hi : priv G i = ∅) {x : Fin h} (hx : x ∈ nei G i) : x ∈ multi G i := by
  refine mem_select.mpr ⟨hx,?_⟩
  by_contra hd
  have hp : (supp G x).card = 1 := by
    have hh := Finset.card_pos.mpr ⟨i,mem_nei.mp hx⟩
    omega
  have hs : supp G x = {i} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (mem_nei.mp hx)) (by simp [hp])).symm
  have hf : x ∈ priv G i := mem_priv.mpr hs
  rw [hi] at hf
  exact Finset.notMem_empty _ hf

private noncomputable def level {n h : Nat} (c : Coloring n h) (a : Fin 3) :=
  stat (fun i : Fin n => c (Sum.inl i) = a)

private theorem mem_level {n h : Nat} {c : Coloring n h} {a : Fin 3} {i : Fin n} :
    i ∈ level c a ↔ c (Sum.inl i) = a := mem_stat

private theorem level_total {n h : Nat} (c : Coloring n h) :
    (∑ a : Fin 3, (level c a).card) = n := by
  classical
  simp only [level,stat,select,Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : Fin n, (1:Nat) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (c (Sum.inl i))]
      · exact ite_eq_left rfl
      · intro a _ ha
        exact ite_eq_right (fun h => ha h.symm)
      · simp
    _ = n := by simp

private theorem level_min {d s h : Nat} {G : Graph (3*d+s) h} (hT : threshold G d s)
    {c : Coloring (3*d+s) h} (hc : proper G c) (a : Fin 3) : d ≤ (level c a).card := by
  let S := (Finset.univ : Finset (Fin (3*d+s))) \ level c a
  have hS : S.card ≤ 2*d+s := (hT S).mpr ⟨c,a,hc,fun i hi hv => (Finset.mem_sdiff.mp hi).2 (mem_level.mpr hv)⟩
  change ((Finset.univ : Finset (Fin (3*d+s))) \ level c a).card ≤ _ at hS
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at hS
  omega

private theorem level_max {d s h : Nat} {G : Graph (3*d+s) h} (hT : threshold G d s)
    {c : Coloring (3*d+s) h} (hc : proper G c) (a : Fin 3) : (level c a).card ≤ d+s := by
  have htotal := level_total c
  have hsum := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 3)))
    (f := fun j => (level c j).card) (Finset.mem_univ a)
  rw [htotal] at hsum
  have hlow : 2*d ≤ ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase a, (level c j).card := by
    calc
      _ = ∑ _ ∈ (Finset.univ : Finset (Fin 3)).erase a, d := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => level_min hT hc j
  omega

private theorem exact_level {d s h : Nat} {G : Graph (3*d+s) h} (hT : threshold G d s)
    (T : Finset (Fin (3*d+s))) (ht : T.card = d) :
    ∃ (c : Coloring (3*d+s) h) (a : Fin 3), proper G c ∧ level c a = T := by
  let S := (Finset.univ : Finset (Fin (3*d+s))) \ T
  have hS : S.card ≤ 2*d+s := by
    change ((Finset.univ : Finset (Fin (3*d+s))) \ T).card ≤ _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,ht]
    omega
  obtain ⟨c,a,hc,h⟩ := (hT S).mp hS
  refine ⟨c,a,hc,Finset.eq_of_subset_of_card_le ?_ (by rw [ht]; exact level_min hT hc a)⟩
  intro i hi
  by_contra hn
  exact h i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩) (mem_level.mp hi)

private theorem independent_ports {d s h : Nat} {G : Graph (3*d+s) h} (hT : threshold G d s)
    (hd : 2 ≤ d) : ∀ i j : Fin (3*d+s), ¬ G.Adj (Sum.inl i) (Sum.inl j) := by
  intro i j he
  obtain ⟨T,hTsub,_,hTC⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ ({i,j} : Finset (Fin (3*d+s))))
    (Finset.card_le_two.trans hd) (by simp; omega : d ≤ (Finset.univ : Finset (Fin (3*d+s))).card)
  obtain ⟨c,a,hc,ha⟩ := exact_level hT T hTC
  have hcol (u : Fin (3*d+s)) (hu : u ∈ T) : c (Sum.inl u) = a := mem_level.mp (ha.symm ▸ hu)
  exact hc _ _ he ((hcol i (hTsub (by simp))).trans (hcol j (hTsub (by simp))).symm)

private theorem move_bound {d s h : Nat} {G : Graph (3*d+s) h}
    (hT : threshold G d s) (hd : 2 ≤ d)
    {c : Coloring (3*d+s) h} {a : Fin 3} (hc : proper G c) (h₀ : (level c a).card = d)
    (U : Finset (Fin (3*d+s))) (hdis : Disjoint U (level c a))
    (ok : ∀ i ∈ U, ∀ x, i ∈ supp G x → c (Sum.inr x) ≠ a) : U.card ≤ s := by
  let g : Coloring (3*d+s) h := Sum.elim (fun i => if i ∈ U then a else c (Sum.inl i))
    (fun x => c (Sum.inr x))
  have hp : proper G g := by
    have hi (i : Fin (3*d+s)) (x : Fin h) (he : G.Adj (Sum.inl i) (Sum.inr x)) :
        g (Sum.inl i) ≠ g (Sum.inr x) := by
      change (if i ∈ U then a else c (Sum.inl i)) ≠ c (Sum.inr x)
      by_cases hu : i ∈ U
      · rw [ite_eq_left hu]
        exact (ok i hu x (mem_supp.mpr he.symm)).symm
      · rw [ite_eq_right hu]
        exact hc _ _ he
    rintro (i | x) (j | y) he
    · exact False.elim (independent_ports hT hd i j he)
    · exact hi i y he
    · exact (hi j x he.symm).symm
    · exact hc _ _ he
  have hEq : level g a = U ∪ level c a := by
    ext i
    rw [mem_level,Finset.mem_union,mem_level]
    change ((if i ∈ U then a else c (Sum.inl i)) = a) ↔ _
    by_cases hi : i ∈ U
    · rw [ite_eq_left hi]
      simp [hi]
    · rw [ite_eq_right hi]
      simp [hi]
  have hmax := level_max hT hp a
  rw [hEq,Finset.card_union_of_disjoint hdis,h₀] at hmax
  omega

private theorem independent_large {A : Type} [DecidableEq A] (G : SimpleGraph A) (D : Nat)
    (S : Finset A) :
    (∀ a ∈ S, (select S (G.Adj a)).card ≤ D) →
      ∃ U ⊆ S, (∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b) ∧ S.card ≤ (D+1)*U.card := by
  refine Finset.strongInductionOn S ?_
  intro S ih hd
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    let N := select S (G.Adj a)
    let T := (S \ N).erase a
    have hN : N ⊆ S := fun x hx => (mem_select.mp hx).1
    have hAt : a ∈ S \ N := Finset.mem_sdiff.mpr ⟨ha,fun h => G.irrefl (mem_select.mp h).2⟩
    have hSA := Finset.erase_ssubset hAt
    have hsub : S \ N ⊆ S := Finset.sdiff_subset
    have hTs : T ⊂ S := hSA.trans_le hsub
    have hcard : S.card ≤ T.card + D+1 := by
      have hcap : N.card ≤ D := hd a ha
      have hTc : T.card = S.card - N.card - 1 := by
        rw [Finset.card_erase_of_mem hAt,Finset.card_sdiff_of_subset hN]
      have hNb := Finset.card_le_card hN
      omega
    obtain ⟨U,hu,huP,huC⟩ := ih T hTs (fun v hv =>
      (Finset.card_le_card (show select T (G.Adj v) ⊆ select S (G.Adj v) from fun x hx =>
        mem_select.mpr ⟨hTs.le (mem_select.mp hx).1,(mem_select.mp hx).2⟩)).trans (hd v (hTs.le hv)))
    have hnu : a ∉ U := fun h => Finset.notMem_erase a _ (hu h)
    have hadj (b : A) (hb : b ∈ U) : ¬ G.Adj a b := by
      obtain ⟨hbS,hbN⟩ := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hu hb))
      exact fun he => hbN (mem_select.mpr ⟨hbS,he⟩)
    refine ⟨insert a U,Finset.insert_subset_iff.mpr ⟨ha,hu.trans hTs.le⟩,?_,?_⟩
    · intro x hx y hy he
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        rcases Finset.mem_insert.mp hy with hy | hy
        · subst y
          exact G.irrefl he
        · exact hadj y hy he
      · rcases Finset.mem_insert.mp hy with hy | hy
        · subst y
          exact hadj x hx he.symm
        · exact huP x hx y hy he
    · rw [Finset.card_insert_of_notMem hnu,Nat.mul_add,mul_one]
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    exact ⟨∅,Finset.Subset.refl _,by simp,by simp⟩

private noncomputable def aff {n h : Nat} (G : Graph n h) (A : Finset (Fin n)) :=
  A.biUnion (multi G)

private theorem mem_aff {n h : Nat} {G : Graph n h} {A : Finset (Fin n)} {x : Fin h} :
    x ∈ aff G A ↔ ∃ i ∈ A, i ∈ supp G x ∧ 2 ≤ (supp G x).card := by
  simp only [aff,Finset.mem_biUnion,mem_multi]

private structure Pick {A : Type} (S : Finset (Finset A)) (X : Finset A) where
  lo : Finset A
  hi : Finset A
  hLo : lo ∈ S
  hHi : hi ∈ S
  sep : lo ≠ hi
  hitLo : ∃ x ∈ X, x ∈ lo
  hitHi : ∃ x ∈ X, x ∈ hi

private theorem pick_pair {A : Type} [DecidableEq A] (S : Finset (Finset A)) (X : Finset A)
    (hX : X.Nonempty) (hSub : X ⊆ S.biUnion id) (hNo : ∀ A ∈ S, ¬ X ⊆ A) :
    Nonempty (Pick S X) := by
  obtain ⟨x,hx⟩ := hX
  obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp (hSub hx)
  have he : ∃ y ∈ X, y ∉ a := by by_contra! h; exact hNo a ha h
  obtain ⟨y,hy,hya⟩ := he
  obtain ⟨b,hb,hyb⟩ := Finset.mem_biUnion.mp (hSub hy)
  exact ⟨⟨a,b,ha,hb,fun h => hya (h.symm ▸ hyb),⟨x,hx,hxa⟩,⟨y,hy,hyb⟩⟩⟩

private theorem pack_groups {n h : Nat} (G : Graph n h) (D : Nat)
    (S : Finset (Finset (Fin n))) (hdis : (↑S : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hNo : ∀ A ∈ S, ∀ x, 2 ≤ (supp G x).card → ¬ (supp G x) ⊆ A)
    (hD : ∀ A ∈ S, (aff G A).card ≤ D) :
    ∃ U ⊆ S, S.card ≤ (D+1)*U.card ∧
      ∀ x, 2 ≤ (supp G x).card → ¬ (supp G x) ⊆ U.biUnion id := by
  classical
  let C := stat (fun x : Fin h => 2 ≤ (supp G x).card ∧ supp G x ⊆ S.biUnion id)
  let w (x : C) : Pick S (supp G x.val) := Classical.choice (by
    obtain ⟨hN,hSub⟩ := mem_stat.mp x.property
    exact pick_pair S _ (Finset.card_pos.mp (by omega)) hSub (fun A hA => hNo A hA x.val hN))
  let H : SimpleGraph (Finset (Fin n)) := {
    Adj := fun a b => ∃ x : C, (a = (w x).lo ∧ b = (w x).hi) ∨ (a = (w x).hi ∧ b = (w x).lo)
    symm := ⟨fun _ _ h => by
      obtain ⟨x,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩ := h
      · exact ⟨x,Or.inr ⟨h₂,h₁⟩⟩
      · exact ⟨x,Or.inl ⟨h₂,h₁⟩⟩⟩
    loopless := ⟨fun _ h => by
      obtain ⟨x,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩ := h
      · exact (w x).sep (h₁.symm.trans h₂)
      · exact (w x).sep (h₂.symm.trans h₁)⟩ }
  have deg (A : Finset (Fin n)) (hA : A ∈ S) : (select S (H.Adj A)).card ≤ D := by
    let f (x : Fin h) : Finset (Fin n) := if hx : x ∈ C then
      if A = (w ⟨x,hx⟩).lo then (w ⟨x,hx⟩).hi else (w ⟨x,hx⟩).lo
      else ∅
    have hl : select S (H.Adj A) ⊆ (aff G A).image f := by
      intro B hB
      obtain ⟨x,hx⟩ := (mem_select.mp hB).2
      have hd := (mem_stat.mp x.property).1
      rcases hx with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · obtain ⟨i,hi,hiA⟩ := (w x).hitLo
        refine Finset.mem_image.mpr ⟨x.val,mem_aff.mpr ⟨i,h₁.symm ▸ hiA,hi,hd⟩,?_⟩
        unfold f
        rw [dite_eq_left x.property,ite_eq_left h₁]
        exact h₂.symm
      · obtain ⟨i,hi,hiA⟩ := (w x).hitHi
        refine Finset.mem_image.mpr ⟨x.val,mem_aff.mpr ⟨i,h₁.symm ▸ hiA,hi,hd⟩,?_⟩
        have hj : A ≠ (w x).lo := fun he => (w x).sep (he.symm.trans h₁)
        unfold f
        rw [dite_eq_left x.property,ite_eq_right hj]
        exact h₂.symm
    exact (Finset.card_le_card hl).trans (Finset.card_image_le.trans (hD A hA))
  obtain ⟨U,hU,hInd,hC⟩ := independent_large H D S deg
  refine ⟨U,hU,hC,fun x hx hsub => ?_⟩
  have hCsub : (U.biUnion id) ⊆ S.biUnion id := by
    intro i hi
    obtain ⟨A,hA,hiA⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨A,hU hA,hiA⟩
  let y : C := ⟨x,mem_stat.mpr ⟨hx,hsub.trans hCsub⟩⟩
  have must (A : Finset (Fin n)) (hA : A ∈ S) (ha : ∃ i ∈ supp G x, i ∈ A) : A ∈ U := by
    obtain ⟨i,hi,hiA⟩ := ha
    obtain ⟨B,hB,hiB⟩ := Finset.mem_biUnion.mp (hsub hi)
    have he : A = B := by
      by_contra hn
      exact Finset.disjoint_left.mp (hdis hA (hU hB) hn) hiA hiB
    exact he.symm ▸ hB
  exact hInd _ (must _ (w y).hLo (w y).hitLo) _ (must _ (w y).hHi (w y).hitHi) ⟨y,Or.inl ⟨rfl,rfl⟩⟩

private theorem card_biUnion_bound {A B : Type} [DecidableEq B] (S : Finset A) (f : A → Finset B) (c : Nat)
    (h : ∀ a ∈ S, (f a).card ≤ c) : (S.biUnion f).card ≤ c*S.card := by
  apply (Finset.card_biUnion_le).trans
  calc
    _ ≤ ∑ _ ∈ S, c := Finset.sum_le_sum h
    _ = _ := by simp [Nat.mul_comm]

private theorem choose_target {d s h : Nat} (G : Graph (3*d+s) h) (hd : 6*(s+1) ≤ d)
    (U : Finset (Finset (Fin (3*d+s)))) (hU : U.card = s+1)
    (hw : ∀ A ∈ U, A.card ≤ 2) (hf : ∀ A ∈ U, (aff G A).card ≤ 4)
    (hn : ∀ x, 2 ≤ (supp G x).card → ¬ (supp G x) ⊆ U.biUnion id) :
    ∃ T : Finset (Fin (3*d+s)), T.card = d ∧ Disjoint (U.biUnion id) T ∧
      ∀ A ∈ U, ∀ x ∈ aff G A, ∃ i ∈ T, i ∈ supp G x := by
  classical
  let W := U.biUnion id
  let C := U.biUnion (aff G)
  have hW := card_biUnion_bound U id 2 hw
  have hC := card_biUnion_bound U (aff G) 4 hf
  have hTwo (x : Fin h) (hx : x ∈ C) : 2 ≤ (supp G x).card := by
    obtain ⟨A,_,hA⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨_,_,_,hc⟩ := mem_aff.mp hA
    exact hc
  have hChoose (x : C) : ∃ i ∈ supp G x.val, i ∉ W := by
    by_contra! hh
    exact hn x.val (hTwo _ x.property) hh
  let f (x : C) := Classical.choose (hChoose x)
  have hfs (x : C) := Classical.choose_spec (hChoose x)
  let M := C.attach.image f
  let R := (Finset.univ : Finset (Fin (3*d+s))) \ W
  have hMR : M ⊆ R := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(hfs x).2⟩
  have hMc : M.card ≤ d := by
    have hh : M.card ≤ C.card := Finset.card_image_le.trans_eq Finset.card_attach
    change C.card ≤ _ at hC
    omega
  have hRc : d ≤ R.card := by
    change d ≤ ((Finset.univ : Finset (Fin (3*d+s))) \ W).card
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    change W.card ≤ _ at hW
    omega
  obtain ⟨T,hMT,hTR,hTd⟩ := Finset.exists_subsuperset_card_eq hMR hMc hRc
  refine ⟨T,hTd,Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp (hTR hy)).2 hx),
    ?_⟩
  intro A hA x hx
  let X : C := ⟨x,Finset.mem_biUnion.mpr ⟨A,hA,hx⟩⟩
  exact ⟨f X,hMT (Finset.mem_image.mpr ⟨X,Finset.mem_attach _ _,rfl⟩),(hfs X).1⟩

private def free_group {n h : Nat} (G : Graph n h) (A : Finset (Fin n)) :=
  ∀ (c : Coloring n h) (a : Fin 3), proper G c →
    (∀ x ∈ aff G A, c (Sum.inr x) ≠ a) →
    ∃ i ∈ A, ∀ x, i ∈ supp G x → c (Sum.inr x) ≠ a

private theorem collection_bound {d s h : Nat} {G : Graph (3*d+s) h}
    (hd : 6*(s+1) ≤ d) (hT : threshold G d s)
    (S : Finset (Finset (Fin (3*d+s)))) (hdis : (↑S : Set (Finset (Fin (3*d+s)))).PairwiseDisjoint id)
    (D : Nat) (hD : D ≤ 4)
    (hNo : ∀ A ∈ S, ∀ x, 2 ≤ (supp G x).card → ¬ (supp G x) ⊆ A)
    (hw : ∀ A ∈ S, A.card ≤ 2) (hf : ∀ A ∈ S, (aff G A).card ≤ D)
    (hfree : ∀ A ∈ S, free_group G A) : S.card ≤ (D+1)*s := by
  classical
  by_contra hS
  obtain ⟨Z,hZ,hZc,hAvoid⟩ := pack_groups G D S hdis hNo hf
  have hZlarge : s+1 ≤ Z.card := by
    by_contra hh
    exact hS (hZc.trans (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨U,hUZ,hUc⟩ := Finset.exists_subset_card_eq hZlarge
  have hUS : U ⊆ S := hUZ.trans hZ
  have hW : U.biUnion id ⊆ Z.biUnion id := by
    intro i hi
    obtain ⟨A,hA,hiA⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨A,hUZ hA,hiA⟩
  obtain ⟨T,hTc,hTd,hCov⟩ := choose_target G hd U hUc (fun A hA => hw A (hUS hA))
    (fun A hA => (hf A (hUS hA)).trans hD) (fun x hx hsub => hAvoid x hx (hsub.trans hW))
  obtain ⟨c,a,hc,he⟩ := exact_level hT T hTc
  have can (A : U) : ∃ i ∈ A.val, ∀ x, i ∈ supp G x → c (Sum.inr x) ≠ a := by
    apply hfree A.val (hUS A.property) c a hc
    intro x hx
    obtain ⟨i,hi,hi'⟩ := hCov A.val A.property x hx
    have hca : c (Sum.inl i) = a := mem_level.mp (he.symm ▸ hi)
    exact fun h => hc _ _ (mem_supp.mp hi') (h.trans hca.symm)
  let f (A : U) := Classical.choose (can A)
  have hfa (A : U) := Classical.choose_spec (can A)
  have hi : Function.Injective f := by
    intro A B hh
    apply Subtype.ext
    by_contra hN
    have hfa' : f A ∈ A.val := (hfa A).1
    have hfb' : f A ∈ B.val := by rw [hh]; exact (hfa B).1
    exact Finset.disjoint_left.mp (hdis (hUS A.property) (hUS B.property) hN) hfa' hfb'
  let W' := U.attach.image f
  have hcW : W'.card = s+1 := by rw [Finset.card_image_of_injective _ hi,Finset.card_attach,hUc]
  have hdW : Disjoint W' (level c a) := by
    refine Finset.disjoint_left.mpr fun i h₁ h₂ => ?_
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp h₁
    exact Finset.disjoint_left.mp hTd (Finset.mem_biUnion.mpr ⟨A.val,A.property,(hfa A).1⟩) (he ▸ h₂)
  have he' := move_bound hT (by omega) hc (he.symm ▸ hTc) W' hdW (by
    intro i hi
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hi
    exact (hfa A).2)
  omega

private noncomputable def missing {n h : Nat} (G : Graph n h) :=
  stat (fun i : Fin n => priv G i = ∅)

private theorem mem_missing {n h : Nat} {G : Graph n h} {i : Fin n} :
    i ∈ missing G ↔ priv G i = ∅ := mem_stat

private theorem missing_bound {d s h : Nat} {G : Graph (3*d+s) h}
    (hd : 6*(s+1) ≤ d) (hT : threshold G d s) (hc : capped G) :
    (missing G).card ≤ 4*s := by
  let Z := missing G
  let D := Z.image fun i => ({i} : Finset (Fin (3*d+s)))
  have hcD : D.card = Z.card :=
    Finset.card_image_of_injective _ (fun _ _ he => Finset.singleton_inj.mp he)
  have hdis : (↑D : Set (Finset (Fin (3*d+s)))).PairwiseDisjoint id := by
    intro A hA B hB hab
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hB
    change Disjoint ({a} : Finset _) {b}
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have he := (Finset.mem_singleton.mp hx).symm.trans (Finset.mem_singleton.mp hy)
    exact hab (congrArg _ he)
  have hN (A : Finset _) (hA : A ∈ D) (x : Fin h) (hx : 2 ≤ (supp G x).card) : ¬ supp G x ⊆ A := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
    intro he
    have := Finset.card_le_card he
    simp at this
    omega
  have hw (A : Finset _) (hA : A ∈ D) : A.card ≤ 2 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
    simp
  have hf (A : Finset _) (hA : A ∈ D) : (aff G A).card ≤ 3 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
    have hsub : aff G {a} ⊆ multi G a := by
      intro x hx
      obtain ⟨i,hi,hm,hd⟩ := mem_aff.mp hx
      rw [Finset.mem_singleton.mp hi] at hm
      exact mem_multi.mpr ⟨hm,hd⟩
    exact (Finset.card_le_card hsub).trans (multi_le hc a)
  have hfree (A : Finset _) (hA : A ∈ D) : free_group G A := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
    intro c k _ hs
    refine ⟨a,by simp,fun x hx => ?_⟩
    have hm := all_multi_if_no_priv (mem_missing.mp ha) (mem_nei.mpr hx)
    exact hs x (Finset.mem_biUnion.mpr ⟨a,by simp,hm⟩)
  have he := collection_bound hd hT D hdis 3 (by omega) hN hw hf hfree
  rw [hcD] at he
  exact he

private theorem third (a b : Fin 3) : ∃ z : Fin 3, z ≠ a ∧ z ≠ b := by
  have hC : ({a,b} : Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
    have h2 : ({a,b} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
    simpa using show ({a,b} : Finset (Fin 3)).card < 3 by omega
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hC
  exact ⟨z,by simpa using hz⟩

private theorem second_private {d s h : Nat} {G : Graph (3*d+s) h}
    (hd : 6*(s+1) ≤ d) (hT : threshold G d s) (hc : capped G)
    (i : Fin (3*d+s)) (x : Fin h) (hx : x ∈ priv G i) :
    ∃ y : Fin h, y ≠ x ∧ i ∈ supp G y ∧ (supp G y).card ≤ 3 := by
  classical
  by_contra! hBad
  let C := (nei G i).erase x
  let W := C.biUnion fun y => (supp G y).erase i
  have hPure (y : Fin h) (hy : y ∈ C) : (supp G y).card = 4 := by
    obtain ⟨hyx,hyN⟩ := Finset.mem_erase.mp hy
    have hb := hBad y hyx (mem_nei.mp hyN)
    have ht := supp_le hc y
    omega
  have hC : C.card ≤ 2 := by
    have nh := nei_le hc i
    change ((nei G i).erase x).card ≤ 2
    rw [Finset.card_erase_of_mem (priv_nei hx)]
    omega
  have hW : W.card ≤ 6 := by
    have hb (y : Fin h) (hy : y ∈ C) : ((supp G y).erase i).card ≤ 3 := by
      rw [Finset.card_erase_of_mem (mem_nei.mp (Finset.mem_of_mem_erase hy)),hPure y hy]
    exact (card_biUnion_bound C _ 3 hb).trans (by omega)
  have hiW : i ∉ W := by
    intro he
    obtain ⟨y,hy,hE⟩ := Finset.mem_biUnion.mp he
    exact Finset.notMem_erase _ _ hE
  have W_mem (y : Fin h) (hy : y ∈ C) (j : Fin (3*d+s)) (hj : j ∈ supp G y) (hn : j ≠ i) :
      j ∈ W := Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_erase.mpr ⟨hn,hj⟩⟩
  have h2 : 2 ≤ d := by omega
  have recolor (c : Coloring (3*d+s) h) (hprop : proper G c) (a b : Fin 3)
      (hob : c (Sum.inl i) ≠ b) (hba : b ≠ a) (hbx : b ≠ c (Sum.inr x))
      (hWc : ∀ j ∈ W, c (Sum.inl j) ≠ a) (hdold : (level c (c (Sum.inl i))).card ≤ d) :
      False := by
    let g : Coloring (3*d+s) h :=
      Sum.elim (fun j => if j = i then b else c (Sum.inl j))
        (fun y => if y ∈ C then a else c (Sum.inr y))
    have hgP (j : Fin (3*d+s)) (y : Fin h) (hN : G.Adj (Sum.inl j) (Sum.inr y)) :
        g (Sum.inl j) ≠ g (Sum.inr y) := by
      have hS : j ∈ supp G y := mem_supp.mpr hN.symm
      change (if j = i then b else c (Sum.inl j)) ≠ (if y ∈ C then a else c (Sum.inr y))
      by_cases hji : j = i
      · subst j
        simp only [ite_true]
        by_cases hy : y ∈ C
        · rw [ite_eq_left hy]
          exact hba
        · have he : y = x := by
            by_contra hne
            exact hy (Finset.mem_erase.mpr ⟨hne,mem_nei.mpr hS⟩)
          rw [ite_eq_right hy,he]
          exact hbx
      · rw [ite_eq_right hji]
        by_cases hy : y ∈ C
        · rw [ite_eq_left hy]
          exact hWc j (W_mem y hy j hS hji)
        · rw [ite_eq_right hy]
          exact hprop _ _ hN
    have hg : proper G g := by
      rintro (i' | u) (j | v) he
      · exact False.elim (independent_ports hT h2 i' j he)
      · exact hgP i' v he
      · exact (hgP j u he.symm).symm
      · by_cases hu : u ∈ C
        · exact False.elim (pure_hidden hc u v (hPure u hu) he)
        · by_cases hv : v ∈ C
          · exact False.elim (pure_hidden hc v u (hPure v hv) he.symm)
          · change (if u ∈ C then a else c (Sum.inr u)) ≠
                (if v ∈ C then a else c (Sum.inr v))
            rw [ite_eq_right hu,ite_eq_right hv]
            exact hprop _ _ he
    have he : level g (c (Sum.inl i)) = (level c (c (Sum.inl i))).erase i := by
      ext j
      rw [mem_level,Finset.mem_erase,mem_level]
      change (if j = i then b else c (Sum.inl j)) = c (Sum.inl i) ↔ _
      by_cases hj : j = i
      · subst j
        rw [ite_eq_left rfl]
        simp [hob.symm]
      · rw [ite_eq_right hj]
        simp [hj]
    have hm := level_min hT hg (c (Sum.inl i))
    rw [he,Finset.card_erase_of_mem (mem_level.mpr rfl)] at hm
    omega
  by_cases hs : s = 0
  · have hWR : W ⊆ (Finset.univ : Finset (Fin (3*d+s))).erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨fun h => hiW (h ▸ hj),Finset.mem_univ _⟩
    have hCR : d ≤ ((Finset.univ : Finset (Fin (3*d+s))).erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨T,hWT,hTR,hTc⟩ := Finset.exists_subsuperset_card_eq hWR (by omega) hCR
    obtain ⟨c,a,hprop,he⟩ := exact_level hT T hTc
    have hn : c (Sum.inl i) ≠ a := fun hu => Finset.notMem_erase _ _ (hTR (he ▸ mem_level.mpr hu))
    have hWA (j : Fin (3*d+s)) (hj : j ∈ W) : c (Sum.inl j) = a :=
      mem_level.mp (he.symm ▸ hWT hj)
    by_cases ht : c (Sum.inr x) = a
    · obtain ⟨z,hz₁,hz₂⟩ := third (c (Sum.inl i)) a
      have hmax := level_max hT hprop (c (Sum.inl i))
      exact recolor c hprop (c (Sum.inl i)) z hz₁.symm hz₁ (ht.symm ▸ hz₂)
        (fun j hj => (hWA j hj).symm ▸ hn.symm) (by omega)
    · have hdis : Disjoint ({i} : Finset _) (level c a) := Finset.disjoint_left.mpr fun j hj hu =>
        hn (Finset.mem_singleton.mp hj ▸ mem_level.mp hu)
      have hmove := move_bound hT h2 hprop (he.symm ▸ hTc) {i} hdis (by
        intro j hj y hy
        rw [Finset.mem_singleton.mp hj] at hy
        by_cases e : y = x
        · exact e.symm ▸ ht
        · have hyC : y ∈ C := Finset.mem_erase.mpr ⟨e,mem_nei.mpr hy⟩
          have he' : ((supp G y).erase i).card = 3 := by
            rw [Finset.card_erase_of_mem hy,hPure y hyC]
          obtain ⟨j,hjE⟩ := Finset.card_pos.mp (show 0 < ((supp G y).erase i).card by omega)
          obtain ⟨hjI,hjS⟩ := Finset.mem_erase.mp hjE
          exact fun ha => hprop _ _ (mem_supp.mp hjS) (ha.trans (hWA j (W_mem y hyC j hjS hjI)).symm))
      simp [hs] at hmove
  · have hR : d ≤ (Finset.univ : Finset (Fin (3*d+s))).card := by simp; omega
    have hcW : (insert i W).card ≤ d := (Finset.card_insert_le _ _).trans (by omega)
    obtain ⟨T,hWT,_,hTc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hcW hR
    obtain ⟨c,a,hprop,he⟩ := exact_level hT T hTc
    have hWA (j : Fin (3*d+s)) (hj : j ∈ insert i W) : c (Sum.inl j) = a :=
      mem_level.mp (he.symm ▸ hWT hj)
    have hcI : c (Sum.inl i) = a := hWA i (Finset.mem_insert_self _ _)
    have hn : a ≠ c (Sum.inr x) := by
      rw [← hcI]
      exact hprop _ _ (mem_supp.mp (mem_nei.mp (priv_nei hx))).symm
    obtain ⟨z,hz₁,hz₂⟩ := third a (c (Sum.inr x))
    exact recolor c hprop (c (Sum.inr x)) z (hcI.symm ▸ hz₁.symm) hz₂ hz₂
      (fun j hj => (hWA j (Finset.mem_insert_of_mem hj)).symm ▸ hn) (by rw [hcI,he,hTc])

private theorem priv_of_small {n h : Nat} {G : Graph n h} {i : Fin n} {x : Fin h}
    (hi : i ∈ supp G x) (hx : (supp G x).card ≤ 1) : x ∈ priv G i :=
  mem_priv.mpr (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi) (by simpa using hx)).symm

private def anomaly {n h : Nat} (G : Graph n h) (A : Finset (Fin n)) :=
  ∃ (i j : Fin n) (x y : Fin h), i ≠ j ∧ A = {i,j} ∧
    priv G i = {x} ∧ priv G j = {y} ∧ G.Adj (Sum.inr x) (Sum.inr y) ∧
    ∀ z, supp G z ≠ {i,j}

private theorem anomaly_spec {n h : Nat} {G : Graph n h} {A : Finset (Fin n)}
    (hc : capped G) (hA : anomaly G A) :
    A.card = 2 ∧ (∀ x, 2 ≤ (supp G x).card → ¬ supp G x ⊆ A) ∧
      (aff G A).card ≤ 4 ∧ free_group G A := by
  obtain ⟨i,j,x,y,hij,rfl,hx,hy,hAdj,hN⟩ := hA
  have hc' : ({i,j} : Finset (Fin n)).card = 2 := by simp [hij]
  refine ⟨hc',?_ ,?_ ,?_⟩
  · intro z hz he
    exact hN z (Finset.eq_of_subset_of_card_le he (hc'.symm ▸ hz))
  · have hs : aff G {i,j} ⊆ multi G i ∪ multi G j := by
      intro q hq
      obtain ⟨p,hp,hn,hh⟩ := mem_aff.mp hq
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_union_left _ (mem_multi.mpr ⟨hn,hh⟩)
      · rw [Finset.mem_singleton.mp hp] at hn
        exact Finset.mem_union_right _ (mem_multi.mpr ⟨hn,hh⟩)
    have a : (multi G i).card ≤ 2 := multi_le_two hc (show x ∈ priv G i by rw [hx]; simp)
    have b : (multi G j).card ≤ 2 := multi_le_two hc (show y ∈ priv G j by rw [hy]; simp)
    exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (by omega))
  · intro c a hcol hAff
    have only (p : Fin n) (u : Fin h) (hp : p ∈ ({i,j} : Finset _)) (hU : priv G p = {u})
        (hh : c (Sum.inr u) ≠ a) : ∃ r ∈ ({i,j} : Finset _), ∀ q, r ∈ supp G q → c (Sum.inr q) ≠ a := by
      refine ⟨p,hp,fun z hz => ?_⟩
      by_cases he : 2 ≤ (supp G z).card
      · exact hAff z (mem_aff.mpr ⟨p,hp,hz,he⟩)
      · have hm := priv_of_small hz (by omega)
        rw [hU,Finset.mem_singleton] at hm
        rwa [hm]
    by_cases hcx : c (Sum.inr x) = a
    · refine only j y (by simp) hy ?_
      exact fun hh => hcol _ _ hAdj (hcx.trans hh.symm)
    · exact only i x (by simp) hx hcx

private theorem maximal_disjoint {A : Type} [Fintype A] [DecidableEq A]
    (S : Finset (Finset A)) (hS : ∀ X ∈ S, X.Nonempty) :
    ∃ M ⊆ S, (↑M : Set (Finset A)).PairwiseDisjoint id ∧
      ∀ X ∈ S, ¬ Disjoint X (M.biUnion id) := by
  classical
  let All := stat (fun M : Finset (Finset A) => M ⊆ S ∧ (↑M : Set (Finset A)).PairwiseDisjoint id)
  have memAll (M : Finset (Finset A)) : M ∈ All ↔ M ⊆ S ∧ (↑M : Set (Finset A)).PairwiseDisjoint id :=
    mem_stat
  have he : (∅ : Finset (Finset A)) ∈ All := (memAll _).mpr ⟨Finset.empty_subset _,by simp⟩
  obtain ⟨M,hM,hMax⟩ := Finset.exists_max_image All Finset.card ⟨∅,he⟩
  obtain ⟨hSub,hDj⟩ := (memAll M).mp hM
  refine ⟨M,hSub,hDj,fun X hX hNo => ?_⟩
  have hx_not : X ∉ M := by
    intro hx
    obtain ⟨i,hi⟩ := hS X hX
    exact Finset.disjoint_left.mp hNo hi (Finset.mem_biUnion.mpr ⟨X,hx,hi⟩)
  have hj (U : Finset A) (hU : U ∈ M) : Disjoint X U :=
    Finset.disjoint_left.mpr fun x hx hu =>
      Finset.disjoint_left.mp hNo hx (Finset.mem_biUnion.mpr ⟨U,hU,hu⟩)
  have hAdd : insert X M ∈ All := by
    refine (memAll _).mpr ⟨Finset.insert_subset_iff.mpr ⟨hX,hSub⟩,?_⟩
    intro U hU W hW hUW
    rcases Finset.mem_insert.mp hU with hh | hh
    · subst U
      rcases Finset.mem_insert.mp hW with hh | hh
      · exact (hUW hh.symm).elim
      · exact hj W hh
    · rcases Finset.mem_insert.mp hW with he | he
      · subst W
        exact (hj U hh).symm
      · exact hDj hh he hUW
  have hC := hMax (insert X M) hAdd
  rw [Finset.card_insert_of_notMem hx_not] at hC
  omega

private def pair_property {n h : Nat} (G : Graph n h) (R : Finset (Fin n)) :=
  ∀ i ∉ R, ∀ j ∉ R, i ≠ j → ∀ x y : Fin h, priv G i = {x} → priv G j = {y} →
    G.Adj (Sum.inr x) (Sum.inr y) → ∃ z : Fin h, supp G z = {i,j}

private theorem stability {d s h : Nat} {G : Graph (3*d+s) h}
    (hd : 6*(s+1) ≤ d) (hT : threshold G d s) (hc : capped G) :
    (missing G).card ≤ 4*s ∧
    (∀ i ∉ missing G, ∃ x ∈ priv G i, ∃ y : Fin h, y ≠ x ∧ i ∈ supp G y ∧ (supp G y).card ≤ 3) ∧
    ∃ R : Finset (Fin (3*d+s)), missing G ⊆ R ∧ R.card ≤ 14*s ∧ pair_property G R := by
  classical
  have hm := missing_bound hd hT hc
  let S := stat (anomaly G)
  have hS (A : Finset (Fin (3*d+s))) (hA : A ∈ S) := anomaly_spec hc (mem_stat.mp hA)
  obtain ⟨M,hMS,hM,hCover⟩ := maximal_disjoint S fun A hA =>
    Finset.card_pos.mp (by have := (hS A hA).1; omega)
  have hMcount : M.card ≤ 5*s := collection_bound hd hT M hM 4 (by omega)
    (fun A hA => (hS A (hMS hA)).2.1)
    (fun A hA => (hS A (hMS hA)).1.le)
    (fun A hA => (hS A (hMS hA)).2.2.1)
    (fun A hA => (hS A (hMS hA)).2.2.2)
  let R := missing G ∪ M.biUnion id
  have hR : R.card ≤ 14*s := by
    have hn := card_biUnion_bound M id 2 fun A hA => (hS A (hMS hA)).1.le
    change (missing G ∪ M.biUnion id).card ≤ _
    exact (Finset.card_union_le _ _).trans (by omega)
  refine ⟨hm,?_,R,Finset.subset_union_left,hR,?_⟩
  · intro i hi
    have he : (priv G i).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hi (mem_missing.mpr h)
    obtain ⟨x,hx⟩ := he
    exact ⟨x,hx,second_private hd hT hc i x hx⟩
  · intro i hi j hj hij x y hx hy hxy
    by_contra! hN
    have hAn : ({i,j} : Finset (Fin (3*d+s))) ∈ S :=
      mem_stat.mpr ⟨i,j,x,y,hij,rfl,hx,hy,hxy,hN⟩
    refine hCover {i,j} hAn (Finset.disjoint_left.mpr ?_)
    intro z hz hm
    rcases Finset.mem_insert.mp hz with rfl | he
    · exact hi (Finset.mem_union_right _ hm)
    · rw [Finset.mem_singleton.mp he] at hm
      exact hj (Finset.mem_union_right _ hm)

private noncomputable def support_class {n h : Nat} (G : Graph n h) (j : Nat) :=
  stat (fun x : Fin h => (supp G x).card = j)

private noncomputable def count {n h : Nat} (G : Graph n h) (j : Nat) := (support_class G j).card

private theorem mem_class {n h : Nat} {G : Graph n h} {j : Nat} {x : Fin h} :
    x ∈ support_class G j ↔ (supp G x).card = j := mem_stat

private theorem histogram {n h : Nat} {G : Graph n h} (hc : capped G) (f : Nat → Nat) :
    (∑ x : Fin h, f (supp G x).card) =
      f 0*count G 0 + f 1*count G 1 + f 2*count G 2 + f 3*count G 3 + f 4*count G 4 := by
  classical
  have H : (∑ j : Fin 5, f j.val * count G j.val) = ∑ x : Fin h, f (supp G x).card := by
    simp only [count,support_class,stat,select,Finset.card_filter]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    let j : Fin 5 := ⟨(supp G x).card,by have := supp_le hc x; omega⟩
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro k _ hkj
      have hn : (supp G x).card ≠ k.val := fun e => hkj (Fin.ext e.symm)
      simp [hn]
    · simp
  rw [← H]
  norm_num [Fin.sum_univ_succ] <;> ring

private theorem count_total {n h : Nat} {G : Graph n h} (hc : capped G) :
    h = count G 0 + count G 1 + count G 2 + count G 3 + count G 4 := by
  simpa using histogram hc (fun _ => 1)

private theorem disjoint_priv {n h : Nat} (G : Graph n h) (S : Finset (Fin n)) :
    (↑S : Set (Fin n)).PairwiseDisjoint (priv G) := by
  intro i _ j _ hij
  change Disjoint (priv G i) (priv G j)
  exact Finset.disjoint_left.mpr fun x hi hj =>
    hij (Finset.singleton_inj.mp ((mem_priv.mp hi).symm.trans (mem_priv.mp hj)))

private theorem private_total {n h : Nat} (G : Graph n h) :
    (∑ i : Fin n, (priv G i).card) = count G 1 := by
  have he : (Finset.univ : Finset (Fin n)).biUnion (priv G) = support_class G 1 := by
    ext x
    rw [Finset.mem_biUnion,mem_class]
    constructor
    · rintro ⟨i,_,hi⟩
      rw [mem_priv.mp hi]
      simp
    · intro h
      obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
      exact ⟨i,Finset.mem_univ _,mem_priv.mpr hi⟩
  rw [← Finset.card_biUnion (disjoint_priv G _),he,count]

private theorem sum_ind {A : Type} [Fintype A] [DecidableEq A] (S : Finset A) :
    (∑ a : A, if a ∈ S then (1:Nat) else 0) = S.card := by
  classical
  rw [← Finset.card_filter]
  congr 1
  exact Finset.ext (fun x => by simp)

private theorem sum_stat_swap {A B : Type} [Fintype A] [Fintype B] (p : A → B → Prop) :
    (∑ a : A, (stat (p a)).card) = ∑ b : B, (stat (fun a => p a b)).card := by
  simp only [stat,select,Finset.card_filter]
  exact Finset.sum_comm

private noncomputable def small {n h : Nat} (G : Graph n h) (i : Fin n) :=
  stat (fun x : Fin h => i ∈ supp G x ∧ (supp G x).card ≤ 3)

private theorem mem_small {n h : Nat} {G : Graph n h} {i : Fin n} {x : Fin h} :
    x ∈ small G i ↔ i ∈ supp G x ∧ (supp G x).card ≤ 3 := mem_stat

private theorem small_total {n h : Nat} {G : Graph n h} (hc : capped G) :
    (∑ i : Fin n, (small G i).card) = count G 1 + 2*count G 2 + 3*count G 3 := by
  classical
  let p := fun (i : Fin n) (x : Fin h) => i ∈ supp G x ∧ (supp G x).card ≤ 3
  have eq (x : Fin h) : (stat (fun i => p i x)).card =
      if (supp G x).card ≤ 3 then (supp G x).card else 0 := by
    by_cases h : (supp G x).card ≤ 3
    · rw [ite_eq_left h]
      congr 1
      ext i
      simp only [mem_stat,p,h,and_true]
    · rw [ite_eq_right h]
      apply Finset.card_eq_zero.mpr
      exact Finset.ext (fun i => by simp only [mem_stat,p,h,and_false,Finset.notMem_empty])
  change (∑ i : Fin n, (stat (p i)).card) = _
  rw [sum_stat_swap p]
  simp_rw [eq]
  simpa using histogram hc (fun j => if j ≤ 3 then j else 0)

private theorem small_charge {d s h : Nat} {G : Graph (3*d+s) h} (hc : capped G)
    (hs : ∀ i ∉ missing G, ∃ x ∈ priv G i, ∃ y : Fin h, y ≠ x ∧ i ∈ supp G y ∧ (supp G y).card ≤ 3)
    (hm : (missing G).card ≤ 4*s) :
    2*(3*d+s) ≤ count G 1 + 2*count G 2 + 3*count G 3 + 8*s := by
  classical
  have hpoint (i : Fin (3*d+s)) :
      2 ≤ (small G i).card + 2*(if i ∈ missing G then 1 else 0) := by
    by_cases hi : i ∈ missing G
    · simp [hi]
    · obtain ⟨x,hx,y,hy,hiy,hys⟩ := hs i hi
      have hix : i ∈ supp G x := mem_nei.mp (priv_nei hx)
      have hxs : (supp G x).card ≤ 3 := by rw [mem_priv.mp hx]; simp
      have he : ({x,y} : Finset (Fin h)) ⊆ small G i := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact mem_small.mpr ⟨hix,hxs⟩
        · rw [Finset.mem_singleton.mp hv]
          exact mem_small.mpr ⟨hiy,hys⟩
      have hf := Finset.card_le_card he
      simpa [hi,hy.symm] using hf
  have he : 2*(3*d+s) ≤ (∑ i, (small G i).card) + 2*(missing G).card := by
    calc
      _ = ∑ _ : Fin (3*d+s), (2:Nat) := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin (3*d+s), ((small G i).card + 2*(if i ∈ missing G then 1 else 0)) :=
        Finset.sum_le_sum fun i _ => hpoint i
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_ind]
  rw [small_total hc] at he
  omega

private noncomputable def unique_good {n h : Nat} (G : Graph n h) (R : Finset (Fin n)) :=
  stat (fun i : Fin n => i ∉ R ∧ (priv G i).card = 1)

private noncomputable def good_hid {n h : Nat} (G : Graph n h) (R : Finset (Fin n)) :=
  (unique_good G R).biUnion (priv G)

private theorem good_card {n h : Nat} (G : Graph n h) (R : Finset (Fin n)) :
    (good_hid G R).card = (unique_good G R).card := by
  unfold good_hid
  rw [Finset.card_biUnion (disjoint_priv G _)]
  calc
    _ = ∑ _ ∈ unique_good G R, (1 : Nat) :=
      Finset.sum_congr rfl (fun i hi => (mem_stat.mp hi).2)
    _ = _ := by simp

private theorem good_tag {n h : Nat} {G : Graph n h} {R : Finset (Fin n)} {x : Fin h}
    (hx : x ∈ good_hid G R) : ∃ i ∉ R, priv G i = {x} := by
  obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hR,hc⟩ := mem_stat.mp hi
  exact ⟨i,hR,(Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxi) (by simpa using hc.le)).symm⟩

private theorem enough_good {n h : Nat} (G : Graph n h) (R : Finset (Fin n))
    (hR : missing G ⊆ R) :
    2*n ≤ count G 1 + (good_hid G R).card + (missing G).card + R.card := by
  classical
  let U := unique_good G R
  have hp (i : Fin n) : 2 ≤ (priv G i).card + (if i ∈ U then 1 else 0) +
      (if i ∈ missing G then 1 else 0) + (if i ∈ R then 1 else 0) := by
    by_cases h0 : i ∈ missing G
    · have hi := hR h0
      rw [ite_eq_left h0,ite_eq_left hi]
      omega
    · have hn : (priv G i).card ≠ 0 := fun e => h0 (mem_missing.mpr (Finset.card_eq_zero.mp e))
      rw [ite_eq_right h0]
      by_cases hi : i ∈ R
      · rw [ite_eq_left hi]
        omega
      · by_cases ht : (priv G i).card = 1
        · have hf : i ∈ U := mem_stat.mpr ⟨hi,ht⟩
          rw [ite_eq_left hf,ht]
          omega
        · omega
  rw [good_card]
  calc
    _ = ∑ _ : Fin n, (2:Nat) := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin n, ((priv G i).card + (if i ∈ U then 1 else 0) +
        (if i ∈ missing G then 1 else 0) + (if i ∈ R then 1 else 0)) :=
      Finset.sum_le_sum fun i _ => hp i
    _ = _ := by simp only [Finset.sum_add_distrib,private_total,sum_ind,U]

private noncomputable def hid_nb {n h : Nat} (G : Graph n h) (x : Fin h) :=
  stat (fun y : Fin h => G.Adj (Sum.inr x) (Sum.inr y))

private theorem mem_hid_nb {n h : Nat} {G : Graph n h} {x y : Fin h} :
    y ∈ hid_nb G x ↔ G.Adj (Sum.inr x) (Sum.inr y) := mem_stat

private theorem nb_split {n h : Nat} (G : Graph n h) (x : Fin h) :
    (nb G (Sum.inr x)).card = (supp G x).card + (hid_nb G x).card := by
  let A := (supp G x).image (Sum.inl : Fin n → Fin n ⊕ Fin h)
  let B := (hid_nb G x).image (Sum.inr : Fin h → Fin n ⊕ Fin h)
  have he : nb G (Sum.inr x) = A ∪ B := by
    ext v
    rw [mem_nb,Finset.mem_union]
    constructor
    · intro hv
      cases v with
      | inl i => exact Or.inl (Finset.mem_image.mpr ⟨i,mem_supp.mpr hv,rfl⟩)
      | inr y => exact Or.inr (Finset.mem_image.mpr ⟨y,mem_hid_nb.mpr hv,rfl⟩)
    · rintro (ha | hb)
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
        exact mem_supp.mp hi
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
        exact mem_hid_nb.mp hy
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun v ha hb => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hb
    cases he
  rw [he,Finset.card_union_of_disjoint hd]
  exact congrArg₂ (·+·) (Finset.card_image_of_injective _ Sum.inl_injective)
    (Finset.card_image_of_injective _ Sum.inr_injective)

private noncomputable def ordE {n h : Nat} (G : Graph n h) (S T : Finset (Fin h)) :=
  select (S.product T) fun p => G.Adj (Sum.inr p.1) (Sum.inr p.2)

private theorem mem_ordE {n h : Nat} {G : Graph n h} {S T : Finset (Fin h)} {x y : Fin h} :
    (x,y) ∈ ordE G S T ↔ x ∈ S ∧ y ∈ T ∧ G.Adj (Sum.inr x) (Sum.inr y) := by
  rw [ordE,mem_select]
  change ((x,y) ∈ S ×ˢ T ∧ G.Adj (Sum.inr x) (Sum.inr y)) ↔ _
  simp only [Finset.mem_product,and_assoc]

private theorem ordered_pair {A : Type} [LinearOrder A] {a b c d : A}
    (hab : a ≠ b) (hcd : c ≠ d) (h : ({a,b} : Finset A) = {c,d})
    (he : decide (a < b) = decide (c < d)) : a = c ∧ b = d := by
  have ha : a = c ∨ a = d := by
    have hh : a ∈ ({c,d} : Finset A) := h ▸ Finset.mem_insert_self a {b}
    simpa using hh
  have hb : b = c ∨ b = d := by
    have hh : b ∈ ({c,d} : Finset A) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simpa using hh
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · exact ⟨ha,hb⟩
  · rw [ha,hb] at he
    rcases lt_or_gt_of_ne hcd with hh | hh
    · simp [hh,not_lt_of_ge hh.le] at he
    · simp [hh,not_lt_of_ge hh.le] at he
  · exact (hab (ha.trans hb.symm)).elim

private theorem internal_charge {n h : Nat} (G : Graph n h) (R : Finset (Fin n))
    (hPair : pair_property G R) :
    (ordE G (good_hid G R) (good_hid G R)).card ≤ 2*count G 2 := by
  classical
  let U := good_hid G R
  let S := ordE G U U
  have ex (x : U) : ∃ i ∉ R, priv G i = {x.val} := good_tag x.property
  let p (x : U) := Classical.choose (ex x)
  have hp (x : U) : p x ∉ R ∧ priv G (p x) = {x.val} := Classical.choose_spec (ex x)
  have hi : Function.Injective p := by
    intro x y hh
    apply Subtype.ext
    have hEq := (hp x).2
    rw [hh] at hEq
    exact Finset.singleton_inj.mp (hEq.symm.trans (hp y).2)
  have hE (e : S) : e.val.1 ∈ U ∧ e.val.2 ∈ U ∧ G.Adj (Sum.inr e.val.1) (Sum.inr e.val.2) :=
    mem_ordE.mp (show (e.val.1,e.val.2) ∈ S from e.property)
  let x (e : S) : U := ⟨e.val.1,(hE e).1⟩
  let y (e : S) : U := ⟨e.val.2,(hE e).2.1⟩
  let a (e : S) := p (x e)
  let b (e : S) := p (y e)
  have hne (e : S) : a e ≠ b e := by
    intro he
    have he' : e.val.1 = e.val.2 := congrArg Subtype.val (hi he)
    exact (hE e).2.2.ne (congrArg Sum.inr he')
  have choices (e : S) : ∃ z : Fin h, supp G z = {a e,b e} :=
    hPair (a e) (hp (x e)).1 (b e) (hp (y e)).1 (hne e) _ _ (hp (x e)).2 (hp (y e)).2 (hE e).2.2
  let z (e : S) := Classical.choose (choices e)
  have hz (e : S) : supp G (z e) = {a e,b e} := Classical.choose_spec (choices e)
  let f (e : S) := (z e,decide (a e < b e))
  have hf : Function.Injective f := by
    intro e t he
    have hz' : z e = z t := (Prod.mk.inj he).1
    have hor : decide (a e < b e) = decide (a t < b t) := (Prod.mk.inj he).2
    have hS : ({a e,b e} : Finset (Fin n)) = {a t,b t} := by rw [← hz e,← hz t,hz']
    obtain ⟨ha,hb⟩ := ordered_pair (hne e) (hne t) hS hor
    exact Subtype.ext (Prod.ext (congrArg Subtype.val (hi ha)) (congrArg Subtype.val (hi hb)))
  have he : S.attach.card ≤ ((support_class G 2).product (Finset.univ : Finset Bool)).card := by
    refine Finset.card_le_card_of_injOn f (fun e _ => Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩)
      (fun _ _ _ _ h => hf h)
    apply mem_class.mpr
    rw [hz e]
    simp [hne e]
  simpa [S,U,count,Finset.card_product,Nat.mul_comm] using he

private theorem ordE_count {n h : Nat} (G : Graph n h) (S T : Finset (Fin h)) :
    (ordE G S T).card =
      ∑ x ∈ S, (select T (fun y => G.Adj (Sum.inr x) (Sum.inr y))).card := by
  simp only [ordE,select,Finset.card_filter]
  change (∑ p ∈ S ×ˢ T, _) = _
  rw [Finset.sum_product]

private theorem ordE_swap {n h : Nat} (G : Graph n h) (S T : Finset (Fin h)) :
    (ordE G S T).card = (ordE G T S).card := by
  rw [ordE_count,ordE_count]
  simp only [select,Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj (Sum.inr x) (Sum.inr y)
  · simp only [h,h.symm,ite_true]
  · have hm : ¬ G.Adj (Sum.inr y) (Sum.inr x) := fun hh => h hh.symm
    simp only [h,hm,ite_false]

private theorem adj_charge {n h : Nat} {G : Graph n h} (hc : capped G)
    (hMin : ∀ x : Fin h, 3 ≤ (nb G (Sum.inr x)).card)
    (R : Finset (Fin n)) (hPair : pair_property G R) :
    5*(good_hid G R).card ≤ 2*count G 2 +
      (∑ x : Fin h, (4-(supp G x).card)) := by
  classical
  let U := good_hid G R
  let T := (Finset.univ : Finset (Fin h)) \ U
  let cap (x : Fin h) := 4-(supp G x).card
  have hCap (x : Fin h) : (hid_nb G x).card ≤ cap x := by
    have hh := cap_hidden hc x
    rw [nb_split] at hh
    unfold cap
    omega
  have sU (x : Fin h) (hx : x ∈ U) : (supp G x).card = 1 := by
    obtain ⟨i,hi,hm⟩ := good_tag hx
    have hp : x ∈ priv G i := by rw [hm]; simp
    rw [mem_priv.mp hp]
    simp
  have hN (x : Fin h) (hx : x ∈ U) : 2 ≤ (hid_nb G x).card := by
    have he := hMin x
    rw [nb_split,sU x hx] at he
    omega
  have hLow : 2*U.card ≤ ∑ x ∈ U, (hid_nb G x).card := by
    calc
      _ = ∑ _ ∈ U, (2:Nat) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum hN
  have hUT : U ∪ T = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hDis : Disjoint U T := Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hy).2 hx
  let p (x y : Fin h) := G.Adj (Sum.inr x) (Sum.inr y)
  have hPart (x : Fin h) : (hid_nb G x).card =
      (select U (p x)).card + (select T (p x)).card := by
    have he : hid_nb G x = select U (p x) ∪ select T (p x) := by
      ext y
      rw [mem_hid_nb,Finset.mem_union,mem_select,mem_select]
      change p x y ↔ _
      constructor
      · intro hy
        have hm : y ∈ U ∪ T := hUT.symm ▸ Finset.mem_univ y
        exact (Finset.mem_union.mp hm).imp (fun h => ⟨h,hy⟩) (fun h => ⟨h,hy⟩)
      · rintro (⟨_,h⟩ | ⟨_,h⟩) <;> exact h
    rw [he,Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun y hy hy' =>
      Finset.disjoint_left.mp hDis (mem_select.mp hy).1 (mem_select.mp hy').1
  have hCnt : (∑ x ∈ U, (hid_nb G x).card) = (ordE G U U).card + (ordE G U T).card := by
    rw [ordE_count,ordE_count,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => hPart x)
  have hIC : (ordE G U U).card ≤ 2*count G 2 := internal_charge G R hPair
  have hCross : (ordE G U T).card ≤ ∑ x ∈ T, cap x := by
    rw [ordE_swap,ordE_count]
    refine Finset.sum_le_sum fun x hx => (Finset.card_le_card ?_).trans (hCap x)
    intro y hy
    exact mem_hid_nb.mpr (mem_select.mp hy).2
  have hCapU : (∑ x ∈ U, cap x) = 3*U.card := by
    calc
      _ = ∑ _ ∈ U, (3:Nat) := Finset.sum_congr rfl (by intro x hx; simp [cap,sU x hx])
      _ = _ := by simp [Nat.mul_comm]
  have hCaps : (∑ x ∈ U, cap x) + (∑ x ∈ T, cap x) = ∑ x : Fin h, cap x := by
    rw [← Finset.sum_union hDis,hUT]
  rw [hCapU] at hCaps
  change 5*U.card ≤ 2*count G 2 + ∑ x : Fin h, cap x
  omega

private theorem weighted_bound {d s h : Nat} {G : Graph (3*d+s) h}
    (hd : 6*(s+1) ≤ d) (hc : capped G) (hT : threshold G d s)
    (hMin : ∀ x : Fin h, 3 ≤ (nb G (Sum.inr x)).card) :
    34*(3*d+s)+count G 2+23*count G 4+15*count G 0 ≤ 23*h+306*s := by
  obtain ⟨hm,hs,R,hSub,hRc,hPair⟩ := stability hd hT hc
  have h1 := small_charge hc hs hm
  have h2 := enough_good G R hSub
  have h3 := adj_charge hc hMin R hPair
  have hcap := histogram hc (fun j => 4-j)
  norm_num at hcap
  rw [hcap] at h3
  have hTotal := count_total hc
  omega

private theorem remove_hidden {d s h : Nat} {G : Graph (3*d+s) (h+1)}
    (hc : capped G) (hT : threshold G d s) (x : Fin (h+1)) (hx : (nb G (Sum.inr x)).card ≤ 2) :
    ∃ J : Graph (3*d+s) h, capped J ∧ threshold J d s := by
  classical
  let e : Fin (3*d+s) ⊕ Fin h → Fin (3*d+s) ⊕ Fin (h+1) :=
    Sum.elim Sum.inl (fun j => Sum.inr (x.succAbove j))
  have ei : Function.Injective e := by
    rintro (i | u) (j | v) hp
    · exact congrArg Sum.inl (Sum.inl.inj hp)
    · cases hp
    · cases hp
    · exact congrArg Sum.inr (x.succAbove_right_injective (Sum.inr.inj hp))
  have out : ¬ ∃ i, e i = Sum.inr x := by
    rintro ⟨i | u,hp⟩
    · cases hp
    · exact x.succAbove_ne u (Sum.inr.inj hp)
  have pre (v : Fin (3*d+s) ⊕ Fin (h+1)) (hv : v ≠ Sum.inr x) : ∃ j, e j = v := by
    cases v with
    | inl i => exact ⟨Sum.inl i,rfl⟩
    | inr y =>
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (fun h => hv (congrArg Sum.inr h))
      exact ⟨Sum.inr j,congrArg Sum.inr hj⟩
  let J := G.comap e
  have card_e (v : Fin (3*d+s) ⊕ Fin h) : (nb J v).card ≤ (nb G (e v)).card := by
    have he : (nb J v).image e ⊆ nb G (e v) := by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
      exact mem_nb.mpr (mem_nb.mp hz : J.Adj v z)
    exact (Finset.card_image_of_injective _ ei).symm.le.trans (Finset.card_le_card he)
  refine ⟨J,?_,?_⟩
  · intro v
    have he := card_e v
    cases v with
    | inl i =>
      have hC := cap_port hc i
      change (nb J (Sum.inl i)).card ≤ (nb G (Sum.inl i)).card at he
      rw [ite_eq_left (show ∃ k : Fin (3*d+s), Sum.inl i = Sum.inl k from ⟨i,rfl⟩)]
      omega
    | inr y =>
      have hC := cap_hidden hc (x.succAbove y)
      change (nb J (Sum.inr y)).card ≤ (nb G (Sum.inr (x.succAbove y))).card at he
      rw [ite_eq_right (show ¬ ∃ k : Fin (3*d+s), (Sum.inr y : Fin (3*d+s) ⊕ Fin h) = Sum.inl k by simp)]
      omega
  · intro S
    rw [hT S]
    constructor
    · rintro ⟨c,a,hc',hs⟩
      exact ⟨c ∘ e,a,fun u v hu => hc' _ _ hu,fun i hi => hs i hi⟩
    · rintro ⟨c,a,hc',hs⟩
      let p := Function.extend e c (fun _ => (0:Fin 3))
      let M := (nb G (Sum.inr x)).image p
      have hM : M.card < (Finset.univ : Finset (Fin 3)).card := by
        have hC : M.card ≤ 2 := Finset.card_image_le.trans hx
        simpa using show M.card < 3 by omega
      obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hM
      let q := Function.extend e c (fun _ => z)
      have ep (u) : p (e u) = c u := ei.extend_apply _ _ _
      have eq (u) : q (e u) = c u := ei.extend_apply _ _ _
      have qx : q (Sum.inr x) = z := Function.extend_apply' _ _ _ out
      have qoff (u) (hu : u ≠ Sum.inr x) : q u = p u := by
        obtain ⟨v,rfl⟩ := pre u hu
        rw [eq,ep]
      have excl (u) (hu : G.Adj (Sum.inr x) u) : q (Sum.inr x) ≠ q u := by
        rw [qx,qoff u hu.ne.symm]
        exact fun hh => hz (Finset.mem_image.mpr ⟨u,mem_nb.mpr hu,hh.symm⟩)
      have proper_q : proper G q := by
        intro u v huv
        by_cases hu : u = Sum.inr x
        · subst u
          exact excl v huv
        · by_cases hv : v = Sum.inr x
          · subst v
            exact (excl u huv.symm).symm
          · obtain ⟨i,rfl⟩ := pre u hu
            obtain ⟨j,rfl⟩ := pre v hv
            rw [eq,eq]
            exact hc' i j huv
      refine ⟨q,a,proper_q,fun i hi => ?_⟩
      change q (e (Sum.inl i)) ≠ a
      rw [eq]
      exact hs i hi

private theorem unweighted_bound (d s h : Nat) (hd : 6*(s+1) ≤ d) :
    ∀ G : Graph (3*d+s) h, capped G → threshold G d s → 34*(3*d+s) ≤ 23*h+306*s := by
  induction h with
  | zero =>
    intro G hc hT
    have h := weighted_bound hd hc hT (fun x => Fin.elim0 x)
    omega
  | succ h ih =>
    intro G hc hT
    by_cases hMin : ∀ x : Fin (h+1), 3 ≤ (nb G (Sum.inr x)).card
    · have h := weighted_bound hd hc hT hMin
      omega
    · push Not at hMin
      obtain ⟨x,hx⟩ := hMin
      obtain ⟨J,hJ,ht⟩ := remove_hidden hc hT x (by omega)
      have h := ih J hJ ht
      omega

end PEqualNP.Outside.L_lib_3330_aux

theorem PEqualNP.Outside.L_lib_3330 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d s h : Nat), 6*(s+1) ≤ d →
  let n := 3*d+s
  let P := Fin n
  let V := P ⊕ Fin h
  ∀ G : SimpleGraph V,
    (∀ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card +
      (if ∃ i : P, v = Sum.inl i then 1 else 0) ≤ 4) →
    (∀ S : Finset P, S.card ≤ 2*d+s ↔ ∃ (c : V → Fin 3) (a : Fin 3),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i ∈ S, c (Sum.inl i) ≠ a) →
    let count := fun j : Nat => (Finset.univ.filter (fun x : Fin h =>
      (Finset.univ.filter (fun i : P => G.Adj (Sum.inr x) (Sum.inl i))).card = j)).card
    34*n ≤ 23*h+306*s ∧
      ((∀ x : Fin h, 3 ≤ (Finset.univ.filter (fun v : V => G.Adj (Sum.inr x) v)).card) →
        34*n + count 2 + 23*count 4 + 15*count 0 ≤ 23*h+306*s) := by
  intro d s h hd n P V G hc hT count
  exact ⟨L_lib_3330_aux.unweighted_bound d s h hd G hc hT,L_lib_3330_aux.weighted_bound hd hc hT⟩
