import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25609_aux

open Finset

private noncomputable def nb {A : Type} (G : SimpleGraph A) (s : Finset A) (x : A) :=
  @Finset.filter _ (G.Adj x) (fun _ => Classical.propDecidable _) s

private theorem mem_nb {A : Type} {G : SimpleGraph A} {s : Finset A} {x y : A} :
    y ∈ nb G s x ↔ y ∈ s ∧ G.Adj x y := by simp only [nb,Finset.mem_filter]

private theorem nb_mono {A : Type} (G : SimpleGraph A) (x : A) {s t : Finset A} (h : s ⊆ t) :
    nb G s x ⊆ nb G t x := fun _ hy => mem_nb.mpr ⟨h (mem_nb.mp hy).1,(mem_nb.mp hy).2⟩

private def proper {A : Type} (G : SimpleGraph A) (s : Finset A) (c : A → Fin 3) :=
  ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v

private def colorable {A : Type} (G : SimpleGraph A) (s : Finset A) :=
  ∃ c, proper G s c

private def deg_le {A : Type} (G : SimpleGraph A) (s : Finset A) :=
  ∀ x ∈ s, (nb G s x).card ≤ 3

private def clique {A : Type} (G : SimpleGraph A) (s : Finset A) :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v

private def kfour {A : Type} (G : SimpleGraph A) (s : Finset A) :=
  ∃ t ⊆ s, t.card = 4 ∧ clique G t

private theorem deg_mono {A : Type} {G : SimpleGraph A} {s t : Finset A}
    (h : s ⊆ t) (he : deg_le G t) : deg_le G s :=
  fun x hx => (card_le_card (nb_mono G x h)).trans (he x (h hx))

private theorem kfour_mono {A : Type} {G : SimpleGraph A} {s t : Finset A}
    (h : s ⊆ t) (he : kfour G s) : kfour G t := by
  obtain ⟨Q,hQ,hc,hG⟩ := he
  exact ⟨Q,hQ.trans h,hc,hG⟩

private theorem kfour_bad {A : Type} {G : SimpleGraph A} {s : Finset A}
    (h : kfour G s) : ¬ colorable G s := by
  classical
  obtain ⟨Q,hQ,hc,hG⟩ := h
  rintro ⟨c,hcG⟩
  have hi : Set.InjOn c Q := by
    intro x hx y hy hxy
    by_contra hn
    exact (hcG x (hQ hx) y (hQ hy) (hG x hx y hy hn)) hxy
  have hle : (Q.image c).card ≤ 3 := by
    simpa using card_le_card (show Q.image c ⊆ univ from subset_univ _)
  have he := card_image_of_injOn hi
  omega

private theorem fresh (s : Finset (Fin 3)) (h : s.card ≤ 2) : ∃ i : Fin 3, i ∉ s := by
  have hl : s.card < (univ : Finset (Fin 3)).card := by simpa using show s.card < 3 by omega
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hl
  exact ⟨i,hi⟩

private theorem insert_color {A : Type} [DecidableEq A] {G : SimpleGraph A} {s : Finset A}
    {c : A → Fin 3} (hc : proper G s c) {v : A} (hv : v ∉ s)
    (h : ((nb G s v).image c).card ≤ 2) :
    ∃ d, proper G (insert v s) d ∧ ∀ x ∈ s, d x = c x := by
  obtain ⟨a,ha⟩ := fresh _ h
  let d := Function.update c v a
  have hd (x : A) (hx : x ∈ s) : d x = c x := by
    have hn : x ≠ v := fun he => hv (he ▸ hx)
    exact Function.update_of_ne hn a c
  have hself : d v = a := Function.update_self _ _ _
  have ho (x : A) (hx : x ∈ s) (hn : G.Adj v x) : d v ≠ d x := by
    rw [hself,hd x hx]
    intro he
    exact ha (mem_image.mpr ⟨x,mem_nb.mpr ⟨hx,hn⟩,he.symm⟩)
  refine ⟨d,?_,hd⟩
  intro x hx y hy hxy
  rcases mem_insert.mp hx with hx | hx
  · subst x
    rcases mem_insert.mp hy with hy | hy
    · subst y
      exact False.elim (G.irrefl hxy)
    · exact ho y hy hxy
  · rcases mem_insert.mp hy with hy | hy
    · subst y
      exact (ho x hx hxy.symm).symm
    · rw [hd x hx,hd y hy]
      exact hc x hx y hy hxy

private theorem drop_nb {A : Type} [DecidableEq A] {G : SimpleGraph A}
    {s t : Finset A} {v w : A} (hs : t ⊆ s) (hw : w ∈ nb G s v) (hn : w ∉ t)
    (hd : (nb G s v).card ≤ 3) : (nb G t v).card ≤ 2 := by
  have hh := card_le_card (show nb G t v ⊆ (nb G s v).erase w by
    intro z hz
    exact mem_erase.mpr ⟨fun h => hn (h ▸ (mem_nb.mp hz).1),nb_mono G v hs hz⟩)
  rw [card_erase_of_mem hw] at hh
  omega

private def nonedges {A : Type} (G : SimpleGraph A) (S T : Finset A) :=
  ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y

private def cutpart {A : Type} [DecidableEq A] (G : SimpleGraph A)
    (S K L R : Finset A) :=
  (L ∪ R = S \ K) ∧ Disjoint L R ∧ L.Nonempty ∧ R.Nonempty ∧ nonedges G L R

private theorem cut_sets {A : Type} [DecidableEq A] {G : SimpleGraph A}
    {S K L R : Finset A} (h : cutpart G S K L R) (hK : K ⊆ S) :
    L ⊆ S ∧ R ⊆ S ∧ Disjoint K L ∧ Disjoint K R ∧ S = K ∪ (L ∪ R) ∧
      K ∪ L ⊂ S ∧ K ∪ R ⊂ S := by
  have hL (x : A) (hx : x ∈ L) := mem_sdiff.mp (h.1 ▸ mem_union_left R hx)
  have hR (x : A) (hx : x ∈ R) := mem_sdiff.mp (h.1 ▸ mem_union_right L hx)
  have hKL := disjoint_left.mpr (fun x hk hl => (hL x hl).2 hk)
  have hKR := disjoint_left.mpr (fun x hk hr => (hR x hr).2 hk)
  refine ⟨fun x hx => (hL x hx).1,fun x hx => (hR x hx).1,hKL,hKR,?_,?_,?_⟩
  · rw [h.1,union_sdiff_of_subset hK]
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨union_subset hK (fun x hx => (hL x hx).1),?_⟩
    obtain ⟨r,hr⟩ := h.2.2.2.1
    intro he
    have hh := mem_union.mp (he.symm ▸ (hR r hr).1)
    exact hh.elim (hR r hr).2 (fun hh => disjoint_left.mp h.2.1 hh hr)
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨union_subset hK (fun x hx => (hR x hx).1),?_⟩
    obtain ⟨l,hl⟩ := h.2.2.1
    intro he
    have hh := mem_union.mp (he.symm ▸ (hL l hl).1)
    exact hh.elim (hL l hl).2 (fun hh => disjoint_left.mp h.2.1 hl hh)

private theorem glue {A : Type} [DecidableEq A] {G : SimpleGraph A} {S K L R : Finset A}
    (h : cutpart G S K L R) (hk : K ⊆ S) {c d : A → Fin 3}
    (hc : proper G (K ∪ L) c) (hd : proper G (K ∪ R) d) (he : ∀ x ∈ K, c x = d x) :
    colorable G S := by
  have hS := (cut_sets h hk).2.2.2.2.1
  let f (x : A) := if x ∈ K ∪ L then c x else d x
  have hl (x : A) (hx : x ∈ K ∪ L) : f x = c x := ite_eq_left hx
  have hr (x : A) (hx : x ∈ K ∪ R) : f x = d x := by
    rcases mem_union.mp hx with hh | hh
    · rw [hl x (mem_union_left _ hh),he x hh]
    · have hn : x ∉ K ∪ L := by
        intro hh'
        exact (mem_union.mp hh').elim
          (fun hxK => disjoint_left.mp (cut_sets h hk).2.2.2.1 hxK hh)
          (fun hl => disjoint_left.mp h.2.1 hl hh)
      exact ite_eq_right hn
  have hLc (x : A) (hx : x ∈ L) := mem_union_right K hx
  have hRc (x : A) (hx : x ∈ R) := mem_union_right K hx
  have hKc (x : A) (hx : x ∈ K) := mem_union_left L hx
  have hKr (x : A) (hx : x ∈ K) := mem_union_left R hx
  have el {x y : A} (hx : x ∈ K ∪ L) (hy : y ∈ K ∪ L) (hxy : G.Adj x y) : f x ≠ f y := by
    rw [hl x hx,hl y hy]
    exact hc x hx y hy hxy
  have er {x y : A} (hx : x ∈ K ∪ R) (hy : y ∈ K ∪ R) (hxy : G.Adj x y) : f x ≠ f y := by
    rw [hr x hx,hr y hy]
    exact hd x hx y hy hxy
  refine ⟨f,?_⟩
  intro x hx y hy hxy
  rw [hS] at hx hy
  rcases mem_union.mp hx with hx | hx
  · rcases mem_union.mp hy with hy | hy
    · exact el (hKc x hx) (hKc y hy) hxy
    · rcases mem_union.mp hy with hy | hy
      · exact el (hKc x hx) (hLc y hy) hxy
      · exact er (hKr x hx) (hRc y hy) hxy
  · rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hy with hy | hy
      · exact el (hLc x hx) (hKc y hy) hxy
      · rcases mem_union.mp hy with hy | hy
        · exact el (hLc x hx) (hLc y hy) hxy
        · exact False.elim (h.2.2.2.2 x hx y hy hxy)
    · rcases mem_union.mp hy with hy | hy
      · exact er (hRc x hx) (hKr y hy) hxy
      · rcases mem_union.mp hy with hy | hy
        · exact False.elim (h.2.2.2.2 y hy x hx hxy.symm)
        · exact er (hRc x hx) (hRc y hy) hxy

private theorem proper_comp {A : Type} {G : SimpleGraph A} {s : Finset A} {c : A → Fin 3}
    (hc : proper G s c) (p : Equiv.Perm (Fin 3)) : proper G s (p ∘ c) :=
  fun u hu v hv h e => hc u hu v hv h (p.injective e)

private theorem small_cut {A : Type} [DecidableEq A] {G : SimpleGraph A} {S : Finset A}
    (hind : ∀ T ⊂ S, colorable G T) (hn : ¬ colorable G S)
    {K L R : Finset A} (hk : K ⊆ S) (h1 : K.card ≤ 1) : ¬ cutpart G S K L R := by
  intro h
  obtain ⟨_,_,_,_,_,hL,hR⟩ := cut_sets h hk
  obtain ⟨c,hc⟩ := hind _ hL
  obtain ⟨d,hd⟩ := hind _ hR
  by_cases hK : K = ∅
  · exact hn (glue h hk hc hd (by simp [hK]))
  · have hp : 0 < K.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hK)
    obtain ⟨z,rfl⟩ := card_eq_one.mp (show K.card = 1 by omega)
    let p := Equiv.swap (d z) (c z)
    exact hn (glue h hk hc (proper_comp hd p) (by
      intro x hx
      rw [mem_singleton.mp hx]
      simp [p]))

private theorem pair_coloring {A : Type} [DecidableEq A] {G : SimpleGraph A} {L : Finset A}
    {a b : A} (hab : ¬ G.Adj a b) (ha : a ∉ L) (hb : b ∉ L)
    (hn : (nb G L a ∪ nb G L b).card ≤ 2)
    (hL : colorable G L) :
    ∃ c, proper G ({a,b} ∪ L) c ∧ c a = c b := by
  obtain ⟨c,hc⟩ := hL
  let N := nb G L a ∪ nb G L b
  obtain ⟨z,hz⟩ := fresh (N.image c) (card_image_le.trans hn)
  let d (x : A) := if x ∈ ({a,b} : Finset A) then z else c x
  have cut (x : A) (hx : x ∈ ({a,b} : Finset A)) : d x = z := ite_eq_left hx
  have outside (x : A) (hx : x ∈ L) : d x = c x := by
    have h : x ∉ ({a,b} : Finset A) := by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun e => ha (e ▸ hx),fun e => hb (e ▸ hx)⟩
    exact ite_eq_right h
  have anti (x : A) (hx : x ∈ ({a,b} : Finset A)) (y : A) (hy : y ∈ L)
      (hxy : G.Adj x y) : d x ≠ d y := by
    rw [cut x hx,outside y hy]
    intro he
    have hmem : y ∈ N := by
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_union_left _ (mem_nb.mpr ⟨hy,hxy⟩)
      · rw [mem_singleton.mp hx] at hxy
        exact mem_union_right _ (mem_nb.mpr ⟨hy,hxy⟩)
    exact hz (mem_image.mpr ⟨y,hmem,he.symm⟩)
  refine ⟨d,?_,(cut a (by simp)).trans (cut b (by simp)).symm⟩
  intro x hx y hy hxy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (G.irrefl hxy)
    · exact False.elim (hab hxy)
    · exact False.elim (hab hxy.symm)
    · exact False.elim (G.irrefl hxy)
  · exact anti x hx y hy hxy
  · exact (anti y hy x hx hxy.symm).symm
  · rw [outside x hx,outside y hy]
    exact hc x hx y hy hxy

private theorem flip_cut {A : Type} [DecidableEq A] {G : SimpleGraph A} {S K L R : Finset A}
    (h : cutpart G S K L R) : cutpart G S K R L :=
  ⟨(Finset.union_comm _ _).trans h.1,h.2.1.symm,h.2.2.2.1,h.2.2.1,
    fun x hx y hy hxy => h.2.2.2.2 y hy x hx hxy.symm⟩

private theorem touches {A : Type} [DecidableEq A] {G : SimpleGraph A} {S L R : Finset A}
    {a b : A} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (nocut : ∀ K ⊆ S, K.card ≤ 1 → ∀ L R, ¬ cutpart G S K L R)
    (h : cutpart G S {a,b} L R) : ∃ x ∈ L, G.Adj a x := by
  classical
  by_contra! hn
  have hk : ({a,b} : Finset A) ⊆ S := by simp [insert_subset_iff,ha,hb]
  obtain ⟨_,_,hKL,_,_,_,_⟩ := cut_sets h hk
  have hL : a ∉ L := fun hh => disjoint_left.mp hKL (by simp) hh
  have hQ : insert a (S \ ({a,b} : Finset A)) = S \ {b} := by
    ext x
    by_cases hx : x = a
    · subst x
      simp [ha,hab]
    · simp [hx]
  have hC : cutpart G S {b} L (insert a R) := by
    refine ⟨?_,disjoint_left.mpr ?_,h.2.2.1,⟨a,by simp⟩,?_⟩
    · rw [union_insert,h.1,hQ]
    · intro x hx hy
      exact (mem_insert.mp hy).elim (fun hh => hL (hh ▸ hx))
        (fun hh => disjoint_left.mp h.2.1 hx hh)
    · intro x hx y hy he
      rcases mem_insert.mp hy with rfl | hy
      · exact hn x hx he.symm
      · exact h.2.2.2.2 x hx y hy he
  exact nocut {b} (by simp [hb]) (by simp) L (insert a R) hC

private def augment {A : Type} (G : SimpleGraph A) {a b : A} (hab : a ≠ b) : SimpleGraph A where
  Adj x y := G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl (G.adj_symm h))
    (fun h => h.elim (fun h => Or.inr (Or.inr ⟨h.2,h.1⟩))
      (fun h => Or.inr (Or.inl ⟨h.2,h.1⟩)))⟩
  loopless := ⟨fun _ h => h.elim G.irrefl (by
    rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
    · exact hab (h₁.symm.trans h₂)
    · exact hab (h₂.symm.trans h₁))⟩

private theorem deg_augment {A : Type} [DecidableEq A] {G : SimpleGraph A} {S : Finset A}
    {a b : A} (hab : a ≠ b)
    (hd : deg_le G S) (ha : (nb G S a).card ≤ 2) (hb : (nb G S b).card ≤ 2) :
    deg_le (augment G hab) S := by
  intro x hx
  by_cases hxa : x = a
  · subst x
    have hsub : nb (augment G hab) S a ⊆ insert b (nb G S a) := by
      intro y hy
      obtain ⟨hyS,hyt⟩ := mem_nb.mp hy
      change G.Adj a y ∨ (a = a ∧ y = b) ∨ (a = b ∧ y = a) at hyt
      rcases hyt with he | ⟨_,rfl⟩ | ⟨hh,_⟩
      · exact mem_insert_of_mem (mem_nb.mpr ⟨hyS,he⟩)
      · exact mem_insert_self _ _
      · exact (hab hh).elim
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
  · by_cases hxb : x = b
    · subst x
      have hsub : nb (augment G hab) S b ⊆ insert a (nb G S b) := by
        intro y hy
        obtain ⟨hyS,hyt⟩ := mem_nb.mp hy
        change G.Adj b y ∨ (b = a ∧ y = b) ∨ (b = b ∧ y = a) at hyt
        rcases hyt with he | ⟨hh,_⟩ | ⟨_,rfl⟩
        · exact mem_insert_of_mem (mem_nb.mpr ⟨hyS,he⟩)
        · exact (hab hh.symm).elim
        · exact mem_insert_self _ _
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    · have hsub : nb (augment G hab) S x ⊆ nb G S x := by
        intro y hy
        obtain ⟨hyS,hyt⟩ := mem_nb.mp hy
        change G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) at hyt
        rcases hyt with he | ⟨hh,_⟩ | ⟨hh,_⟩
        · exact mem_nb.mpr ⟨hyS,he⟩
        · exact (hxa hh).elim
        · exact (hxb hh).elim
      exact (card_le_card hsub).trans (hd x hx)

private theorem common_aug {A : Type} [DecidableEq A] {G : SimpleGraph A} {S L : Finset A}
    {a b : A} (hab : a ≠ b) (h : kfour (augment G hab) ({a,b} ∪ L))
    (hsub : ({a,b} : Finset A) ∪ L ⊆ S) (hn : ¬ kfour G S) :
    ∃ Q ⊆ L, Q.card = 2 ∧ Q ⊆ nb G L a ∧ Q ⊆ nb G L b := by
  classical
  obtain ⟨C,hC,hc,hG⟩ := h
  have hK : ({a,b} : Finset A) ⊆ C := by
    by_contra! hh
    apply hn
    refine ⟨C,hC.trans hsub,hc,?_⟩
    intro x hx y hy hxy
    obtain ha | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := hG x hx y hy hxy
    · exact ha
    · exact (hh fun z hz => (mem_insert.mp hz).elim
        (fun he => he.symm ▸ hx) (fun he => (mem_singleton.mp he).symm ▸ hy)).elim
    · exact (hh fun z hz => (mem_insert.mp hz).elim
        (fun he => he.symm ▸ hy) (fun he => (mem_singleton.mp he).symm ▸ hx)).elim
  let Q := C \ ({a,b} : Finset A)
  have hq : Q.card = 2 := by
    rw [card_sdiff_of_subset hK,hc]
    simp [hab]
  have hQL : Q ⊆ L := by
    intro x hx
    exact (mem_union.mp (hC (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
  have haC : a ∈ C := hK (by simp)
  have hbC : b ∈ C := hK (by simp)
  have hxN (x : A) (hx : x ∈ Q) : x ≠ a ∧ x ≠ b := by
    simpa using (mem_sdiff.mp hx).2
  refine ⟨Q,hQL,hq,?_,?_⟩
  · intro x hx
    obtain ⟨hxA,hxB⟩ := hxN x hx
    have he := hG a haC x (mem_sdiff.mp hx).1 hxA.symm
    rcases he with he | ⟨_,he⟩ | ⟨he,_⟩
    · exact mem_nb.mpr ⟨hQL hx,he⟩
    · exact (hxB he).elim
    · exact (hab he).elim
  · intro x hx
    obtain ⟨hxA,hxB⟩ := hxN x hx
    have he := hG b hbC x (mem_sdiff.mp hx).1 hxB.symm
    rcases he with he | ⟨he,_⟩ | ⟨_,he⟩
    · exact mem_nb.mpr ⟨hQL hx,he⟩
    · exact (hab he.symm).elim
    · exact (hxA he).elim

private theorem other_side {A : Type} [DecidableEq A] {G : SimpleGraph A}
    {S L R Q : Finset A} {v : A} (hL : L ⊆ S) (hR : R ⊆ S)
    (hLR : Disjoint L R) (hq : Q.card = 2) (hQ : Q ⊆ nb G L v)
    (hd : (nb G S v).card ≤ 3) : (nb G R v).card ≤ 1 := by
  have hu : Q ∪ nb G R v ⊆ nb G S v :=
    union_subset (hQ.trans (nb_mono G v hL)) (nb_mono G v hR)
  have hdis : Disjoint Q (nb G R v) := disjoint_left.mpr fun x hx hy =>
    disjoint_left.mp hLR (mem_nb.mp (hQ hx)).1 (mem_nb.mp hy).1
  have hl := (card_le_card hu).trans hd
  rw [card_union_of_disjoint hdis,hq] at hl
  omega

private theorem perm_pair {A : Type} [DecidableEq A] {a b c d : A} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ p : Equiv.Perm A, p a = c ∧ p b = d := by
  let p := Equiv.swap a c
  have hpa : p a = c := Equiv.swap_apply_left _ _
  have hpb : c ≠ p b := fun he => hab (p.injective (hpa.trans he))
  let q := Equiv.swap (p b) d
  exact ⟨p.trans q,by simp [hpa,q,Equiv.swap_apply_of_ne_of_ne hpb hcd],
    by simp [q]⟩

private theorem bad_side_color {A : Type} [DecidableEq A] {G : SimpleGraph A}
    {S L R : Finset A} {a b : A} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (hnab : ¬ G.Adj a b) (hd : deg_le G S) (hn : ¬ kfour G S)
    (hind : ∀ T ⊂ S, colorable G T)
    (h : cutpart G S {a,b} L R)
    (hl₁ : (nb G L a).card ≤ 2) (hl₂ : (nb G L b).card ≤ 2)
    (hbad : kfour (augment G hab) ({a,b} ∪ L)) : colorable G S := by
  let K : Finset A := {a,b}
  have hK : K ⊆ S := by simp [K,insert_subset_iff,ha,hb]
  obtain ⟨hL,hR,hKL,hKR,_,hLS,hRS⟩ := cut_sets h hK
  obtain ⟨Q,hQL,hq,hQa,hQb⟩ := common_aug hab hbad hLS.le hn
  have e1 : nb G L a = Q := (eq_of_subset_of_card_le hQa (by omega)).symm
  have e2 : nb G L b = Q := (eq_of_subset_of_card_le hQb (by omega)).symm
  have H1 : (nb G L a ∪ nb G L b).card ≤ 2 := by simp [e1,e2,hq]
  have H2 : (nb G R a ∪ nb G R b).card ≤ 2 := by
    have h₁ := other_side hL hR h.2.1 hq hQa (hd a ha)
    have h₂ := other_side hL hR h.2.1 hq hQb (hd b hb)
    exact (card_union_le _ _).trans (by omega)
  have ol : colorable G L := hind _ ((subset_union_right : L ⊆ K ∪ L).trans_ssubset hLS)
  have orr : colorable G R := hind _ ((subset_union_right : R ⊆ K ∪ R).trans_ssubset hRS)
  have hLa : a ∉ L := fun hh => disjoint_left.mp hKL (by simp [K]) hh
  have hLb : b ∉ L := fun hh => disjoint_left.mp hKL (by simp [K]) hh
  have hRa : a ∉ R := fun hh => disjoint_left.mp hKR (by simp [K]) hh
  have hRb : b ∉ R := fun hh => disjoint_left.mp hKR (by simp [K]) hh
  obtain ⟨c,hc,ec⟩ := pair_coloring hnab hLa hLb H1 ol
  obtain ⟨d,he,ed⟩ := pair_coloring hnab hRa hRb H2 orr
  let p := Equiv.swap (d a) (c a)
  refine glue h hK hc (proper_comp he p) ?_
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · simp [p]
  · rw [mem_singleton.mp hx]
    simp [p,← ed,← ec]

private theorem large_cut {A : Type} [DecidableEq A] {G : SimpleGraph A} {S L R : Finset A}
    {a b : A} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (hnab : ¬ G.Adj a b) (hd : deg_le G S) (hn : ¬ kfour G S)
    (ih : ∀ T ⊂ S, ∀ G' : SimpleGraph A, deg_le G' T → ¬ kfour G' T → colorable G' T)
    (nocut : ∀ K ⊆ S, K.card ≤ 1 → ∀ L R, ¬ cutpart G S K L R)
    (h : cutpart G S {a,b} L R) : colorable G S := by
  let K : Finset A := {a,b}
  have hK : K ⊆ S := by simp [K,insert_subset_iff,ha,hb]
  have hFlip : cutpart G S K R L := flip_cut h
  have hSwap : ({a,b} : Finset A) = {b,a} := by simp [Finset.pair_comm]
  obtain ⟨hL,hR,hKL,hKR,_,hLS,hRS⟩ := cut_sets h hK
  obtain ⟨aL,haaL,eaL⟩ := touches hab ha hb nocut h
  obtain ⟨aR,haaR,eaR⟩ := touches hab ha hb nocut hFlip
  have hBL : cutpart G S {b,a} L R := by rw [← hSwap]; exact h
  have hBR : cutpart G S {b,a} R L := by rw [← hSwap]; exact hFlip
  obtain ⟨bL,hbbL,ebL⟩ := touches hab.symm hb ha nocut hBL
  obtain ⟨bR,hbbR,ebR⟩ := touches hab.symm hb ha nocut hBR
  have left_drop (x : A) (hx : x ∈ S) (y : A) (hy : y ∈ R) (hxy : G.Adj x y) :
      (nb G (K ∪ L) x).card ≤ 2 := by
    have hny : y ∉ K ∪ L := by
      intro hh
      exact (mem_union.mp hh).elim (fun he => disjoint_left.mp hKR he hy)
        (fun he => disjoint_left.mp h.2.1 he hy)
    exact drop_nb hLS.le (mem_nb.mpr ⟨hR hy,hxy⟩) hny (hd x hx)
  have right_drop (x : A) (hx : x ∈ S) (y : A) (hy : y ∈ L) (hxy : G.Adj x y) :
      (nb G (K ∪ R) x).card ≤ 2 := by
    have hny : y ∉ K ∪ R := by
      intro hh
      exact (mem_union.mp hh).elim (fun he => disjoint_left.mp hKL he hy)
        (fun he => disjoint_left.mp h.2.1 hy he)
    exact drop_nb hRS.le (mem_nb.mpr ⟨hL hy,hxy⟩) hny (hd x hx)
  have hla := left_drop a ha aR haaR eaR
  have hlb := left_drop b hb bR hbbR ebR
  have hra := right_drop a ha aL haaL eaL
  have hrb := right_drop b hb bL hbbL ebL
  have hind (T : Finset A) (hT : T ⊂ S) : colorable G T :=
    ih T hT G (deg_mono hT.le hd) (fun hh => hn (kfour_mono hT.le hh))
  by_cases hbL : kfour (augment G hab) (K ∪ L)
  · exact bad_side_color hab ha hb hnab hd hn hind h
      ((card_le_card (nb_mono G a subset_union_right)).trans hla)
      ((card_le_card (nb_mono G b subset_union_right)).trans hlb) hbL
  by_cases hbR : kfour (augment G hab) (K ∪ R)
  · exact bad_side_color hab ha hb hnab hd hn hind hFlip
      ((card_le_card (nb_mono G a subset_union_right)).trans hra)
      ((card_le_card (nb_mono G b subset_union_right)).trans hrb) hbR
  obtain ⟨c,hc⟩ := ih _ hLS (augment G hab) (deg_augment hab (deg_mono hLS.le hd) hla hlb) hbL
  obtain ⟨d,he⟩ := ih _ hRS (augment G hab) (deg_augment hab (deg_mono hRS.le hd) hra hrb) hbR
  have hba : (augment G hab).Adj a b := Or.inr (Or.inl ⟨rfl,rfl⟩)
  have hca : c a ≠ c b := hc a (mem_union_left _ (by simp [K]))
    b (mem_union_left _ (by simp [K])) hba
  have hda : d a ≠ d b := he a (mem_union_left _ (by simp [K]))
    b (mem_union_left _ (by simp [K])) hba
  obtain ⟨p,hp,hp'⟩ := perm_pair hda hca
  have hcl : proper G (K ∪ L) c := fun x hx y hy hh => hc x hx y hy (Or.inl hh)
  have hcr : proper G (K ∪ R) d := fun x hx y hy hh => he x hx y hy (Or.inl hh)
  refine glue h hK hcl (proper_comp hcr p) ?_
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact hp.symm
  · rw [mem_singleton.mp hx]
    exact hp'.symm

private theorem repeat_color {A : Type} [DecidableEq A] {N : Finset A} {a b : A}
    {c : A → Fin 3} (hab : a ≠ b) (ha : a ∈ N) (hb : b ∈ N)
    (he : c a = c b) (hn : N.card ≤ 3) : (N.image c).card ≤ 2 := by
  have hsub : N.image c ⊆ (N.erase a).image c := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    by_cases hh : y = a
    · subst y
      exact mem_image.mpr ⟨b,mem_erase.mpr ⟨hab.symm,hb⟩,he.symm⟩
    · exact mem_image.mpr ⟨y,mem_erase.mpr ⟨hh,hy⟩,rfl⟩
  apply (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_erase_of_mem ha]
  omega

private theorem connected_pair_color {A : Type} [DecidableEq A] {G : SimpleGraph A}
    {S : Finset A} {a b v : A} (hab : a ≠ b) (hea : ¬ G.Adj a b)
    (ha : a ∈ S) (hb : b ∈ S) (hvs : v ∈ S) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hd : deg_le G S)
    (exit : ∀ T ⊂ S \ ({a,b} : Finset A), T.Nonempty →
      ∃ x ∈ T, ∃ y ∈ (S \ ({a,b} : Finset A)) \ T, G.Adj x y) : colorable G S := by
  let K : Finset A := {a,b}
  let Q := S \ K
  have hK : K ⊆ S := by simp [K,insert_subset_iff,ha,hb]
  have hQ : Q ⊆ S := sdiff_subset
  have hv : v ∈ Q := by
    refine mem_sdiff.mpr ⟨hvs,?_⟩
    intro hh
    rcases mem_insert.mp hh with rfl | hh
    · exact G.irrefl hva
    · rw [mem_singleton.mp hh] at hvb
      exact G.irrefl hvb
  have color (T : Finset A) :
      T ⊆ Q → ∃ c, proper G (K ∪ T) c ∧ ∀ x ∈ K, c x = 0 := by
    refine Finset.strongInductionOn T ?_
    · intro T ih
      intro hT
      by_cases hne : T.Nonempty
      · have hex : ∃ x ∈ T, ∀ c : A → Fin 3, (∀ j ∈ K, c j = 0) →
          ((nb G (K ∪ T.erase x) x).image c).card ≤ 2 := by
          by_cases he : T = Q
          · subst T
            refine ⟨v,hv,fun c hc => ?_⟩
            have haK : a ∈ K := by simp [K]
            have hbK : b ∈ K := by simp [K]
            have hn := card_le_card
              (nb_mono G v (union_subset hK (erase_subset v Q |>.trans hQ)))
            exact repeat_color hab
              (mem_nb.mpr ⟨mem_union_left _ haK,hva⟩)
              (mem_nb.mpr ⟨mem_union_left _ hbK,hvb⟩)
              ((hc a haK).trans (hc b hbK).symm)
              (hn.trans (hd v hvs))
          · obtain ⟨x,hx,y,hy,hxy⟩ := exit T (Finset.ssubset_iff_subset_ne.mpr ⟨hT,he⟩) hne
            have hyQ : y ∈ Q := (mem_sdiff.mp hy).1
            have hnY : y ∉ K ∪ T.erase x := by
              intro hh
              rcases mem_union.mp hh with hKy | hTy
              · exact (mem_sdiff.mp hyQ).2 hKy
              · exact (mem_sdiff.mp hy).2 (mem_of_mem_erase hTy)
            have hsub : K ∪ T.erase x ⊆ S :=
              union_subset hK ((erase_subset _ _).trans (hT.trans hQ))
            have he := drop_nb hsub (mem_nb.mpr ⟨hQ hyQ,hxy⟩) hnY (hd x (hQ (hT hx)))
            exact ⟨x,hx,fun c _ => card_image_le.trans he⟩
        obtain ⟨x,hx,he⟩ := hex
        have hs := erase_ssubset hx
        obtain ⟨c,hc,hcK⟩ := ih _ hs (hs.le.trans hT)
        have hn : x ∉ K ∪ T.erase x := by
          intro hh
          exact (mem_union.mp hh).elim (mem_sdiff.mp (hT hx)).2 (by simp)
        obtain ⟨d,hD,heD⟩ := insert_color hc hn (he c hcK)
        have hh : insert x (K ∪ T.erase x) = K ∪ T := by
          rw [← union_insert,insert_erase hx]
        exact ⟨d,hh ▸ hD,fun i hi => (heD i (mem_union_left _ hi)).trans (hcK i hi)⟩
      · have h0 : T = ∅ := not_nonempty_iff_eq_empty.mp hne
        subst T
        refine ⟨fun _ => 0,?_,fun _ _ => rfl⟩
        intro x hx y hy hxy
        simp only [union_empty,K,mem_insert,mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact False.elim (G.irrefl hxy)
        · exact False.elim (hea hxy)
        · exact False.elim (hea hxy.symm)
        · exact False.elim (G.irrefl hxy)
  obtain ⟨c,hc,_⟩ := color Q (Finset.Subset.refl _)
  rw [union_sdiff_of_subset hK] at hc
  exact ⟨c,hc⟩

private theorem brooks {A : Type} [DecidableEq A] (S : Finset A) :
    ∀ G : SimpleGraph A, deg_le G S → ¬ kfour G S → colorable G S := by
  classical
  refine Finset.strongInductionOn S ?_
  · intro S ih
    intro G hd hn
    by_contra hnc
    have hind (T : Finset A) (hT : T ⊂ S) :=
      ih T hT G (deg_mono hT.le hd) (fun hh => hn (kfour_mono hT.le hh))
    have hdeg (v : A) (hv : v ∈ S) : (nb G S v).card = 3 := by
      by_contra hh
      have hl : (nb G S v).card ≤ 2 := by have := hd v hv; omega
      obtain ⟨c,hc⟩ := hind _ (erase_ssubset hv)
      have q : ((nb G (S.erase v) v).image c).card ≤ 2 :=
        card_image_le.trans ((card_le_card (nb_mono G v (erase_subset _ _))).trans hl)
      obtain ⟨d,hd,_⟩ := insert_color hc (by simp) q
      rw [insert_erase hv] at hd
      exact hnc ⟨d,hd⟩
    have hS : S.Nonempty := by
      by_contra h
      have h0 : S = ∅ := not_nonempty_iff_eq_empty.mp h
      exact hnc ⟨fun _ => 0,by simp [h0,proper]⟩
    obtain ⟨v,hv⟩ := hS
    have hpair : ∃ a ∈ nb G S v, ∃ b ∈ nb G S v, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra! h
      apply hn
      have hnot : v ∉ nb G S v := fun hh => G.irrefl (mem_nb.mp hh).2
      refine ⟨insert v (nb G S v),insert_subset_iff.mpr ⟨hv,fun x hx => (mem_nb.mp hx).1⟩,
        by rw [card_insert_of_notMem hnot,hdeg v hv],?_⟩
      intro x hx y hy he
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · exact (he rfl).elim
      · exact (mem_nb.mp hy).2
      · exact G.adj_symm (mem_nb.mp hx).2
      · exact h x hx y hy he
    obtain ⟨a,ha,b,hb,hab,hnab⟩ := hpair
    obtain ⟨haS,hva⟩ := mem_nb.mp ha
    obtain ⟨hbS,hvb⟩ := mem_nb.mp hb
    have no_small (K : Finset A) (hk : K ⊆ S) (hK : K.card ≤ 1) (L R : Finset A) :
        ¬ cutpart G S K L R := small_cut hind hnc hk hK
    have no_pair (L R : Finset A) : ¬ cutpart G S {a,b} L R := by
      intro he
      exact hnc (large_cut hab haS hbS hnab hd hn ih no_small he)
    apply hnc
    refine connected_pair_color hab hnab haS hbS hv hva hvb hd ?_
    intro T ht he
    let Q := S \ ({a,b} : Finset A)
    have ht' : T ⊂ Q := ht
    by_contra! h
    obtain ⟨z,hzQ,hzT⟩ := exists_mem_notMem_of_card_lt_card (card_lt_card ht')
    exact no_pair T (Q\T) ⟨union_sdiff_of_subset ht'.le,
      disjoint_left.mpr (fun y hy hy' => (mem_sdiff.mp hy').2 hy),
      he,⟨z,mem_sdiff.mpr ⟨hzQ,hzT⟩⟩,h⟩

private abbrev Input (m : Nat) := Bool → Equiv.Perm (Fin m)
private abbrev Erase (m q : Nat) := Bool → Fin m → Finset (Fin q)
private abbrev V (m q n : Nat) := (Bool × Bool × Fin m × Fin q) ⊕ Fin n
private abbrev Edges (m q n : Nat) := Finset (V m q n × V m q n)

private structure Cell (m q : Nat) where
  bank : Bool
  src : Fin m
  dst : Fin m
  slot : Fin q

private def lv {m q n : Nat} (a : Cell m q) : V m q n :=
  Sum.inl (a.bank,false,a.src,a.slot)

private def rv {m q n : Nat} (a : Cell m q) : V m q n :=
  Sum.inl (a.bank,true,a.dst,a.slot)

private theorem lr_ne {m q n : Nat} (a b : Cell m q) : lv (n:=n) a ≠ rv b := by
  simp [lv,rv]

private def active {m q : Nat} (π : Input m) (D : Erase m q) (a : Cell m q) :=
  π a.bank a.src = a.dst ∧ a.slot ∉ D a.bank a.src

private def tag {m q n : Nat} (x y : V m q n) (a : Cell m q) :=
  (x = lv a ∧ y = rv a) ∨ (y = lv a ∧ x = rv a)

private theorem tag_unique {m q n : Nat} {x y : V m q n} {a b : Cell m q}
    (ha : tag x y a) (hb : tag x y b) : a = b := by
  have same (hl : lv (n:=n) a = lv b) (hr : rv (n:=n) a = rv b) : a = b := by
    cases a; cases b
    simp [lv,rv] at hl hr
    simp_all
  rcases ha with ⟨ha,ha'⟩ | ⟨ha,ha'⟩ <;> rcases hb with ⟨hb,hb'⟩ | ⟨hb,hb'⟩
  · exact same (ha.symm.trans hb) (ha'.symm.trans hb')
  · exact (lr_ne a b (ha.symm.trans hb')).elim
  · exact (lr_ne a b (ha.symm.trans hb')).elim
  · exact same (ha.symm.trans hb) (ha'.symm.trans hb')

private def mate {m q n : Nat} (π : Input m) : V m q n → V m q n
  | Sum.inl (b,false,i,s) => Sum.inl (b,true,π b i,s)
  | Sum.inl (b,true,i,s) => Sum.inl (b,false,(π b).symm i,s)
  | Sum.inr x => Sum.inr x

private def matching {m q n : Nat} (π : Input m) (D : Erase m q) : SimpleGraph (V m q n) where
  Adj x y := ∃ a, tag x y a ∧ active π D a
  symm := ⟨fun _ _ ⟨a,ht,ha⟩ => ⟨a,ht.symm,ha⟩⟩
  loopless := ⟨fun _ ⟨a,ht,_⟩ => by
    rcases ht with ⟨h,h'⟩ | ⟨h,h'⟩ <;> exact lr_ne a a (h.symm.trans h')⟩

private theorem match_mate {m q n : Nat} {π : Input m} {D : Erase m q}
    {x y : V m q n} (h : (matching π D).Adj x y) : y = mate π x := by
  rcases h with ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,he,_⟩
  · simp [mate,lv,rv,he]
  · have hh : (π a.bank).symm a.dst = a.src := by rw [←he]; simp
    simp [mate,lv,rv,hh]

private theorem match_tag {m q n : Nat} {π : Input m} {D : Erase m q}
    {x y : V m q n} {a : Cell m q} (h : tag x y a) :
    (matching π D).Adj x y ↔ active π D a := by
  constructor
  · rintro ⟨u,hu,hc⟩
    exact (tag_unique hu h) ▸ hc
  · exact fun ha => ⟨a,h,ha⟩

private def dirOK {A : Type} (E : Finset (A × A)) :=
  ∀ p ∈ E, p.1 ≠ p.2 ∧ (p.2,p.1) ∉ E

private noncomputable def incident {A : Type} (E : Finset (A × A)) (v : A) :=
  @Finset.filter _ (fun p => p.1 = v ∨ p.2 = v) (fun _ => Classical.propDecidable _) E

private theorem mem_incident {A : Type} {E : Finset (A × A)} {v : A} {p : A × A} :
    p ∈ incident E v ↔ p ∈ E ∧ (p.1 = v ∨ p.2 = v) := by simp only [incident,mem_filter]

private def baseGraph {A : Type} (E : Finset (A × A)) (h : dirOK E) : SimpleGraph A where
  Adj x y := (x,y) ∈ E ∨ (y,x) ∈ E
  symm := ⟨fun _ _ hb => hb.symm⟩
  loopless := ⟨fun x hx => (h (x,x) (hx.elim id id)).1 rfl⟩

private theorem base_degree {A : Type} [Fintype A] [DecidableEq A] {E : Finset (A × A)}
    (he : dirOK E) (h : ∀ v, (incident E v).card ≤ 2) (v : A) :
    (nb (baseGraph E he) univ v).card ≤ 2 := by
  let f (a : A × A) := if a.1 = v then a.2 else a.1
  have hh : nb (baseGraph E he) univ v ⊆ (incident E v).image f := by
    intro x hx
    rcases (mem_nb.mp hx).2 with ha | hb
    · exact mem_image.mpr ⟨(v,x),mem_incident.mpr ⟨ha,Or.inl rfl⟩,by simp [f]⟩
    · exact mem_image.mpr ⟨(x,v),mem_incident.mpr ⟨hb,Or.inr rfl⟩,by
        simp [f,(he (x,v) hb).1]⟩
  exact (card_le_card hh).trans (card_image_le.trans (h v))

private theorem mixed_degree {m q n : Nat} (G : SimpleGraph (V m q n)) (π : Input m)
    (D : Erase m q) (h : ∀ v, (nb G univ v).card ≤ 2) :
    deg_le (G ⊔ matching π D) univ := by
  intro v _
  have hs : nb (G ⊔ matching π D) univ v ⊆ insert (mate π v) (nb G univ v) := by
    intro x hx
    rcases (mem_nb.mp hx).2 with hG | hM
    · exact mem_insert_of_mem (mem_nb.mpr ⟨mem_univ _,hG⟩)
    · exact mem_insert.mpr (Or.inl (match_mate hM))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by have := h v; omega))

private def fits {m q n : Nat} (E : Edges m q n) (π : Input m) (D : Erase m q) :=
  ∃ c : V m q n → Fin 3, (∀ p ∈ E, c p.1 ≠ c p.2) ∧
    ∀ b i k, k ∉ D b i → c (lv ⟨b,i,π b i,k⟩) ≠ c (rv ⟨b,i,π b i,k⟩)

private theorem fit_color {m q n : Nat} (E : Edges m q n) (he : dirOK E)
    (π : Input m) (D : Erase m q) :
    fits E π D ↔ colorable (baseGraph E he ⊔ matching π D) univ := by
  constructor
  · rintro ⟨c,hc,hm⟩
    have use (a : Cell m q) (ha : active π D a) : c (lv a) ≠ c (rv a) := by
      obtain ⟨hb,he⟩ := ha
      have hh := hm a.bank a.src a.slot he
      rw [hb] at hh
      exact hh
    refine ⟨c,fun x _ y _ hxy => ?_⟩
    rcases hxy with (hxy | hyx) | ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,ha⟩
    · exact hc (x,y) hxy
    · exact (hc (y,x) hyx).symm
    · exact use a ha
    · exact (use a ha).symm
  · rintro ⟨c,hc⟩
    refine ⟨c,fun p hp => hc p.1 (mem_univ _) p.2 (mem_univ _)
      (Or.inl (Or.inl hp)),fun b i s hs => ?_⟩
    exact hc _ (mem_univ _) _ (mem_univ _)
      (Or.inr ⟨⟨b,i,π b i,s⟩,Or.inl ⟨rfl,rfl⟩,rfl,hs⟩)

private theorem fits_kfour {m q n : Nat} (E : Edges m q n)
    (he : dirOK E) (hd : ∀ v, (incident E v).card ≤ 2) (π : Input m) (D : Erase m q) :
    ¬ fits E π D ↔ kfour (baseGraph E he ⊔ matching π D) univ := by
  classical
  constructor
  · intro hf
    by_contra hk
    exact hf ((fit_color E he π D).mpr
      (brooks univ _ (mixed_degree _ π D (base_degree he hd)) hk))
  · intro hk hf
    exact kfour_bad hk ((fit_color E he π D).mp hf)

private def square {A : Type} [DecidableEq A] (G : SimpleGraph A) (Q : Finset A) (a b c d : A) :=
  a ≠ b ∧ c ≠ d ∧ Q = ({a,b} : Finset A) ∪ {c,d} ∧
    ∀ x ∈ ({a,b} : Finset A), ∀ y ∈ ({c,d} : Finset A), G.Adj x y

private theorem square_disj {A : Type} [DecidableEq A] {G : SimpleGraph A} {Q : Finset A}
    {a b c d : A} (h : square G Q a b c d) :
    Disjoint ({a,b} : Finset A) {c,d} :=
  disjoint_left.mpr fun x hx hy => G.irrefl (h.2.2.2 x hx x hy)

private theorem square_size {A : Type} [DecidableEq A] {G : SimpleGraph A} {Q : Finset A}
    {a b c d : A} (h : square G Q a b c d) : Q.card = 4 := by
  rw [h.2.2.1,card_union_of_disjoint (square_disj h)]
  simp [h.1,h.2.1]

private theorem opposite {A : Type} [Fintype A] [DecidableEq A] {G : SimpleGraph A} {Q : Finset A}
    {a b c d : A} (h : square G Q a b c d) (hd : ∀ x, (nb G univ x).card ≤ 2) :
    (∀ x ∈ ({a,b} : Finset A), nb G univ x = {c,d}) ∧
      ∀ y ∈ ({c,d} : Finset A), nb G univ y = {a,b} := by
  constructor
  · intro x hx
    exact (eq_of_subset_of_card_le
      (fun y hy => mem_nb.mpr ⟨mem_univ _,h.2.2.2 x hx y hy⟩)
      ((hd x).trans_eq (by simp [h.2.1]))).symm
  · intro y hy
    exact (eq_of_subset_of_card_le
      (fun x hx => mem_nb.mpr ⟨mem_univ _,(h.2.2.2 x hx y hy).symm⟩)
      ((hd y).trans_eq (by simp [h.1]))).symm

private theorem closed_square {A : Type} [Fintype A] [DecidableEq A]
    {G : SimpleGraph A} (hd : ∀ x, (nb G univ x).card ≤ 2)
    {Q : Finset A} {a b c d : A} (h : square G Q a b c d) :
    ∀ x ∈ Q, ∀ y, G.Adj x y → y ∈ Q := by
  intro x hx y hxy
  obtain ⟨hL,hR⟩ := opposite h hd
  have hm : y ∈ nb G univ x := mem_nb.mpr ⟨mem_univ _,hxy⟩
  rw [h.2.2.1] at hx ⊢
  rcases mem_union.mp hx with hl | hr
  · exact mem_union_right _ (hL x hl ▸ hm)
  · exact mem_union_left _ (hR x hr ▸ hm)

private theorem square_into {A : Type} [DecidableEq A]
    {G : SimpleGraph A} {Q S : Finset A} {a b c d : A} (h : square G Q a b c d)
    (hS : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) (x : A) (hx : x ∈ Q) (hx' : x ∈ S) :
    Q ⊆ S := by
  have ha : a ∈ ({a,b} : Finset A) := by simp
  have hc : c ∈ ({c,d} : Finset A) := by simp
  rw [h.2.2.1] at hx ⊢
  rcases mem_union.mp hx with hl | hr
  · have hh : ({c,d} : Finset A) ⊆ S := fun y hy => hS x hx' y (h.2.2.2 x hl y hy)
    exact union_subset (fun y hy => hS c (hh hc) y (h.2.2.2 y hy c hc).symm) hh
  · have hh : ({a,b} : Finset A) ⊆ S := fun y hy => hS x hx' y (h.2.2.2 y hy x hr).symm
    exact union_subset hh (fun y hy => hS a (hh ha) y (h.2.2.2 a ha y hy))

private theorem square_same {A : Type} [Fintype A] [DecidableEq A]
    {G : SimpleGraph A} (hd : ∀ x, (nb G univ x).card ≤ 2)
    {S T : Finset A} {a b c d a' b' c' d' : A}
    (h : square G S a b c d) (h' : square G T a' b' c' d')
    (x : A) (hx : x ∈ S) (hx' : x ∈ T) : S = T :=
  eq_of_subset_of_card_le (square_into h (closed_square hd h') x hx hx')
    (by rw [square_size h,square_size h'])

private theorem pair_adj {A : Type} [DecidableEq A] {G : SimpleGraph A} {a b x y : A}
    (h : G.Adj a b) (hx : x ∈ ({a,b} : Finset A)) (hy : y ∈ ({a,b} : Finset A)) (hn : x ≠ y) :
    G.Adj x y := by
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hn rfl).elim
  · exact h
  · exact h.symm
  · exact (hn rfl).elim

private theorem square_clique {A : Type} [DecidableEq A] {G J : SimpleGraph A}
    {Q : Finset A} {a b c d : A} (h : square G Q a b c d) (hL : J.Adj a b) (hR : J.Adj c d) :
    clique (G ⊔ J) Q := by
  intro x hx y hy hn
  rw [h.2.2.1] at hx hy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact Or.inr (pair_adj hL hx hy hn)
  · exact Or.inl (h.2.2.2 x hx y hy)
  · exact Or.inl (h.2.2.2 y hy x hx).symm
  · exact Or.inr (pair_adj hR hx hy hn)

private theorem missing_diag {A : Type} [Fintype A] [DecidableEq A]
    {G : SimpleGraph A} (hd : ∀ x, (nb G univ x).card ≤ 2)
    {Q : Finset A} {a b c d : A} (h : square G Q a b c d) :
    ¬ G.Adj a b ∧ ¬ G.Adj c d := by
  obtain ⟨ha,hc⟩ := opposite h hd
  have hf := disjoint_left.mp (square_disj h)
  constructor
  · intro hab
    have hx : b ∈ nb G univ a := mem_nb.mpr ⟨mem_univ _,hab⟩
    exact hf (by simp) (ha a (by simp) ▸ hx)
  · intro hcd
    have hx : d ∈ nb G univ c := mem_nb.mpr ⟨mem_univ _,hcd⟩
    exact hf (hc c (by simp) ▸ hx) (by simp)

private structure Block {m q n : Nat} (G : SimpleGraph (V m q n)) (Q : Finset (V m q n)) where
  a : V m q n
  b : V m q n
  c : V m q n
  d : V m q n
  x : Cell m q
  y : Cell m q
  shape : square G Q a b c d
  ht : tag a b x
  hu : tag c d y

private theorem block_clique {m q n : Nat} {G : SimpleGraph (V m q n)}
    {Q : Finset (V m q n)} (B : Block G Q) (π : Input m) (D : Erase m q)
    (hd : ∀ x, (nb G univ x).card ≤ 2) :
    clique (G ⊔ matching π D) Q ↔ active π D B.x ∧ active π D B.y := by
  constructor
  · intro hc
    have ⟨ha,hb⟩ := missing_diag hd B.shape
    have hmem (u : V m q n) (hu : u ∈ ({B.a,B.b} : Finset _) ∪ {B.c,B.d}) :
        u ∈ Q := B.shape.2.2.1.symm ▸ hu
    have ab := hc B.a (hmem _ (mem_union_left _ (by simp))) B.b
      (hmem _ (mem_union_left _ (by simp))) B.shape.1
    have cd := hc B.c (hmem _ (mem_union_right _ (by simp))) B.d
      (hmem _ (mem_union_right _ (by simp))) B.shape.2.1
    exact ⟨(match_tag B.ht).mp (ab.resolve_left ha),(match_tag B.hu).mp (cd.resolve_left hb)⟩
  · rintro ⟨hx,hy⟩
    exact square_clique B.shape ((match_tag B.ht).mpr hx) ((match_tag B.hu).mpr hy)

private theorem find_block {m q n : Nat} {G : SimpleGraph (V m q n)} (π : Input m) (D : Erase m q)
    (hd : ∀ x, (nb G univ x).card ≤ 2)
    (Q : Finset (V m q n)) (hQ : Q.card = 4)
    (hcl : clique (G ⊔ matching π D) Q) : Nonempty (Block G Q) := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Q.card by omega)
  have hdeg := (card_le_card (nb_mono G a (subset_univ Q))).trans (hd a)
  have hl : (nb G Q a).card < (Q.erase a).card := by rw [card_erase_of_mem ha,hQ]; omega
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card hl
  have hab := (mem_erase.mp hb).1.symm
  have hbQ := mem_of_mem_erase hb
  have habG : ¬ G.Adj a b := fun hh => hbn (mem_nb.mpr ⟨hbQ,hh⟩)
  have habM : (matching π D).Adj a b := (hcl a ha b hbQ hab).resolve_left habG
  let K : Finset (V m q n) := {a,b}
  let R := Q \ K
  have hK : K ⊆ Q := by simp [K,insert_subset_iff,ha,hbQ]
  have hrc : R.card = 2 := by rw [card_sdiff_of_subset hK,hQ]; simp [K,hab]
  obtain ⟨c,d,hcd,hr⟩ := card_eq_two.mp hrc
  have hr' : K ∪ R = Q := union_sdiff_of_subset hK
  have hsv (v : V m q n) (hv : v ∈ K) : mate π v ∈ K := by
    rcases mem_insert.mp hv with hv | hv
    · subst v
      rw [← match_mate habM]
      simp [K]
    · rw [mem_singleton.mp hv,← match_mate habM.symm]
      simp [K]
  have cross (u : V m q n) (hu : u ∈ K) (v : V m q n) (hv : v ∈ R) : G.Adj u v := by
    obtain ⟨hvQ,hvK⟩ := mem_sdiff.mp hv
    have hne : u ≠ v := fun h => hvK (h ▸ hu)
    exact (hcl u (hK hu) v hvQ hne).resolve_right (fun h => hvK ((match_mate h).symm ▸ hsv u hu))
  have hshape : square G Q a b c d := ⟨hab,hcd,by rw [← hr]; exact hr'.symm,
    fun u hu v hv => cross u hu v (hr.symm ▸ hv)⟩
  have hcR : c ∈ R := by rw [hr]; simp
  have hdR : d ∈ R := by rw [hr]; simp
  have hcQ : c ∈ Q := (mem_sdiff.mp hcR).1
  have hdQ : d ∈ Q := (mem_sdiff.mp hdR).1
  obtain ⟨x,hx,_⟩ := habM
  obtain ⟨y,hy,_⟩ := (hcl c hcQ d hdQ hcd).resolve_left (missing_diag hd hshape).2
  exact ⟨⟨a,b,c,d,x,y,hshape,hx,hy⟩⟩

private noncomputable def internal {A : Type} (E : Finset (A × A)) (Q : Finset A) :=
  @Finset.filter _ (fun p => p.1 ∈ Q ∧ p.2 ∈ Q) (fun _ => Classical.propDecidable _) E

private theorem mem_internal {A : Type} {E : Finset (A × A)} {Q : Finset A} {p : A × A} :
    p ∈ internal E Q ↔ p ∈ E ∧ p.1 ∈ Q ∧ p.2 ∈ Q := by simp only [internal,mem_filter]

private theorem square_edges {A : Type} [DecidableEq A] (E : Finset (A × A)) (he : dirOK E)
    {Q : Finset A} {a b c d : A} (h : square (baseGraph E he) Q a b c d) :
    4 ≤ (internal E Q).card := by
  let L : Finset A := {a,b}
  let R : Finset A := {c,d}
  let S := L.product R
  let f (p : A × A) := if p ∈ E then p else (p.2,p.1)
  have fmem (p : A × A) (hp : p ∈ S) : f p ∈ internal E Q := by
    obtain ⟨hpL,hpR⟩ := mem_product.mp hp
    have hf := h.2.2.2 p.1 hpL p.2 hpR
    have hl : p.1 ∈ Q := h.2.2.1.symm ▸ mem_union_left R hpL
    have hr : p.2 ∈ Q := h.2.2.1.symm ▸ mem_union_right L hpR
    by_cases hh : p ∈ E
    · exact mem_internal.mpr (by simpa only [f,ite_eq_left hh] using And.intro hh (And.intro hl hr))
    · have he' : (p.2,p.1) ∈ E := hf.resolve_left hh
      simp only [f,ite_eq_right hh]
      exact mem_internal.mpr ⟨he',hr,hl⟩
  have inj : Set.InjOn f S := by
    intro p hp u hu hh
    obtain ⟨hpL,hpR⟩ := mem_product.mp hp
    obtain ⟨huL,huR⟩ := mem_product.mp hu
    have hid := disjoint_left.mp (square_disj h)
    by_cases h₁ : p ∈ E <;> by_cases h₂ : u ∈ E
    · simpa only [f,ite_eq_left h₁,ite_eq_left h₂] using hh
    · simp only [f,ite_eq_left h₁,ite_eq_right h₂] at hh
      exact False.elim (hid hpL (congrArg Prod.fst hh ▸ huR))
    · simp only [f,ite_eq_right h₁,ite_eq_left h₂] at hh
      exact False.elim (hid huL (congrArg Prod.fst hh ▸ hpR))
    · simp only [f,ite_eq_right h₁,ite_eq_right h₂] at hh
      exact Prod.ext (Prod.mk.inj hh).2 (Prod.mk.inj hh).1
  have hSc : S.card = 4 := by simp [S,L,R,h.1,h.2.1]
  rw [← hSc]
  exact card_le_card_of_injOn f fmem inj

private def intact {m q : Nat} : Erase m q := fun _ _ => ∅

private def ErasureBound {m q : Nat} (e : Bool → Nat) (D : Erase m q) :=
  ∀ b i, (D b i).card ≤ e b

private def exactFits {m q n : Nat} (e : Bool → Nat) (E : Edges m q n) :=
  ∀ π D, ErasureBound e D → (fits E π D ↔ π false = π true)

private noncomputable def select {X : Type} (S : Finset X) (p : X → Prop) :=
  @Finset.filter X p (fun x => Classical.propDecidable (p x)) S

private theorem mem_select {X : Type} {S : Finset X} {p : X → Prop} {x : X} :
    x ∈ select S p ↔ x ∈ S ∧ p x := by simp only [select, mem_filter]

private theorem card_select {X : Type} (S : Finset X) (p : X → Prop) :
    (select S p).card =
      ∑ x ∈ S, @ite Nat (p x) (Classical.propDecidable (p x)) 1 0 := by
  letI : DecidablePred p := fun x => Classical.propDecidable (p x)
  simpa only [select,Nat.cast_id] using (sum_boole (R := Nat) p S).symm

private noncomputable def blocks {m q n : Nat} (G : SimpleGraph (V m q n)) :
    Finset (Finset (V m q n)) :=
  @Finset.filter _ (fun Q => Nonempty (Block G Q)) (fun _ => Classical.propDecidable _) univ

private theorem mem_blocks {m q n : Nat} {G : SimpleGraph (V m q n)}
    {Q : Finset (V m q n)} : Q ∈ blocks G ↔ Nonempty (Block G Q) := by
  simp [blocks]

private noncomputable def witness {m q n : Nat} {G : SimpleGraph (V m q n)}
    (Q : ↥(blocks G)) : Block G Q.val :=
  Classical.choice (mem_blocks.mp Q.property)

private theorem block_count {m q n : Nat} (E : Edges m q n) (he : dirOK E)
    (hd : ∀ v, (incident E v).card ≤ 2) : 4 * (blocks (baseGraph E he)).card ≤ E.card := by
  classical
  let T := blocks (baseGraph E he)
  have hU : (T.biUnion (internal E)).card ≤ E.card := by
    apply card_le_card
    intro p hp
    obtain ⟨Q,_,hq⟩ := mem_biUnion.mp hp
    exact (mem_internal.mp hq).1
  have hdj : (↑T : Set (Finset (V m q n))).PairwiseDisjoint (internal E) := by
    intro P hp Q hq hPQ
    change Disjoint (internal E P) (internal E Q)
    refine disjoint_left.mpr fun x hx hy => ?_
    exact hPQ (square_same (base_degree he hd) (witness ⟨P,hp⟩).shape (witness ⟨Q,hq⟩).shape
      x.1 (mem_internal.mp hx).2.1 (mem_internal.mp hy).2.1)
  rw [card_biUnion hdj] at hU
  calc
    4*T.card = ∑ _ ∈ T, (4 : Nat) := by simp [Nat.mul_comm]
    _ ≤ ∑ Q ∈ T, (internal E Q).card :=
      sum_le_sum (fun Q hQ => square_edges E he (witness ⟨Q,hQ⟩).shape)
    _ ≤ E.card := hU

private theorem blocked {m q n : Nat} (E : Edges m q n) (he : dirOK E)
    (hd : ∀ v, (incident E v).card ≤ 2) (π : Input m) (D : Erase m q) :
    ¬ fits E π D ↔
      ∃ Q : ↥(blocks (baseGraph E he)), active π D (witness Q).x ∧ active π D (witness Q).y := by
  rw [fits_kfour E he hd π D]
  constructor
  · rintro ⟨Q,_,hQ,hC⟩
    let R : ↥(blocks (baseGraph E he)) := ⟨Q,mem_blocks.mpr (find_block π D (base_degree he hd) Q hQ hC)⟩
    exact ⟨R,(block_clique (witness R) π D (base_degree he hd)).mp hC⟩
  · rintro ⟨Q,hQ⟩
    exact ⟨Q.val,subset_univ _,square_size (witness Q).shape,
      (block_clique (witness Q) π D (base_degree he hd)).mpr hQ⟩

private def Block.pick {m q n : Nat} {G : SimpleGraph (V m q n)} {Q}
    (B : Block G Q) (b : Bool) : Cell m q :=
  if B.x.bank = b then B.x else B.y

private theorem pick_bank {m q n : Nat} {G : SimpleGraph (V m q n)} {Q}
    (B : Block G Q) (hb : B.x.bank ≠ B.y.bank) (b : Bool) : (B.pick b).bank = b := by
  cases hx : B.x.bank <;> cases hy : B.y.bank <;> cases b <;> simp_all [Block.pick]

private theorem picks {m q n : Nat} {G : SimpleGraph (V m q n)} {Q} (B : Block G Q)
    (hb : B.x.bank ≠ B.y.bank) (p : Cell m q → Prop) :
    (∀ b, p (B.pick b)) ↔ p B.x ∧ p B.y := by
  cases hx : B.x.bank <;> cases hy : B.y.bank <;> simp_all [Block.pick, Bool.forall_bool, and_comm]

private theorem incompatible {m q n : Nat} {E : Edges m q n} (he : dirOK E)
    (hd : ∀ v, (incident E v).card ≤ 2) {e : Bool → Nat} (hE : exactFits e E)
    (Q : ↥(blocks (baseGraph E he))) (π : Input m)
    (hx : active π intact (witness Q).x) (hy : active π intact (witness Q).y) :
    let B := witness Q
    B.x.bank ≠ B.y.bank ∧
    ((B.pick false).src = (B.pick true).src ∧ (B.pick false).dst ≠ (B.pick true).dst ∨
      (B.pick false).src ≠ (B.pick true).src ∧ (B.pick false).dst = (B.pick true).dst) := by
  dsimp
  let B := witness Q
  have no (p : Equiv.Perm (Fin m)) (hp : p B.x.src = B.x.dst)
      (hq : p B.y.src = B.y.dst) : False := by
    have hab : ErasureBound e (intact : Erase m q) := by intro b i; simp [intact]
    have f := (hE (fun _ => p) intact hab).mpr rfl
    exact (blocked E he hd _ _).mpr ⟨Q,⟨hp, by simp [intact]⟩,⟨hq, by simp [intact]⟩⟩ f
  have hb : B.x.bank ≠ B.y.bank := by
    intro hh
    exact no (π B.x.bank) hx.1 (hh.symm ▸ hy.1)
  refine ⟨hb,?_⟩
  let a := B.pick false
  let b := B.pick true
  have hpe (p : Equiv.Perm (Fin m)) (h₁ : p a.src = a.dst) (h₂ : p b.src = b.dst) : False := by
    have he' : ∀ c, p (B.pick c).src = (B.pick c).dst := by
      intro c
      cases c <;> assumption
    exact no p ((picks B hb (fun u => p u.src = u.dst)).mp he').1
      ((picks B hb (fun u => p u.src = u.dst)).mp he').2
  change (a.src = b.src ∧ a.dst ≠ b.dst) ∨ (a.src ≠ b.src ∧ a.dst = b.dst)
  by_cases hsrc : a.src = b.src
  · left
    refine ⟨hsrc,?_⟩
    intro hdst
    exact hpe (Equiv.swap a.src a.dst) (Equiv.swap_apply_left _ _)
      (by rw [← hsrc,← hdst,Equiv.swap_apply_left])
  · right
    refine ⟨hsrc,?_⟩
    by_contra hdst
    obtain ⟨p,h₁,h₂⟩ := perm_pair hsrc hdst
    exact hpe p h₁ h₂

private theorem many_blocks {m q n : Nat} {E : Edges m q n} (he : dirOK E)
    (hd : ∀ v, (incident E v).card ≤ 2) {e : Bool → Nat} (hE : exactFits e E)
    (π : Input m) (hneq : π false ≠ π true) :
    let T := ↥(blocks (baseGraph E he))
    e false + e true + 1 ≤
      (select (univ : Finset T) (fun Q => active π intact (witness Q).x ∧
        active π intact (witness Q).y)).card := by
  classical
  let T := ↥(blocks (baseGraph E he))
  let U := select (univ : Finset T) fun Q => active π intact (witness Q).x ∧
    active π intact (witness Q).y
  have d (Q : T) (hQ : Q ∈ U) : (witness Q).x.bank ≠ (witness Q).y.bank :=
    (incompatible he hd hE Q π (mem_select.mp hQ).2.1 (mem_select.mp hQ).2.2).1
  change _ ≤ U.card
  by_contra! hun
  obtain ⟨L,hL,hLc⟩ := exists_subset_card_eq (s := U) (min_le_right (e false) U.card)
  let R := U \ L
  have hRc : R.card ≤ e true := by
    have heq : R.card = U.card - L.card := card_sdiff_of_subset hL
    rw [heq,hLc]
    omega
  have hLa : L.card ≤ e false := hLc.le.trans (min_le_left _ _)
  let kill (b : Bool) := if b then R else L
  let D : Erase m q := fun b _ => (kill b).image fun Q => ((witness Q).pick b).slot
  have hD : ErasureBound e D := by
    intro b i
    apply card_image_le.trans
    cases b
    · exact hLa
    · exact hRc
  have hn : ¬ fits E π D := fun h => hneq ((hE π D hD).mp h)
  obtain ⟨Q,hx,hy⟩ := (blocked E he hd π D).mp hn
  have hQ : Q ∈ U := mem_select.mpr ⟨mem_univ _,⟨hx.1,by simp [intact]⟩,⟨hy.1,by simp [intact]⟩⟩
  have hits := (picks (witness Q) (d Q hQ) (active π D)).mpr ⟨hx,hy⟩
  have impossible (b : Bool) (hb : Q ∈ kill b) : False := by
    have hk := (hits b).2
    rw [pick_bank _ (d Q hQ) b] at hk
    exact hk (mem_image.mpr ⟨Q,hb,rfl⟩)
  by_cases h' : Q ∈ L
  · exact impossible false h'
  · exact impossible true (mem_sdiff.mpr ⟨hQ,h'⟩)

private abbrev IncPair (m : Nat) := {p : Fin m × Fin m // p.1 < p.2}
private abbrev NePair (m : Nat) := {p : Fin m × Fin m // p.1 ≠ p.2}
private abbrev Test (m : Nat) := IncPair m × NePair m

private theorem card_inc (m : Nat) : Fintype.card (IncPair m) = m.choose 2 := by
  classical
  let S := (univ : Finset (Fin m)).powersetCard 2
  let f (p : IncPair m) : ↥S := ⟨{p.val.1,p.val.2},by simp [S,p.property.ne]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro s t he
      have eq : ({s.val.1,s.val.2} : Finset (Fin m)) = {t.val.1,t.val.2} := congrArg Subtype.val he
      have h₁ : s.val.1 ∈ ({t.val.1,t.val.2} : Finset (Fin m)) := eq ▸ (by simp)
      have h₂ : s.val.2 ∈ ({t.val.1,t.val.2} : Finset (Fin m)) := eq ▸ (by simp)
      have h₃ : t.val.1 ∈ ({s.val.1,s.val.2} : Finset (Fin m)) := eq.symm ▸ (by simp)
      have lt₁ := s.property
      have lt₂ := t.property
      simp only [mem_insert,mem_singleton] at h₁ h₂ h₃
      have hfirst : s.val.1=t.val.1 := by
        apply le_antisymm
        · exact h₃.elim (fun h => h.ge) (fun h => h ▸ lt₁.le)
        · exact h₁.elim (fun h => h.ge) (fun h => h ▸ lt₂.le)
      refine Subtype.ext (Prod.ext hfirst (h₂.resolve_left ?_))
      intro hh
      exact lt₁.ne (hfirst.trans hh.symm)
    · intro t
      have hT := (mem_powersetCard.mp t.property).2
      obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hT
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨⟨(a,b),h⟩,Subtype.ext he.symm⟩
      · exact ⟨⟨(b,a),h⟩,Subtype.ext (by rw [he,pair_comm])⟩
  rw [Fintype.card_of_bijective hf,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

private theorem card_nepair (m : Nat) : Fintype.card (NePair m) = m * (m-1) := by
  classical
  have f := Equiv.subtypeProdEquivSigmaSubtype (fun a b : Fin m => a ≠ b)
  have nc (a : Fin m) : Fintype.card {b : Fin m // a ≠ b} = m-1 := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_subtype_eq']
  change Fintype.card {p : Fin m × Fin m // p.1 ≠ p.2} = _
  rw [Fintype.card_congr f,Fintype.card_sigma]
  simp [nc,Nat.mul_comm]

private abbrev Test.i {m : Nat} (t : Test m) := t.1.val.1
private abbrev Test.j {m : Nat} (t : Test m) := t.1.val.2
private abbrev Test.a {m : Nat} (t : Test m) := t.2.val.1
private abbrev Test.b {m : Nat} (t : Test m) := t.2.val.2

private theorem test_ext {m : Nat} {s t : Test m}
    (hi : s.i=t.i) (hj : s.j=t.j) (ha : s.a=t.a) (hb : s.b=t.b) : s=t :=
  Prod.ext (Subtype.ext (Prod.ext hi hj)) (Subtype.ext (Prod.ext ha hb))

private noncomputable def perm {m : Nat} (t : Test m) : Equiv.Perm (Fin m) :=
  Classical.choose (perm_pair t.1.property.ne t.2.property)

private theorem perm_i {m : Nat} (t : Test m) : perm t t.i=t.a :=
  (Classical.choose_spec (perm_pair t.1.property.ne t.2.property)).1

private theorem perm_j {m : Nat} (t : Test m) : perm t t.j=t.b :=
  (Classical.choose_spec (perm_pair t.1.property.ne t.2.property)).2

private noncomputable def trial {m : Nat} (t : Test m) : Input m :=
  fun b => if b then (Equiv.swap t.i t.j).trans (perm t) else perm t

private theorem trial_neq {m : Nat} (t : Test m) : trial t false ≠ trial t true := by
  intro he
  have h := congrArg (fun p : Equiv.Perm (Fin m) => p t.i) he
  exact t.2.property (by simpa [trial,perm_i,perm_j] using h)

private theorem row_form {m : Nat} (t : Test m) (x u v : Fin m) (hn : u ≠ v)
    (h : trial t false x=u ∧ trial t true x=v) :
    (t.i=x ∧ t.a=u ∧ t.b=v) ∨ (t.j=x ∧ t.b=u ∧ t.a=v) := by
  by_cases hi : x=t.i
  · subst x
    left
    simpa [trial,perm_i,perm_j] using h
  by_cases hj : x=t.j
  · subst x
    right
    simpa [trial,perm_i,perm_j] using h
  exfalso
  exact hn ((h.1.symm).trans (by simpa [trial,Equiv.swap_apply_of_ne_of_ne hi hj] using h.2))

private theorem col_form {m : Nat} (t : Test m) (x y u : Fin m) (hn : x ≠ y)
    (h : trial t false x=u ∧ trial t true y=u) :
    (t.i=x ∧ t.j=y ∧ t.a=u) ∨ (t.i=y ∧ t.j=x ∧ t.b=u) := by
  have e : x = Equiv.swap t.i t.j y := (perm t).injective (h.1.trans h.2.symm)
  by_cases hi : y=t.i
  · have hx : x=t.j := by simpa [hi] using e
    right
    exact ⟨hi.symm,hx.symm,by simpa [trial,hx,perm_j] using h.1⟩
  by_cases hj : y=t.j
  · have hx : x=t.i := by simpa [hj] using e
    left
    exact ⟨hx.symm,hj.symm,by simpa [trial,hx,perm_i] using h.1⟩
  exact (hn (by simpa [Equiv.swap_apply_of_ne_of_ne hi hj] using e)).elim

private theorem row_capacity {m : Nat} (F : Finset (Test m)) (x u v : Fin m) (hn : u ≠ v)
    (h : ∀ t ∈ F, trial t false x=u ∧ trial t true x=v) : F.card ≤ m-1 := by
  classical
  let f (t : Test m) := if t.i=x then t.j else t.i
  have ha (t : Test m) (ht : t.j=x) : t.i≠x := fun he => t.1.property.ne (he.trans ht.symm)
  have hm (t : Test m) (ht : t∈F) : f t ∈ (univ : Finset (Fin m)).erase x := by
    rcases row_form t x u v hn (h t ht) with ⟨hi,_,_⟩ | ⟨hj,_,_⟩
    · have hd : t.j≠x := fun he => t.1.property.ne (hi.trans he.symm)
      simp [f,hi,hd]
    · simp [f,ha t hj]
  suffices hi : Set.InjOn f F by
    simpa using card_le_card_of_injOn f hm hi
  intro s hs t ht he
  have sl : s.i < s.j := s.1.property
  have tl : t.i < t.j := t.1.property
  rcases row_form s x u v hn (h s hs) with ⟨si,sa,sb⟩ | ⟨sj,sb,sa⟩ <;>
    rcases row_form t x u v hn (h t ht) with ⟨ti,ta,tb⟩ | ⟨tj,tb,ta⟩
  · exact test_ext (si.trans ti.symm) (by simpa [f,si,ti] using he) (sa.trans ta.symm) (sb.trans tb.symm)
  · have hst : s.j=t.i := by simpa [f,si,ha t tj] using he
    rw [si,hst] at sl
    rw [tj] at tl
    exact (lt_asymm sl tl).elim
  · have hst : s.i=t.j := by simpa [f,ha s sj,ti] using he
    rw [sj,hst] at sl
    rw [ti] at tl
    exact (lt_asymm sl tl).elim
  · exact test_ext (by simpa [f,ha s sj,ha t tj] using he) (sj.trans tj.symm)
      (sa.trans ta.symm) (sb.trans tb.symm)

private theorem col_capacity {m : Nat} (F : Finset (Test m)) (x y u : Fin m) (hn : x ≠ y)
    (h : ∀ t ∈ F, trial t false x=u ∧ trial t true y=u) : F.card ≤ m-1 := by
  classical
  let f (t : Test m) := if t.a=u then t.b else t.a
  have ha (t : Test m) (ht : t.b=u) : t.a≠u := fun he => t.2.property (he.trans ht.symm)
  have hm (t : Test m) (ht : t∈F) : f t ∈ (univ : Finset (Fin m)).erase u := by
    rcases col_form t x y u hn (h t ht) with ⟨_,_,he⟩ | ⟨_,_,he⟩
    · have hd : t.b≠u := fun hh => t.2.property (he.trans hh.symm)
      simp [f,he,hd]
    · simp [f,ha t he]
  suffices hi : Set.InjOn f F by
    simpa using card_le_card_of_injOn f hm hi
  intro s hs t ht he
  have sl : s.i < s.j := s.1.property
  have tl : t.i < t.j := t.1.property
  rcases col_form s x y u hn (h s hs) with ⟨si,sj,sa⟩ | ⟨si,sj,sb⟩ <;>
    rcases col_form t x y u hn (h t ht) with ⟨ti,tj,ta⟩ | ⟨ti,tj,tb⟩
  · exact test_ext (si.trans ti.symm) (sj.trans tj.symm)
      (sa.trans ta.symm) (by simpa [f,sa,ta] using he)
  · rw [si,sj] at sl
    rw [ti,tj] at tl
    exact (lt_asymm sl tl).elim
  · rw [si,sj] at sl
    rw [ti,tj] at tl
    exact (lt_asymm sl tl).elim
  · exact test_ext (si.trans ti.symm) (sj.trans tj.symm)
      (by simpa [f,ha s sb,ha t tb] using he) (sb.trans tb.symm)

private theorem lower {m q n : Nat} (hm : 2 ≤ m) (e : Bool → Nat) (E : Edges m q n)
    (he : dirOK E) (hd : ∀ v, (incident E v).card ≤ 2) (hE : exactFits e E) :
    4 * (e false + e true + 1) * m * m.choose 2 ≤ E.card := by
  classical
  let T := ↥(blocks (baseGraph E he))
  let p (t : Test m) (Q : T) := active (trial t) intact (witness Q).x ∧
    active (trial t) intact (witness Q).y
  let U (t : Test m) := select (univ : Finset T) (p t)
  let W (Q : T) := select (univ : Finset (Test m)) fun t => p t Q
  have lo (t : Test m) : e false + e true + 1 ≤ (U t).card :=
    many_blocks he hd hE _ (trial_neq t)
  have hi (Q : T) : (W Q).card ≤ m-1 := by
    by_cases hne : (W Q).Nonempty
    · obtain ⟨t,ht⟩ := hne
      have hh := (mem_select.mp ht).2
      obtain ⟨hb,hc⟩ := incompatible he hd hE Q (trial t) hh.1 hh.2
      let a := (witness Q).pick false
      let b := (witness Q).pick true
      have all (s : Test m) (hs : s∈ W Q) : trial s false a.src=a.dst ∧ trial s true b.src=b.dst := by
        have ha := (picks (witness Q) hb (active (trial s) intact)).mpr (mem_select.mp hs).2
        have fa := (ha false).1
        have fb := (ha true).1
        rw [pick_bank _ hb false] at fa
        rw [pick_bank _ hb true] at fb
        exact ⟨fa,fb⟩
      rcases hc with ⟨hs,ht⟩ | ⟨hs,ht⟩
      · apply row_capacity (W Q) a.src a.dst b.dst ht
        intro s hv
        exact ⟨(all s hv).1,by rw [hs]; exact (all s hv).2⟩
      · apply col_capacity (W Q) a.src b.src a.dst hs
        intro s hv
        exact ⟨(all s hv).1,by rw [ht]; exact (all s hv).2⟩
    · simp [not_nonempty_iff_eq_empty.mp hne]
  let r := e false + e true + 1
  have ct : Fintype.card (Test m) = m.choose 2 * (m*(m-1)) := by
    rw [Fintype.card_prod,card_inc,card_nepair]
  have hs : (r*m*m.choose 2)*(m-1) ≤ Fintype.card T * (m-1) := calc
    (r*m*m.choose 2)*(m-1) = Fintype.card (Test m) * r := by rw [ct]; ac_rfl
    _ = ∑ _ : Test m, r := by simp
    _ ≤ ∑ t : Test m, (U t).card := sum_le_sum (fun t _ => lo t)
    _ = ∑ Q : T, (W Q).card := by
      simp only [U,W,card_select]
      exact Finset.sum_comm
    _ ≤ ∑ _ : T, (m-1) := sum_le_sum (fun t _ => hi t)
    _ = Fintype.card T * (m-1) := by simp
  have hb : r*m*m.choose 2 ≤ Fintype.card T := Nat.le_of_mul_le_mul_right hs (by omega)
  rw [Fintype.card_coe] at hb
  calc
    _ = 4 * (r*m*m.choose 2) := by simp [r,Nat.mul_assoc]
    _ ≤ 4 * (blocks (baseGraph E he)).card := Nat.mul_le_mul_left 4 hb
    _ ≤ E.card := block_count E he hd

private theorem some_rise {m : Nat} (π : Input m) (h : π false ≠ π true) :
    ∃ i, π false i < π true i := by
  classical
  by_contra! hle
  have hex : ∃ i, π true i < π false i := by
    by_contra! hge
    exact h (Equiv.ext fun i => le_antisymm (hge i) (hle i))
  obtain ⟨i,hi⟩ := hex
  have H := sum_lt_sum (s := (univ : Finset (Fin m)))
    (f := fun i => (π true i).val) (g := fun i => (π false i).val)
    (fun i _ => hle i) ⟨i,mem_univ _,hi⟩
  rw [Equiv.sum_comp (π true) Fin.val,Equiv.sum_comp (π false) Fin.val] at H
  exact (lt_irrefl _ H)

private abbrev Spec (r m : Nat) := IncPair m × Fin m × Fin r

private def jump {r m : Nat} (s : Spec r m) : Fin (m-1) :=
  ⟨s.1.val.2.val - s.1.val.1.val - 1,by
    have h := s.1.property
    change s.1.val.1.val < s.1.val.2.val at h
    have h' := s.1.val.2.isLt
    omega⟩

private def code {r m : Nat} (s : Spec r m) : Fin (r*m*(m-1)) :=
  finProdFinEquiv (finProdFinEquiv (s.2.2,s.2.1+s.1.val.1),jump s)

private def vertex {r m : Nat} (s : Spec r m) (b side : Bool) : V m (r*m*(m-1)) 0 :=
  Sum.inl (b,side,if side then (if b then s.1.val.2 else s.1.val.1) else s.2.1,code s)

private theorem vertex_unique {r m : Nat} [NeZero m] {s t : Spec r m} {b b' side side' : Bool}
    (h : vertex s b side = vertex t b' side') : s=t ∧ b=b' ∧ side=side' := by
  simp only [vertex,Sum.inl.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,hn,hc⟩ := h
  obtain ⟨hcode,hjump⟩ := Prod.mk.inj (finProdFinEquiv.injective hc)
  obtain ⟨hr,hadd⟩ := Prod.mk.inj (finProdFinEquiv.injective hcode)
  have hh := congrArg Fin.val hjump
  change s.1.val.2.val - s.1.val.1.val - 1 = t.1.val.2.val - t.1.val.1.val - 1 at hh
  have hs := s.1.property
  have ht := t.1.property
  change s.1.val.1.val < s.1.val.2.val at hs
  change t.1.val.1.val < t.1.val.2.val at ht
  have ab (ha : s.1.val.1=t.1.val.1) : s.1.val.2=t.1.val.2 := by
    have hv := congrArg Fin.val ha
    exact Fin.ext (by omega)
  have ba (hb : s.1.val.2=t.1.val.2) : s.1.val.1=t.1.val.1 := by
    have hv := congrArg Fin.val hb
    exact Fin.ext (by omega)
  have finish (hi : s.2.1=t.2.1) (ha : s.1.val.1=t.1.val.1) : s=t :=
    Prod.ext (Subtype.ext (Prod.ext ha (ab ha))) (Prod.ext hi hr)
  have via (ha : s.1.val.1=t.1.val.1) : s=t := by
    rw [ha] at hadd
    exact finish (add_right_cancel hadd) ha
  refine ⟨?_,rfl,rfl⟩
  cases side
  · have hi : s.2.1=t.2.1 := hn
    rw [hi] at hadd
    exact finish hi (add_left_cancel hadd)
  · cases b
    · exact via hn
    · exact via (ba hn)

private def slotCell {r m : Nat} (s : Spec r m) (b : Bool) : Cell m (r*m*(m-1)) :=
  ⟨b,s.2.1,if b then s.1.val.2 else s.1.val.1,code s⟩

private theorem spare {r m : Nat} {e : Bool → Nat} (hr : r = e false + e true + 1)
    (D : Erase m (r*m*(m-1))) (hD : ErasureBound e D) (p : IncPair m) (i : Fin m) :
    ∃ k : Fin r, code (p,i,k) ∉ D false i ∧ code (p,i,k) ∉ D true i := by
  classical
  by_contra! h
  let T := D false i ∪ D true i
  let f (k : Fin r) : Fin (r*m*(m-1)) := code (p,i,k)
  have hi : Function.Injective f := by
    intro a b he
    have h₁ := (Prod.mk.inj (finProdFinEquiv.injective he)).1
    exact (Prod.mk.inj (finProdFinEquiv.injective h₁)).1
  have hsub : (univ : Finset (Fin r)).image f ⊆ T := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    by_cases h₁ : f k ∈ D false i
    · exact mem_union_left _ h₁
    · exact mem_union_right _ (h k h₁)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hcard
  have h₁ := hD false i
  have h₂ := hD true i
  omega

private theorem upper {m : Nat} (hm : 2 ≤ m) (e : Bool → Nat) :
    let r := e false + e true + 1
    ∃ E : Edges m (r*m*(m-1)) 0, dirOK E ∧ (∀ x, (incident E x).card ≤ 2) ∧
      E.card = 4*r*m*m.choose 2 ∧ exactFits e E := by
  classical
  letI : NeZero m := ⟨by omega⟩
  let r := e false + e true + 1
  let q := r*m*(m-1)
  let P := Spec r m
  let v (s : P) (b d : Bool) : V m q 0 := vertex s b d
  let edge (s : P × Bool × Bool) := (v s.1 false s.2.1,v s.1 true s.2.2)
  let E : Edges m q 0 := univ.image edge
  have me (s : P) (b c : Bool) : (v s false b,v s true c) ∈ E :=
    mem_image.mpr ⟨(s,b,c),mem_univ _,rfl⟩
  have ae (z : V m q 0 × V m q 0) (hz : z ∈ E) :
      ∃ s : P, ∃ b c : Bool, (v s false b,v s true c) = z := by
    obtain ⟨⟨s,b,c⟩,_,he⟩ := mem_image.mp hz
    exact ⟨s,b,c,he⟩
  have hE : dirOK E := by
    intro z hz
    obtain ⟨s,b,c,rfl⟩ := ae z hz
    constructor
    · intro h
      exact Bool.noConfusion (vertex_unique h).2.1
    · intro h
      obtain ⟨t,u,w,he⟩ := ae _ h
      exact Bool.noConfusion (vertex_unique (congrArg Prod.fst he)).2.1
  have hDeg (x : V m q 0) : (incident E x).card ≤ 2 := by
    by_cases hex : ∃ s : P, ∃ b d : Bool, x = v s b d
    · obtain ⟨s,b,d,rfl⟩ := hex
      let en (t : Bool) := if b then (v s false t,v s true d) else (v s false d,v s true t)
      have hsub : incident E (v s b d) ⊆ (univ : Finset Bool).image en := by
        intro z hz
        obtain ⟨he,ho⟩ := mem_incident.mp hz
        obtain ⟨s',z₁,z₂,rfl⟩ := ae z he
        rcases ho with ho | ho
        · obtain ⟨hs,hb,hd⟩ := vertex_unique ho
          subst s'; subst b; subst z₁
          exact mem_image.mpr ⟨z₂,mem_univ _,rfl⟩
        · obtain ⟨hs,hb,hd⟩ := vertex_unique ho
          subst s'; subst b; subst z₂
          exact mem_image.mpr ⟨z₁,mem_univ _,rfl⟩
      exact (card_le_card hsub).trans (card_image_le.trans (by simp))
    · have h0 : ¬ (incident E x).Nonempty := by
        rintro ⟨z,hz⟩
        obtain ⟨he,ho⟩ := mem_incident.mp hz
        obtain ⟨s,b,c,rfl⟩ := ae z he
        rcases ho with ho | ho
        · exact hex ⟨s,false,b,ho.symm⟩
        · exact hex ⟨s,true,c,ho.symm⟩
      simp [not_nonempty_iff_eq_empty.mp h0]
  have hcard : E.card = 4*r*m*m.choose 2 := by
    have he : Function.Injective edge := by
      intro s t h
      have h₁ := vertex_unique (congrArg Prod.fst h)
      have h₂ := vertex_unique (congrArg Prod.snd h)
      exact Prod.ext h₁.1 (Prod.ext h₁.2.2 h₂.2.2)
    change (univ.image edge).card = _
    rw [card_image_of_injective _ he,card_univ]
    simp only [P,Spec,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,card_inc]
    ring
  let G := baseGraph E hE
  let Q (s : P) := ({v s false false,v s false true} : Finset _) ∪ {v s true false,v s true true}
  have hshape (s : P) : square G (Q s) (v s false false) (v s false true)
      (v s true false) (v s true true) := by
    refine ⟨fun h => Bool.noConfusion (vertex_unique h).2.2,fun h => Bool.noConfusion (vertex_unique h).2.2,rfl,?_⟩
    intro x hx y hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact Or.inl (me s _ _)
  let B (s : P) : Block G (Q s) :=
    ⟨v s false false,v s false true,v s true false,v s true true,
      slotCell s false,slotCell s true,hshape s,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  have v_mem (s : P) (b d : Bool) : v s b d ∈ Q s := by cases b <;> cases d <;> simp [Q]
  have belongs (a b : V m q 0) (hab : G.Adj a b) : ∃ s : P, a ∈ Q s := by
    rcases hab with h | h
    · obtain ⟨s,u,w,he⟩ := ae (a,b) h
      have h' : v s false u = a := (Prod.mk.inj he).1
      exact ⟨s,by rw [← h']; exact v_mem s false u⟩
    · obtain ⟨s,u,w,he⟩ := ae (b,a) h
      have h' : v s true w = a := (Prod.mk.inj he).2
      exact ⟨s,by rw [← h']; exact v_mem s true w⟩
  refine ⟨E,hE,hDeg,hcard,?_⟩
  intro π D hD
  constructor
  · intro hf
    by_contra hne
    obtain ⟨i,hlt⟩ := some_rise π hne
    let p : IncPair m := ⟨(π false i,π true i),hlt⟩
    obtain ⟨k,h₁,h₂⟩ := spare (r:=r) rfl D hD p i
    let s : P := (p,i,k)
    have ha : active π D (slotCell s false) := ⟨rfl,h₁⟩
    have hb : active π D (slotCell s true) := ⟨rfl,h₂⟩
    have bad : kfour (G ⊔ matching π D) univ :=
      ⟨Q s,subset_univ _,square_size (hshape s),
        (block_clique (B s) π D (base_degree hE hDeg)).mpr ⟨ha,hb⟩⟩
    exact (fits_kfour E hE hDeg π D).mpr bad hf
  · intro he
    by_contra hf
    obtain ⟨U,_,hc,hcl⟩ := (fits_kfour E hE hDeg π D).mp hf
    let W : Block G U := Classical.choice (find_block π D (base_degree hE hDeg) U hc hcl)
    obtain ⟨s,hs⟩ := belongs W.a W.c (W.shape.2.2.2 _ (by simp) _ (by simp))
    have hU : W.a ∈ U :=
      (congrArg (fun F : Finset (V m q 0) => W.a ∈ F) W.shape.2.2.1).mpr (mem_union_left _ (by simp))
    have H := square_same (base_degree hE hDeg) W.shape (hshape s) W.a hU hs
    rw [H] at hcl
    obtain ⟨ha,hb⟩ := (block_clique (B s) π D (base_degree hE hDeg)).mp hcl
    have h₁ : π false s.2.1=s.1.val.1 := ha.1
    have h₂ : π true s.2.1=s.1.val.2 := hb.1
    rw [← he] at h₂
    exact s.1.property.ne (h₁.symm.trans h₂)

end PEqualNP.Outside.L_lib_25609_aux

theorem PEqualNP.Outside.L_lib_25609 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m : Nat) (e : Bool → Nat), 2 ≤ m →
  let I := Fin m
  let P := fun q : Nat => Bool × Bool × I × Fin q
  let V := fun q n : Nat => P q ⊕ Fin n
  let Edges := fun q n : Nat => Finset (V q n × V q n)
  let simple := fun (q n : Nat) (E : Edges q n) =>
    ∀ p ∈ E, p.1 ≠ p.2 ∧ (p.2,p.1) ∉ E
  let deg := fun (q n : Nat) (E : Edges q n) (x : V q n) =>
    (E.filter (fun p => p.1 = x ∨ p.2 = x)).card
  let exact := fun (q n : Nat) (E : Edges q n) =>
    ∀ (π : Bool → Equiv.Perm I) (D : Bool → I → Finset (Fin q)),
      (∀ b i, (D b i).card ≤ e b) →
      ((∃ c : V q n → Fin 3,
        (∀ p ∈ E, c p.1 ≠ c p.2) ∧
        ∀ b i k, k ∉ D b i →
          c (Sum.inl (b,false,i,k)) ≠ c (Sum.inl (b,true,π b i,k))) ↔
        π false = π true)
  let reps := e false + e true + 1
  let cost := 4 * reps * m * Nat.choose m 2
  (∀ (q n : Nat) (E : Edges q n), simple q n E → (∀ x, deg q n E x ≤ 2) →
    exact q n E → cost ≤ E.card) ∧
  (let q := reps * m * (m-1)
   ∃ E : Edges q 0, simple q 0 E ∧ (∀ x, deg q 0 E x ≤ 2) ∧
     E.card = cost ∧ exact q 0 E) := by
  intro m e hm I P V Edges simple deg exactFits reps cost
  exact ⟨fun _ _ E => L_lib_25609_aux.lower hm e E,L_lib_25609_aux.upper hm e⟩
