import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2592_aux

private def clique {A : Type} (G : SimpleGraph A) (s : Finset A) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → G.Adj i j

private noncomputable def family {A : Type} (G : SimpleGraph A) (s : Finset A) : Finset (Finset A) := by
  classical
  exact s.powerset.filter (clique G)

private noncomputable def count {A : Type} (G : SimpleGraph A) (s : Finset A) := (family G s).card

private theorem mem_family {A : Type} (G : SimpleGraph A) (s t : Finset A) :
    t ∈ family G s ↔ t ⊆ s ∧ clique G t := by
  classical
  simp [family]

private theorem mono {A : Type} {G : SimpleGraph A} {s t : Finset A} (h : s ⊆ t) :
    count G s ≤ count G t := by
  apply Finset.card_le_card
  intro q hq
  exact (mem_family G t q).mpr ⟨((mem_family G s q).mp hq).1.trans h,((mem_family G s q).mp hq).2⟩

private theorem count_empty {A : Type} (G : SimpleGraph A) : count G ∅ = 1 := by
  classical
  have h : family G ∅ = {∅} := by
    ext t
    rw [mem_family]
    simp only [Finset.subset_empty, Finset.mem_singleton]
    exact ⟨And.left,fun h => ⟨h,by subst t; simp [clique]⟩⟩
  simp [count,h]

private theorem count_bottom {A : Type} (s : Finset A) : count (⊥ : SimpleGraph A) s = s.card+1 := by
  classical
  have he : family (⊥ : SimpleGraph A) s = insert ∅ (s.image fun a => {a}) := by
    ext t
    rw [mem_family,Finset.mem_insert,Finset.mem_image]
    constructor
    · rintro ⟨ht,hc⟩
      by_cases ho : t.Nonempty
      · obtain ⟨a,ha⟩ := ho
        refine Or.inr ⟨a,ht ha,?_⟩
        apply Finset.Subset.antisymm
        · exact Finset.singleton_subset_iff.mpr ha
        · intro z hz
          rw [Finset.mem_singleton]
          by_contra h
          exact hc z hz a ha h
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp ho)
    · rintro (rfl | ⟨a,ha,rfl⟩) <;> simp [clique, *]
  have hnot : ∅ ∉ (s.image fun a => ({a} : Finset A)) := by simp
  have hinj : Set.InjOn (fun a : A => ({a} : Finset A)) (↑s) := by
    intro a _ b _ h
    simpa using h
  rw [count,he,Finset.card_insert_of_notMem hnot,Finset.card_image_of_injOn hinj]

private theorem count_map {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B)
    (f : A ↪ B) (he : ∀ i j, H.Adj (f i) (f j) ↔ G.Adj i j) (s : Finset A) :
    count H (s.map f) = count G s := by
  classical
  have hcl (q : Finset A) : clique H (q.map f) ↔ clique G q := by
    constructor
    · intro h x hx y hy hxy
      exact (he _ _).mp (h _ (Finset.mem_map_of_mem _ hx) _ (Finset.mem_map_of_mem _ hy)
        (fun hh => hxy (f.injective hh)))
    · intro h x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      exact (he _ _).mpr (h _ ha _ hb (fun hh => hxy (congrArg f hh)))
  have heq : family H (s.map f) = (family G s).map (Finset.mapEmbedding f).toEmbedding := by
    ext q
    rw [mem_family,Finset.mem_map]
    constructor
    · rintro ⟨hq,hqc⟩
      obtain ⟨u,hu,rfl⟩ := Finset.subset_map_iff.mp hq
      exact ⟨u,(mem_family _ _ _).mpr ⟨hu,(hcl u).mp hqc⟩,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨Finset.map_subset_map.mpr ((mem_family _ _ _).mp hu).1,(hcl u).mpr ((mem_family _ _ _).mp hu).2⟩
  simp [count,heq]

private theorem number_family {A : Type} [Fintype A] (G : SimpleGraph A) :
    ∃ H : SimpleGraph (Fin (Fintype.card A)), count H Finset.univ = count G Finset.univ := by
  classical
  let e := (Fintype.equivFin A).symm
  refine ⟨G.comap e,?_⟩
  have hm := count_map (G.comap e) G e.toEmbedding (fun _ _ => Iff.rfl) Finset.univ
  have ht : (Finset.univ : Finset (Fin (Fintype.card A))).map e.toEmbedding = Finset.univ := by
    ext a
    simp only [Finset.mem_map,Finset.mem_univ,true_and,iff_true]
    exact e.surjective a
  rw [ht] at hm
  exact hm.symm

private noncomputable def minCard (m : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), count G Finset.univ = m}

private theorem minimum_exists {m : ℕ} (hm : 1 ≤ m) :
    ∃ G : SimpleGraph (Fin (minCard m)), count G Finset.univ = m := by
  change minCard m ∈ {n : ℕ | ∃ G : SimpleGraph (Fin n), count G Finset.univ = m}
  unfold minCard
  apply Nat.sInf_mem
  refine ⟨m-1,⊥,?_⟩
  rw [count_bottom,Finset.card_univ,Fintype.card_fin]
  omega

private theorem min_le {A : Type} [Fintype A] (G : SimpleGraph A) {m : ℕ}
    (h : count G Finset.univ = m) : minCard m ≤ Fintype.card A := by
  obtain ⟨H,hH⟩ := number_family G
  exact Nat.sInf_le ⟨H,hH.trans h⟩

private theorem min_le_subset {A : Type} (G : SimpleGraph A) (s : Finset A) {m : ℕ}
    (h : count G s = m) : minCard m ≤ s.card := by
  classical
  let f : ↥s ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
  let H : SimpleGraph ↥s := G.comap f
  have ht : (Finset.univ : Finset ↥s).map f = s := by
    ext a
    exact ⟨fun ha => by obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp ha; exact x.property,
      fun ha => Finset.mem_map_of_mem f (Finset.mem_univ (⟨a,ha⟩ : ↥s))⟩
  have hm := count_map H G f (fun _ _ => Iff.rfl) Finset.univ
  rw [ht,h] at hm
  simpa using min_le H hm.symm

private theorem fam_inter {A : Type} [DecidableEq A] (G : SimpleGraph A) (s t : Finset A) (hd : Disjoint s t) :
    (family G s ∩ family G t : Finset (Finset A)) = {∅} := by
  classical
  ext u
  simp only [Finset.mem_inter,Finset.mem_singleton,mem_family]
  constructor
  · rintro ⟨⟨h₁,_⟩,⟨h₂,_⟩⟩
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun a ha => (Finset.disjoint_left.mp hd) (h₁ ha) (h₂ ha))
  · rintro rfl
    simp [clique]

private theorem count_disjoint {A : Type} [Fintype A] (G : SimpleGraph A)
    (s t : Finset A) (hd : Disjoint s t) :
    count G s + count G t ≤ count G Finset.univ + 1 := by
  classical
  have hcard := Finset.card_union_add_card_inter (family G s) (family G t)
  rw [fam_inter G s t hd,Finset.card_singleton] at hcard
  have hm : (family G s ∪ family G t).card ≤ count G Finset.univ := by
    apply Finset.card_le_card
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact (mem_family _ _ _).mpr ⟨Finset.subset_univ _,((mem_family _ _ _).mp hu).2⟩
    · exact (mem_family _ _ _).mpr ⟨Finset.subset_univ _,((mem_family _ _ _).mp hu).2⟩
  unfold count at hm ⊢
  omega

private def join {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B) (edge : Option (A × B)) :
    SimpleGraph (A ⊕ B) where
  Adj
    | .inl a,.inl b => G.Adj a b
    | .inr a,.inr b => H.Adj a b
    | .inl a,.inr b | .inr b,.inl a => edge = some (a,b)
  symm := by
    constructor
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact G.symm.symm _ _ h
    · exact h
    · exact h
    · exact H.symm.symm _ _ h
  loopless := by
    constructor
    intro x
    rcases x with x|x
    · exact G.loopless.irrefl _
    · exact H.loopless.irrefl _

private abbrev leftSet (A B : Type) [Fintype A] : Finset (A ⊕ B) :=
  Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩

private abbrev rightSet (A B : Type) [Fintype B] : Finset (A ⊕ B) :=
  Finset.univ.map ⟨Sum.inr,Sum.inr_injective⟩

private theorem split_disjoint (A B : Type) [Fintype A] [Fintype B] :
    Disjoint (leftSet A B) (rightSet A B) := by
  rw [Finset.disjoint_left]
  intro u hu hv
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hv
  change Sum.inr b = Sum.inl a at hb
  cases hb

private theorem count_join {A B : Type} [Fintype A] [Fintype B]
    (G : SimpleGraph A) (H : SimpleGraph B) (edge : Option (A × B)) :
    count (join G H edge) Finset.univ + 1 =
      count G Finset.univ + count H Finset.univ + (if edge.isSome then 1 else 0) := by
  classical
  let J := join G H edge
  let s := family J (leftSet A B)
  let t := family J (rightSet A B)
  let u : Finset (Finset (A ⊕ B)) := match edge with
    | none => ∅
    | some (a,b) => {{Sum.inl a, Sum.inr b}}
  have hsl : s.card = count G Finset.univ :=
    count_map G J ⟨Sum.inl,Sum.inl_injective⟩ (fun _ _ => Iff.rfl) _
  have htl : t.card = count H Finset.univ :=
    count_map H J ⟨Sum.inr,Sum.inr_injective⟩ (fun _ _ => Iff.rfl) _
  have hex : family J Finset.univ = s ∪ t ∪ u := by
    ext q
    simp only [Finset.mem_union,mem_family,Finset.subset_univ,true_and,s,t]
    have hL (a : A) : Sum.inl a ∈ leftSet A B := Finset.mem_map_of_mem _ (Finset.mem_univ a)
    have hR (b : B) : Sum.inr b ∈ rightSet A B := Finset.mem_map_of_mem _ (Finset.mem_univ b)
    constructor
    · intro h
      by_cases hl : q ⊆ leftSet A B
      · exact Or.inl (Or.inl ⟨hl,h⟩)
      · by_cases hr : q ⊆ rightSet A B
        · exact Or.inl (Or.inr ⟨hr,h⟩)
        · rw [Finset.not_subset] at hl hr
          obtain ⟨x,hx,hx'⟩ := hl
          obtain ⟨y,hy,hy'⟩ := hr
          rcases x with a|b
          · exact False.elim (hx' (hL a))
          · rcases y with a|b'
            · have he : edge = some (a,b) := h (.inl a) hy (.inr b) hx (by simp)
              apply Or.inr
              simp only [u,he,Finset.mem_singleton]
              ext z
              simp only [Finset.mem_insert,Finset.mem_singleton]
              constructor
              · intro hz
                rcases z with a'|b'
                · left
                  have hh : edge = some (a',b) := h (.inl a') hz (.inr b) hx (by simp)
                  exact congrArg Sum.inl (congrArg Prod.fst (Option.some.inj (hh.symm.trans he)))
                · right
                  have hh : edge = some (a,b') := h (.inl a) hy (.inr b') hz (by simp)
                  exact congrArg Sum.inr (congrArg Prod.snd (Option.some.inj (hh.symm.trans he)))
              · rintro (rfl|rfl)
                · exact hy
                · exact hx
            · exact False.elim (hy' (hR b'))
    · rintro ((⟨_,h⟩|⟨_,h⟩)|h)
      · exact h
      · exact h
      · cases edge with
        | none => simp [u] at h
        | some p =>
          rcases p with ⟨a,b⟩
          have hq : q = {Sum.inl a,Sum.inr b} := Finset.mem_singleton.mp h
          subst q
          intro x hx y hy he
          simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
          rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | contradiction | rfl
  have hdis : Disjoint (s ∪ t) u := by
    rw [Finset.disjoint_left]
    intro q hq hu
    cases edge with
    | none => simp [u] at hu
    | some p =>
      rcases p with ⟨a,b⟩
      have hq' : q = {Sum.inl a,Sum.inr b} := Finset.mem_singleton.mp hu
      subst q
      have haveL : Sum.inl a ∈ leftSet A B := Finset.mem_map_of_mem _ (Finset.mem_univ a)
      have haveR : Sum.inr b ∈ rightSet A B := Finset.mem_map_of_mem _ (Finset.mem_univ b)
      rcases Finset.mem_union.mp hq with hq|hq
      · exact (Finset.disjoint_left.mp (split_disjoint A B))
          (((mem_family _ _ _).mp hq).1 (by simp)) haveR
      · exact (Finset.disjoint_left.mp (split_disjoint A B)) haveL
          (((mem_family _ _ _).mp hq).1 (by simp))
  have hi := Finset.card_union_add_card_inter s t
  change _ + (family J (leftSet A B) ∩ family J (rightSet A B)).card = _ at hi
  rw [fam_inter J _ _ (split_disjoint A B),Finset.card_singleton,hsl,htl] at hi
  have hu : u.card = (if edge.isSome then 1 else 0) := by cases edge <;> simp [u]
  rw [count,hex,Finset.card_union_of_disjoint hdis,hu,← hi]
  omega

private theorem minimum_with_isolate {A : Type} (G : SimpleGraph A) (s : Finset A) :
    minCard (count G s+1) ≤ s.card+1 := by
  classical
  let f : ↥s ↪ A := ⟨Subtype.val,Subtype.val_injective⟩
  let H := G.comap f
  let J := join H (⊥ : SimpleGraph Unit) none
  have hh : count H Finset.univ = count G s := by
    have ht : (Finset.univ : Finset ↥s).map f = s := by
      ext a
      exact ⟨fun ha => by obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp ha; exact x.property,
        fun ha => Finset.mem_map_of_mem f (Finset.mem_univ (⟨a,ha⟩ : ↥s))⟩
    have hm := count_map H G f (fun _ _ => Iff.rfl) Finset.univ
    rwa [ht,eq_comm] at hm
  have hj := count_join H (⊥ : SimpleGraph Unit) none
  have hb : count (⊥ : SimpleGraph Unit) Finset.univ = 2 := by simp [count_bottom]
  simp only [hh,hb,Option.isSome_none,Bool.false_eq_true,↓reduceIte,add_zero] at hj
  have hj' : count J Finset.univ = count G s+1 := by dsimp [J]; omega
  simpa [Fintype.card_sum] using min_le J hj'

private def completion (M k : ℕ) : Prop :=
  ∃ (d : Nat) (G : SimpleGraph (Fin d)) (A B P Q : Finset (Fin d)),
    d ≤ k ∧ Disjoint A B ∧ P ⊆ A ∧ Q ⊆ B ∧ count G Finset.univ = M ∧
      count G A + count G P = M ∧ count G B + count G Q = M

private theorem completion_lower {M k : ℕ} (h : completion M k) :
    2*(minCard (M/2)+M%2) ≤ k := by
  classical
  obtain ⟨d,G,A,B,P,Q,hd,hAB,hP,hQ,hM,hA,hB⟩ := h
  have hct := count_disjoint G A B hAB
  rw [hM] at hct
  have hpA := mono (G := G) hP
  have hpB := mono (G := G) hQ
  have bound (S R : Finset (Fin d)) (hR : R ⊆ S)
      (hSR : count G S + count G R = M) (hS : count G S ≤ M/2+1) :
      minCard (M/2)+M%2 ≤ S.card := by
    have hm := mono (G := G) hR
    by_cases he : count G S = M/2
    · have hmod : M%2 = 0 := by omega
      simpa [hmod] using min_le_subset G S he
    · have hS' : count G S = M/2+1 := by omega
      have hlt : count G R < count G S := by omega
      have hrc : R.card+1 ≤ S.card := by
        apply Finset.card_lt_card
        apply lt_of_le_of_ne hR
        intro hes
        rw [hes] at hlt
        exact (lt_irrefl _ hlt)
      by_cases hm0 : M%2 = 0
      · have hum : count G R+1 = M/2 := by omega
        have hb := minimum_with_isolate G R
        rw [hum] at hb
        omega
      · have hum : count G R = M/2 := by omega
        have hmin := min_le_subset G R hum
        omega
  have ha := bound A P hP hA (by omega)
  have hb := bound B Q hQ hB (by omega)
  have hsz := Finset.card_le_card (Finset.subset_univ (A ∪ B))
  rw [Finset.card_union_of_disjoint hAB,Finset.card_univ,Fintype.card_fin] at hsz
  omega

private theorem assemble {A : Type} [Fintype A] (G : SimpleGraph A) (P : Finset A)
    (edge : Option (A × A)) {M k : ℕ} (hk : 2*Fintype.card A ≤ k)
    (h1 : count G Finset.univ + count G P = M)
    (h2 : count G Finset.univ + count G Finset.univ + (if edge.isSome then 1 else 0) = M+1) :
    completion M k := by
  classical
  let B := A ⊕ A
  let e := Fintype.equivFin B
  let J := join G G edge
  let H := J.comap e.symm
  let f : A ↪ B := ⟨Sum.inl,Sum.inl_injective⟩
  let g : A ↪ B := ⟨Sum.inr,Sum.inr_injective⟩
  have hm (S : Finset B) : count H (S.map e.toEmbedding) = count J S :=
    count_map J H e.toEmbedding (fun x y => by simp [H,SimpleGraph.comap]) _
  have hf (S : Finset A) : count J (S.map f) = count G S :=
    count_map G J f (fun _ _ => Iff.rfl) _
  have hg (S : Finset A) : count J (S.map g) = count G S :=
    count_map G J g (fun _ _ => Iff.rfl) _
  have hsz : Fintype.card B ≤ k := by simpa only [B,Fintype.card_sum,two_mul] using hk
  refine ⟨Fintype.card B,H,(Finset.univ.map f).map e.toEmbedding,(Finset.univ.map g).map e.toEmbedding,
    (P.map f).map e.toEmbedding,(P.map g).map e.toEmbedding,hsz,?_,?_,?_,?_,?_,?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y,hy,hy'⟩ := Finset.mem_map.mp hx
    obtain ⟨z,hz,hz'⟩ := Finset.mem_map.mp hx'
    have h : y = z := e.injective (hy'.trans hz'.symm)
    subst z
    exact Finset.disjoint_left.mp (split_disjoint A A) hy hz
  · exact Finset.map_subset_map.mpr (Finset.map_subset_map.mpr (Finset.subset_univ _))
  · exact Finset.map_subset_map.mpr (Finset.map_subset_map.mpr (Finset.subset_univ _))
  · have hu : (Finset.univ : Finset B).map e.toEmbedding = Finset.univ := by
      ext x
      simp only [Finset.mem_map,Finset.mem_univ,true_and,iff_true]
      exact e.surjective x
    have hJ := count_join G G edge
    have hJ' := hm Finset.univ
    rw [hu] at hJ'
    change count J Finset.univ + 1 = _ at hJ
    omega
  · rw [hm,hm,hf,hf]
    exact h1
  · rw [hm,hm,hg,hg]
    exact h1

private theorem completion_upper {M k : ℕ} (hM : 3 ≤ M)
    (hk : 2*(minCard (M/2)+M%2) ≤ k) : completion M k := by
  classical
  obtain ⟨G,hG⟩ := minimum_exists (m := M/2) (by omega)
  let n := minCard (M/2)
  by_cases he : M%2 = 0
  · have hn : 0 < n := by
      by_contra! h0
      have huu : (Finset.univ : Finset (Fin n)) = ∅ := Finset.card_eq_zero.mp (by simp; omega)
      change count G (Finset.univ : Finset (Fin n)) = M/2 at hG
      rw [huu,count_empty] at hG
      omega
    let j : Fin n := ⟨0,hn⟩
    apply assemble G Finset.univ (some (j,j))
    · simpa [n,he] using hk
    · rw [hG]; omega
    · rw [hG]; simp; omega
  · let H := join G (⊥ : SimpleGraph Unit) none
    let P := leftSet (Fin n) Unit
    have hP : count H P = M/2 :=
      (count_map G H ⟨Sum.inl,Sum.inl_injective⟩ (fun _ _ => Iff.rfl) _).trans hG
    have hH : count H Finset.univ = M/2+1 := by
      have hh := count_join G (⊥ : SimpleGraph Unit) none
      simp [hG,count_bottom] at hh
      change count (join G (⊥ : SimpleGraph Unit) none) Finset.univ = _
      omega
    apply assemble H P none
    · have hmod : M%2 = 1 := by omega
      simpa [Fintype.card_sum,n,hmod] using hk
    · rw [hH,hP]; omega
    · rw [hH]; simp; omega

end PEqualNP.Outside.L_lib_2592_aux

theorem PEqualNP.Outside.L_lib_2592 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let C := fun (d : Nat) (G : SimpleGraph (Fin d)) (U : Finset (Fin d)) =>
    (U.powerset.filter (fun S => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j)).card
  let g := fun r : Nat => sInf {d : Nat | ∃ G : SimpleGraph (Fin d), C d G Finset.univ = r}
  ∀ M k : Nat, 3 ≤ M →
    ((∃ (d : Nat) (G : SimpleGraph (Fin d)) (A B P Q : Finset (Fin d)),
        d ≤ k ∧ Disjoint A B ∧ P ⊆ A ∧ Q ⊆ B ∧ C d G Finset.univ = M ∧
        C d G A + C d G P = M ∧ C d G B + C d G Q = M) ↔
      2 * (g (M / 2) + M % 2) ≤ k) := by
  dsimp only
  intro M k hM
  change L_lib_2592_aux.completion M k ↔ 2 * (L_lib_2592_aux.minCard (M/2) + M%2) ≤ k
  exact ⟨L_lib_2592_aux.completion_lower, L_lib_2592_aux.completion_upper hM⟩
