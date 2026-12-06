import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1944_aux

open Finset

section GraphCount

variable {A : Type} [DecidableEq A]

def indep (E : Finset (Finset A)) (I : Finset A) :=
  ∀ e ∈ E, ¬ e ⊆ I

noncomputable def indCount (S : Finset A) (E : Finset (Finset A)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (S.powerset.filter (indep E)).card

noncomputable def fail (S T : Finset A) := S.powerset.filter (fun C => T ⊆ C)

theorem fail_card {S T : Finset A} (hT : T ⊆ S) : (fail S T).card = 2^(S.card-T.card) := by
  rw [← card_sdiff_of_subset hT,← card_powerset]
  symm
  apply card_bij (fun C _ => C ∪ T)
  · intro C h
    have hC := mem_powerset.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset ((hC.trans sdiff_subset)) hT),subset_union_right⟩
  · intro C hC D hD he
    have hc := mem_powerset.mp hC
    have hd := mem_powerset.mp hD
    ext a
    have eq := congrArg (fun f : Finset A => a ∈ f) he
    simp only [mem_union] at eq
    by_cases ha : a ∈ T
    · exact ⟨fun h => ((mem_sdiff.mp (hc h)).2 ha).elim,fun h => ((mem_sdiff.mp (hd h)).2 ha).elim⟩
    · simpa [ha] using Iff.of_eq eq
  · intro D hD
    obtain ⟨hDS,hDT⟩ := mem_filter.mp hD
    exact ⟨D \ T,mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hDS) Subset.rfl),
      sdiff_union_of_subset hDT⟩

theorem ind_anti (S : Finset A) {F E : Finset (Finset A)} (h : F ⊆ E) :
    indCount S E ≤ indCount S F := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  apply card_le_card
  intro C hc
  obtain ⟨hm,hi⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨hm,fun a ha => hi a (h ha)⟩

theorem ind_strict (S : Finset A) {F E : Finset (Finset A)} (h : F ⊂ E)
    (hE : ∀ e ∈ E, e ⊆ S ∧ e.card = 2) :
    indCount S E < indCount S F := by
  letI : DecidablePred (indep E) := Classical.decPred _
  letI : DecidablePred (indep F) := Classical.decPred _
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun C hc => ?_,?_⟩
  · obtain ⟨hm,hi⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hm,fun a ha => hi a (h.1 ha)⟩
  · intro he
    have hp : ∃ e ∈ E, e ∉ F := by
      by_contra! hh
      exact (not_subset_of_ssubset h) hh
    obtain ⟨e,heE,heF⟩ := hp
    have hw : e ∈ S.powerset.filter (indep F) := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (hE e heE).1,fun c hc hs => ?_⟩
      exact heF ((eq_of_subset_of_card_le hs (by rw [(hE e heE).2,(hE c (h.1 hc)).2])) ▸ hc)
    rw [← he] at hw
    exact (mem_filter.mp hw).2 e heE Subset.rfl

theorem ind_empty (S : Finset A) : indCount S ∅ = 2^S.card := by
  letI : DecidablePred (indep (∅ : Finset (Finset A))) := Classical.decPred _
  unfold indCount
  rw [filter_true_of_mem]
  · exact card_powerset S
  · simp [indep]

theorem ind_bound (S : Finset A) (E : Finset (Finset A)) : indCount S E ≤ 2^S.card := by
  simpa [ind_empty] using ind_anti S (show ∅ ⊆ E by simp)

theorem low_edges (S : Finset A) (E : Finset (Finset A))
    (hE : ∀ e ∈ E, e ⊆ S ∧ e.card = 2) (he : E.card ≤ 2) : 2^S.card ≤ 2*indCount S E := by
  classical
  letI : DecidablePred (indep E) := Classical.decPred _
  letI : DecidablePred (fun I => ¬ indep E I) := Classical.decPred _
  by_cases he0 : E = ∅
  · subst E
    rw [ind_empty]
    omega
  have he' : E.Nonempty := nonempty_iff_ne_empty.mpr he0
  obtain ⟨e,heE⟩ := he'
  have hS : 2 ≤ S.card := (hE e heE).2 ▸ card_le_card (hE e heE).1
  have hcover : S.powerset.filter (fun I => ¬ indep E I) ⊆ E.biUnion (fail S) := by
    intro I hI
    obtain ⟨hm,hbad⟩ := mem_filter.mp hI
    have hh : ∃ a ∈ E, a ⊆ I := by by_contra! hn; exact hbad hn
    obtain ⟨a,ha,hi⟩ := hh
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hm,hi⟩⟩
  have hw : (S.powerset.filter (fun I => ¬ indep E I)).card ≤ 2 * 2^(S.card-2) := by
    refine (card_le_card hcover).trans (card_biUnion_le.trans ?_)
    calc
      (∑ a ∈ E, (fail S a).card) = ∑ _a ∈ E, 2^(S.card-2) := by
        apply sum_congr rfl
        intro a ha
        rw [fail_card (hE a ha).1,(hE a ha).2]
      _ = E.card * 2^(S.card-2) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ he
  have hsplit : indCount S E + (S.powerset.filter (fun I => ¬ indep E I)).card = 2^S.card := by
    rw [indCount,card_filter_add_card_filter_not,card_powerset]
  have hp : 2^S.card = 4 * 2^(S.card-2) := by
    conv_lhs => rw [show S.card = 2+(S.card-2) by omega,pow_add]
    rfl
  omega

theorem star_edges (S : Finset A) (E : Finset (Finset A)) (v : A)
    (hv : v ∈ S) (h : ∀ e ∈ E, v ∈ e) : 2^S.card ≤ 2*indCount S E := by
  classical
  letI : DecidablePred (indep E) := Classical.decPred _
  have hs : (S.erase v).powerset ⊆ S.powerset.filter (indep E) := by
    intro I hI
    have hi := mem_powerset.mp hI
    exact mem_filter.mpr ⟨mem_powerset.mpr (hi.trans (erase_subset ..)),fun e he hm =>
      notMem_erase v S (hi (hm (h e he)))⟩
  have hb := card_le_card hs
  change _ ≤ indCount S E at hb
  rw [card_powerset,card_erase_of_mem hv] at hb
  have hp : (2 : ℕ)^S.card = 2*2^(S.card-1) := by
    have h := card_pos.mpr ⟨v,hv⟩
    conv_lhs => rw [show S.card = 1+(S.card-1) by omega,pow_add]
    simp
  omega

theorem triple_identity (S a b c : Finset A) :
    indCount S {a,b,c} + (fail S a).card + (fail S b).card + (fail S c).card +
      (fail S (a ∪ b ∪ c)).card =
        2^S.card + (fail S (a ∪ b)).card + (fail S (a ∪ c)).card + (fail S (b ∪ c)).card := by
  classical
  let v (P : Prop) : ℕ := if P then 1 else 0
  have point (I : Finset A) :
      v (indep {a,b,c} I) + v (a ⊆ I) + v (b ⊆ I) + v (c ⊆ I) + v (a ∪ b ∪ c ⊆ I) =
       (1 : ℕ) + v (a ∪ b ⊆ I) + v (a ∪ c ⊆ I) + v (b ∪ c ⊆ I) := by
    by_cases ha : a ⊆ I <;> by_cases hb : b ⊆ I <;> by_cases hc : c ⊆ I <;>
      simp [v,indep,Finset.union_subset_iff,ha,hb,hc]
  have tally (T : Finset A) : (∑ I ∈ S.powerset, v (T ⊆ I)) = (fail S T).card := by
    calc
      _ = ∑ I ∈ S.powerset, if T ⊆ I then 1 else 0 := by
        apply sum_congr rfl
        intro I _
        by_cases hi : T ⊆ I <;> simp [v,hi]
      _ = _ := by rw [sum_boole]; rfl
  have hh := Finset.sum_congr rfl (fun I (_ : I ∈ S.powerset) => point I)
  simp only [sum_add_distrib,tally,sum_const,nsmul_eq_mul,mul_one,card_powerset] at hh
  simpa only [v,sum_boole,Nat.cast_id,indCount] using hh

theorem factor_pow {a b n : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    2^(n-a) = 2^(n-b)*2^(b-a) := by
  rw [← pow_add]
  congr 1
  omega

theorem three_score (S a b c : Finset A)
    (ha : a ⊆ S ∧ a.card=2) (hb : b ⊆ S ∧ b.card=2) (hc : c ⊆ S ∧ c.card=2) :
    let g := (a ∪ b ∪ c).card
    let l := 2^g + 2*(3*2^(g-2)+1)
    let r := 2*(2^g + 2^(g-(a∪b).card) + 2^(g-(a∪c).card) + 2^(g-(b∪c).card))
    (2^S.card ≤ 2*indCount S {a,b,c} ↔ l ≤ r) ∧
    (2^S.card = 2*indCount S {a,b,c} ↔ l = r) := by
  let U := a ∪ b ∪ c
  let g := U.card
  have hab : a ∪ b ⊆ U := subset_union_left
  have hac : a ∪ c ⊆ U := union_subset (subset_union_left.trans hab) subset_union_right
  have hbc : b ∪ c ⊆ U := union_subset (subset_union_right.trans hab) subset_union_right
  have hUS : U ⊆ S := union_subset (union_subset ha.1 hb.1) hc.1
  have g2 : 2 ≤ g := ha.2 ▸ card_le_card (subset_union_left.trans hab)
  let t := 2^(S.card-g)
  have hpos : 0 < t := by dsimp [t]; positivity
  have ht := triple_identity S a b c
  rw [fail_card ha.1,fail_card hb.1,fail_card hc.1,fail_card hUS,
    fail_card (hab.trans hUS),fail_card (hac.trans hUS),fail_card (hbc.trans hUS),ha.2,hb.2,hc.2] at ht
  change _ + 2^(S.card-2) + 2^(S.card-2) + 2^(S.card-2) + t = _ at ht
  have hg : S.card-g+g = S.card := by have := card_le_card hUS; omega
  have hp : 2^S.card = t*2^g := by rw [← pow_add,hg]
  let M := 3*2^(g-2)+1
  let R := 2^g + 2^(g-(a∪b).card) + 2^(g-(a∪c).card) + 2^(g-(b∪c).card)
  rw [factor_pow g2 (card_le_card hUS),factor_pow (card_le_card hab) (card_le_card hUS),
    factor_pow (card_le_card hac) (card_le_card hUS),
    factor_pow (card_le_card hbc) (card_le_card hUS),hp] at ht
  have hI : indCount S {a,b,c} + t*M = t*R := by
    dsimp [M,R]
    linear_combination ht
  have hI' : 2*indCount S {a,b,c} + t*(2*M) = t*(2*R) := by linear_combination 2*hI
  change (_ ↔ 2^g+2*M ≤ 2*R) ∧ (_ ↔ 2^g+2*M = 2*R)
  rw [hp]
  constructor
  · calc
      t*2^g ≤ 2*indCount S {a,b,c} ↔ t*(2^g+2*M) ≤ t*(2*R) := by rw [Nat.mul_add,← hI']; omega
      _ ↔ _ := Nat.mul_le_mul_left_iff hpos
  · calc
      t*2^g = 2*indCount S {a,b,c} ↔ t*(2^g+2*M) = t*(2*R) := by rw [Nat.mul_add,← hI']; omega
      _ ↔ _ := ⟨fun h => Nat.eq_of_mul_eq_mul_left hpos h,congrArg (t * ·)⟩

theorem pair_size {a b : Finset A} (ha : a.card=2) (hb : b.card=2) (hne : a ≠ b) :
    (Disjoint a b → (a ∪ b).card = 4) ∧ (¬Disjoint a b → (a ∪ b).card = 3) := by
  refine ⟨fun h => by simp [card_union_of_disjoint h,ha,hb],fun hd => ?_⟩
  have hn : 0 < (a ∩ b).card := by
    obtain ⟨w,ha,hb⟩ := not_disjoint_iff.mp hd
    exact card_pos.mpr ⟨w,mem_inter.mpr ⟨ha,hb⟩⟩
  have hl : (a ∩ b).card < 2 := by
    by_contra! hh
    have hA := eq_of_subset_of_card_le inter_subset_left (ha ▸ hh)
    have hB := eq_of_subset_of_card_le inter_subset_right (hb ▸ hh)
    exact hne (hA.symm.trans hB)
  have hg := card_union_add_card_inter a b
  omega

theorem third_of {E : Finset (Finset A)} {a b : Finset A} (h : 2 < E.card) :
    ∃ c ∈ E, c ≠ a ∧ c ≠ b := by
  by_contra! hn
  have hs : E ⊆ {a,b} := by
    intro x hx
    by_cases he : x = a
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hn x hx he)))
  have h' := card_le_card hs
  have h'' := card_insert_le a ({b} : Finset (Finset A))
  simp only [card_singleton] at h''
  omega

theorem two_in {E : Finset (Finset A)} (he : 2 < E.card) :
    ∃ a ∈ E, ∃ b ∈ E, a ≠ b := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < E.card)
  obtain ⟨b,hb,hne,_⟩ := third_of (a := a) (b := a) he
  exact ⟨a,ha,b,hb,Ne.symm hne⟩

theorem disj_cover {a b c : Finset A} (hd : Disjoint a b) (hac : ¬Disjoint a c) (hbc : ¬Disjoint b c)
    (hc : c.card=2) : c ⊆ a ∪ b := by
  obtain ⟨x,hx,hxc⟩ := not_disjoint_iff.mp hac
  obtain ⟨y,hy,hyc⟩ := not_disjoint_iff.mp hbc
  have hne : x ≠ y := fun h => disjoint_left.mp hd hx (h ▸ hy)
  have hsub : ({x,y} : Finset A) ⊆ c := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hxc
    · cases mem_singleton.mp hv; exact hyc
  have he := eq_of_subset_of_card_le hsub (by simp [hc,hne])
  rw [← he]
  exact insert_subset_iff.mpr ⟨mem_union_left _ hx,singleton_subset_iff.mpr (mem_union_right _ hy)⟩

theorem bad_pair_triple (S a b c : Finset A)
    (ha : a ⊆ S ∧ a.card=2) (hb : b ⊆ S ∧ b.card=2) (hc : c ⊆ S ∧ c.card=2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hD : Disjoint a b) :
    if Disjoint a c ∨ Disjoint b c then ¬ 2^S.card ≤ 2*indCount S {a,b,c}
    else 2^S.card = 2*indCount S {a,b,c} ∧ (a ∪ b ∪ c).card = 4 := by
  classical
  have h₁ := (pair_size ha.2 hb.2 hab).1 hD
  have h₂ := pair_size ha.2 hc.2 hac
  have h₃ := pair_size hb.2 hc.2 hbc
  have hs := three_score S a b c ha hb hc
  dsimp only at hs
  by_cases ha' : Disjoint a c <;> by_cases hb' : Disjoint b c
  · have hG : (a∪b∪c).card = 6 := by rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ha',hb'⟩),h₁,hc.2]
    simp only [if_pos (Or.inl ha')]
    rw [hs.1]
    rw [h₁,h₂.1 ha',h₃.1 hb',hG]
    decide
  · have hG : (a∪b∪c).card = 5 := by
      rw [union_assoc,card_union_of_disjoint (disjoint_union_right.mpr ⟨hD,ha'⟩),ha.2,h₃.2 hb']
    simp only [if_pos (Or.inl ha')]
    rw [hs.1]
    rw [h₁,h₂.1 ha',h₃.2 hb',hG]
    decide
  · have hG : (a∪b∪c).card = 5 := by
      rw [union_assoc,union_left_comm,
        card_union_of_disjoint (disjoint_union_right.mpr ⟨hD.symm,hb'⟩),hb.2,h₂.2 ha']
    simp only [if_pos (Or.inr hb')]
    rw [hs.1]
    rw [h₁,h₂.2 ha',h₃.1 hb',hG]
    decide
  · have hG : (a∪b∪c).card = 4 := by rw [union_eq_left.mpr (disj_cover hD ha' hb' hc.2),h₁]
    have he : 2^S.card = 2*indCount S {a,b,c} := by
      rw [hs.2]
      rw [h₁,h₂.2 ha',h₃.2 hb',hG] <;> decide
    simpa [ha',hb',he] using hG

theorem tri_no_disj {a b c : Finset A} (ha : a.card=2) (hb : b.card=2) (hc : c.card=2)
    (hab : a ≠ b) (hD : ¬ Disjoint a b) (hac : ¬ Disjoint a c) (hbc : ¬ Disjoint b c)
    {x : A} (hx : x ∈ a ∩ b) (hxc : x ∉ c) :
    c ⊆ a ∪ b := by
  have hI : a ∩ b = {x} := by
    have hg := card_union_add_card_inter a b
    rw [(pair_size ha hb hab).2 hD,ha,hb] at hg
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by simp; omega)).symm
  obtain ⟨u,hu,huc⟩ := not_disjoint_iff.mp hac
  obtain ⟨v,hv,hvc⟩ := not_disjoint_iff.mp hbc
  have hne : u ≠ v := by
    intro h
    subst v
    have he : u ∈ ({x} : Finset A) := hI ▸ mem_inter.mpr ⟨hu,hv⟩
    exact hxc (mem_singleton.mp he ▸ huc)
  have hsub : ({u,v} : Finset A) ⊆ c := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact huc
    · exact mem_singleton.mp hy ▸ hvc
  rw [← eq_of_subset_of_card_le hsub (by simp [hc,hne])]
  exact insert_subset_iff.mpr ⟨mem_union_left _ hu,singleton_subset_iff.mpr (mem_union_right _ hv)⟩

def support (E : Finset (Finset A)) := E.biUnion id

def sparse (S : Finset A) (E : Finset (Finset A)) :=
  E.card ≤ 2 ∨ (∃ v ∈ S, ∀ e ∈ E, v ∈ e) ∨ (E.card=3 ∧ (support E).card ≤ 4)

theorem three_distinct {a b c : Finset A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a,b,c} : Finset (Finset A)).card = 3 := by
  simp [hab,hac,hbc,card_insert_of_notMem]

theorem supporter (a b c : Finset A) : support {a,b,c} = a ∪ b ∪ c := by
  ext x
  simp [support,mem_biUnion,or_assoc]

theorem sparse_test (S : Finset A) (E : Finset (Finset A))
    (hE : ∀ e ∈ E, e ⊆ S ∧ e.card = 2) :
    2^S.card ≤ 2*indCount S E ↔ sparse S E := by
  classical
  have force_eq {F : Finset (Finset A)} (hf : F ⊆ E)
      (ht : 2^S.card ≤ 2*indCount S E) (hu : 2^S.card = 2*indCount S F) : F = E := by
    by_contra he
    have := ind_strict S (Finset.ssubset_iff_subset_ne.mpr ⟨hf,he⟩) hE
    omega
  constructor
  · intro hh
    by_cases he : E.card ≤ 2
    · exact Or.inl he
    have he' : 2 < E.card := by omega
    by_cases hD : ∃ a ∈ E, ∃ b ∈ E, Disjoint a b
    · obtain ⟨a,ha,b,hb,hD⟩ := hD
      have hab : a ≠ b := fun hp => by
        subst b
        have hu := disjoint_self.mp hD
        simpa [hu] using (hE a ha).2
      obtain ⟨c,hc,hca,hcb⟩ := third_of (a := a) (b := b) he'
      have hf : ({a,b,c} : Finset (Finset A)) ⊆ E :=
        insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨hb,singleton_subset_iff.mpr hc⟩⟩
      have hn := bad_pair_triple S a b c (hE a ha) (hE b hb) (hE c hc) hab (Ne.symm hca) (Ne.symm hcb) hD
      split at hn
      · have := ind_anti S hf
        omega
      · have heq := force_eq hf hh hn.1
        right; right
        rw [← heq,supporter,hn.2,three_distinct hab (Ne.symm hca) (Ne.symm hcb)]
        decide
    · have hx (a : Finset A) (ha : a ∈ E) (b : Finset A) (hb : b ∈ E) : ¬ Disjoint a b :=
        fun hh => hD ⟨a,ha,b,hb,hh⟩
      obtain ⟨a,ha,b,hb,hab⟩ := two_in he'
      obtain ⟨x,hxa,hxb⟩ := not_disjoint_iff.mp (hx a ha b hb)
      by_cases hstar : ∀ e ∈ E, x ∈ e
      · exact Or.inr (Or.inl ⟨x,(hE a ha).1 hxa,hstar⟩)
      · push_neg at hstar
        obtain ⟨c,hc,hxc⟩ := hstar
        have hac : a ≠ c := fun hh => hxc (hh ▸ hxa)
        have hbc : b ≠ c := fun hh => hxc (hh ▸ hxb)
        have hc' := tri_no_disj (hE a ha).2 (hE b hb).2 (hE c hc).2 hab
          (hx a ha b hb) (hx a ha c hc) (hx b hb c hc) (mem_inter.mpr ⟨hxa,hxb⟩) hxc
        have h₁ := (pair_size (hE a ha).2 (hE b hb).2 hab).2 (hx a ha b hb)
        have h₂ := (pair_size (hE a ha).2 (hE c hc).2 hac).2 (hx a ha c hc)
        have h₃ := (pair_size (hE b hb).2 (hE c hc).2 hbc).2 (hx b hb c hc)
        have hG : (a∪b∪c).card=3 := by rw [union_eq_left.mpr hc',h₁]
        have hu := (three_score S a b c (hE a ha) (hE b hb) (hE c hc)).2
        have heq : 2^S.card = 2*indCount S {a,b,c} := hu.mpr (by rw [hG,h₁,h₂,h₃] <;> decide)
        have hf : ({a,b,c} : Finset (Finset A)) ⊆ E :=
          insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨hb,singleton_subset_iff.mpr hc⟩⟩
        have heq' := force_eq hf hh heq
        right; right
        rw [← heq',supporter,hG,three_distinct hab hac hbc]
        decide
  · rintro (h | ⟨x,hx,hs⟩ | ⟨h,hSup⟩)
    · exact low_edges S E hE h
    · exact star_edges S E x hx hs
    by_cases hD : ∃ a ∈ E, ∃ b ∈ E, Disjoint a b
    · obtain ⟨a,ha,b,hb,hD⟩ := hD
      have hab : a ≠ b := fun h' => by subst b; have hu := disjoint_self.mp hD; simpa [hu] using (hE a ha).2
      obtain ⟨c,hc,hca,hcb⟩ := third_of (a := a) (b := b) (by omega : 2 < E.card)
      have hf : ({a,b,c} : Finset (Finset A)) ⊆ E :=
        insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨hb,singleton_subset_iff.mpr hc⟩⟩
      have heq := eq_of_subset_of_card_le hf (by rw [h,three_distinct hab (Ne.symm hca) (Ne.symm hcb)])
      have hG : (a∪b∪c).card ≤ 4 := by rwa [← heq,supporter] at hSup
      have hcover : c ⊆ a∪b := by
        have hg := card_union_of_disjoint hD
        rw [(hE a ha).2,(hE b hb).2] at hg
        exact (eq_of_subset_of_card_le subset_union_left (by omega : (a∪b∪c).card ≤ (a∪b).card)).symm ▸
          (subset_union_right : c ⊆ a∪b∪c)
      have forb : ¬Disjoint a c ∧ ¬Disjoint b c := by
        constructor
        · intro hh
          have hs : c ⊆ b := fun x hx => (mem_union.mp (hcover hx)).resolve_left
            (fun h' => disjoint_left.mp hh h' hx)
          exact hcb (eq_of_subset_of_card_le hs (by rw [(hE c hc).2,(hE b hb).2]))
        · intro hh
          have hs : c ⊆ a := fun x hx => (mem_union.mp (hcover hx)).resolve_right
            (fun h' => disjoint_left.mp hh h' hx)
          exact hca (eq_of_subset_of_card_le hs (by rw [(hE c hc).2,(hE a ha).2]))
      have hr := bad_pair_triple S a b c (hE a ha) (hE b hb) (hE c hc) hab (Ne.symm hca) (Ne.symm hcb) hD
      rw [← heq]
      exact (by simpa [forb.1,forb.2] using hr : 2^S.card = 2*indCount S {a,b,c} ∧ _).1.le
    · have hx (a : Finset A) (ha : a ∈ E) (b : Finset A) (hb : b ∈ E) : ¬ Disjoint a b :=
        fun hh => hD ⟨a,ha,b,hb,hh⟩
      obtain ⟨a,ha,b,hb,hab⟩ := two_in (by omega : 2 < E.card)
      obtain ⟨c,hc,hca,hcb⟩ := third_of (a := a) (b := b) (by omega : 2 < E.card)
      have hac := Ne.symm hca
      have hbc := Ne.symm hcb
      have hf : ({a,b,c} : Finset (Finset A)) ⊆ E :=
        insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨hb,singleton_subset_iff.mpr hc⟩⟩
      have heq := eq_of_subset_of_card_le hf (by rw [h,three_distinct hab hac hbc])
      have h₁ := (pair_size (hE a ha).2 (hE b hb).2 hab).2 (hx a ha b hb)
      have h₂ := (pair_size (hE a ha).2 (hE c hc).2 hac).2 (hx a ha c hc)
      have h₃ := (pair_size (hE b hb).2 (hE c hc).2 hbc).2 (hx b hb c hc)
      have hg : 3 ≤ (a∪b∪c).card := h₁ ▸ card_le_card subset_union_left
      have hg' : (a∪b∪c).card ≤ 4 := by rwa [← heq,supporter] at hSup
      rw [← heq,(three_score S a b c (hE a ha) (hE b hb) (hE c hc)).1]
      have hh : (a∪b∪c).card=3 ∨ (a∪b∪c).card=4 := by omega
      rcases hh with hh | hh <;> rw [h₁,h₂,h₃,hh] <;> decide

end GraphCount

section Ideals

variable {A : Type} [LinearOrder A] (R : A → A → Prop)

def adj (a b : A) := a ≠ b ∧ (R a b ∨ R b a)

noncomputable def orderedEdges (S : Finset A) : Finset (A × A) :=
  letI : DecidablePred (fun e : A × A => e.1 < e.2 ∧ adj R e.1 e.2) := Classical.decPred _
  (S.product S).filter (fun e => e.1 < e.2 ∧ adj R e.1 e.2)

def asPair (e : A × A) : Finset A := {e.1,e.2}

noncomputable def edgeSets (S : Finset A) : Finset (Finset A) := (orderedEdges R S).image asPair

theorem edge_mem (S : Finset A) (e : A × A) :
    e ∈ orderedEdges R S ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 ∧ adj R e.1 e.2 := by
  classical
  simp [orderedEdges,and_assoc]

theorem edge_inj (S : Finset A) : Set.InjOn asPair (orderedEdges R S : Set (A × A)) := by
  intro x hx y hy he
  have hl := (edge_mem R S x |>.mp hx).2.2.1
  have hr := (edge_mem R S y |>.mp hy).2.2.1
  have hx1 : x.1 = y.1 ∨ x.1 = y.2 := by
    have hh : x.1 ∈ asPair y := he ▸ (by simp [asPair] : x.1 ∈ asPair x)
    simpa [asPair] using hh
  have hx2 : x.2 = y.1 ∨ x.2 = y.2 := by
    have hh : x.2 ∈ asPair y := he ▸ (by simp [asPair] : x.2 ∈ asPair x)
    simpa [asPair] using hh
  rcases hx1 with h | h <;> rcases hx2 with k | k
  · rw [h,k] at hl
    exact (lt_irrefl _ hl).elim
  · exact Prod.ext h k
  · rw [h,k] at hl
    exact (lt_asymm hl hr).elim
  · rw [h,k] at hl
    exact (lt_irrefl _ hl).elim

theorem raw_card (S : Finset A) : (edgeSets R S).card = (orderedEdges R S).card :=
  card_image_of_injOn (edge_inj R S)

theorem edges_shape (S : Finset A) (e : Finset A) (he : e ∈ edgeSets R S) : e ⊆ S ∧ e.card = 2 := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp he
  obtain ⟨ha,hb,hlt,_⟩ := (edge_mem R S (a,b)).mp hab
  exact ⟨insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩,by simp [asPair,hlt.ne]⟩

noncomputable def rawSupport (S : Finset A) :=
  (orderedEdges R S).image Prod.fst ∪ (orderedEdges R S).image Prod.snd

def rawSparse (S : Finset A) :=
  let es := orderedEdges R S
  es.card ≤ 2 ∨ (∃ c ∈ S, ∀ e ∈ es, e.1 = c ∨ e.2 = c) ∨
    (es.card = 3 ∧ (rawSupport R S).card ≤ 4)

theorem support_raw (S : Finset A) :
    support (edgeSets R S) = (orderedEdges R S).image Prod.fst ∪ (orderedEdges R S).image Prod.snd := by
  ext v
  constructor
  · intro hv
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    change v ∈ asPair p at hv
    have hh : v = p.1 ∨ v = p.2 := by simpa [asPair] using hv
    rcases hh with rfl | rfl
    · exact mem_union_left _ (mem_image.mpr ⟨p,hp,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p,hp,rfl⟩)
  · intro hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨_,mem_image.mpr ⟨p,hp,rfl⟩,by simp [asPair,id]⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨_,mem_image.mpr ⟨p,hp,rfl⟩,by simp [asPair,id]⟩

theorem raw_sparse_eq (S : Finset A) : sparse S (edgeSets R S) ↔ rawSparse R S := by
  unfold sparse rawSparse rawSupport
  rw [raw_card,support_raw]
  apply or_congr Iff.rfl (or_congr ?_ Iff.rfl)
  refine ⟨fun ⟨x,hx,h⟩ => ⟨x,hx,?_⟩,fun ⟨x,hx,h⟩ => ⟨x,hx,?_⟩⟩
  · intro e he
    have hh := h (asPair e) (mem_image.mpr ⟨e,he,rfl⟩)
    simpa [asPair,eq_comm] using hh
  · intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    simpa [asPair,eq_comm] using h p hp

def PairFree (I : Finset A) := ∀ x ∈ I, ∀ y ∈ I, R x y → x = y

theorem independent_iff {S I : Finset A} (hI : I ⊆ S) :
    indep (edgeSets R S) I ↔ PairFree R I := by
  constructor
  · intro hd x hx y hy hr
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · have he : (x,y) ∈ orderedEdges R S := (edge_mem R S _).mpr ⟨hI hx,hI hy,hl,hn,Or.inl hr⟩
      exact hd _ (mem_image.mpr ⟨(x,y),he,rfl⟩) (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩)
    · have he : (y,x) ∈ orderedEdges R S := (edge_mem R S _).mpr ⟨hI hy,hI hx,hl,Ne.symm hn,Or.inr hr⟩
      exact hd _ (mem_image.mpr ⟨(y,x),he,rfl⟩) (insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hx⟩)
  · intro hp e he he'
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp he
    have hh := (edge_mem R S _ |>.mp hxy).2.2.2
    have hx : x ∈ I := he' (by simp [asPair])
    have hy : y ∈ I := he' (by simp [asPair])
    rcases hh.2 with h | h
    · exact hh.1 (hp x hx y hy h)
    · exact hh.1 (hp y hy x hx h).symm

def Down (S I : Finset A) := ∀ x ∈ I, ∀ y ∈ S, R y x → y ∈ I

noncomputable def ideals (S : Finset A) : Finset (Finset A) :=
  letI : DecidablePred (Down R S) := Classical.decPred _
  S.powerset.filter (Down R S)

theorem ideal_mem {S I : Finset A} :
    I ∈ ideals R S ↔ I ⊆ S ∧ Down R S I := by
  classical
  simp [ideals]

noncomputable def peaks (I : Finset A) : Finset A :=
  letI : DecidablePred (fun x => ∀ y ∈ I, R x y → y = x) := Classical.decPred _
  I.filter (fun x => ∀ y ∈ I, R x y → y = x)

theorem peaks_mem {I : Finset A} {x : A} : x ∈ peaks R I ↔ x ∈ I ∧ ∀ y ∈ I, R x y → y = x := by
  classical
  simp [peaks]

noncomputable def hull (S C : Finset A) : Finset A :=
  letI : DecidablePred (fun y => ∃ x ∈ C, R y x) := Classical.decPred _
  S.filter (fun y => ∃ x ∈ C, R y x)

theorem hull_mem {S C : Finset A} {x : A} : x ∈ hull R S C ↔ x ∈ S ∧ ∃ y ∈ C, R x y := by
  classical
  simp [hull]

variable (rr : ∀ a, R a a) (rt : ∀ a b c, R a b → R b c → R a c)
  (ra : ∀ a b, R a b → R b a → a = b)

include rr rt ra in
theorem has_peak (I : Finset A) (a : A) (ha : a ∈ I) :
    ∃ b ∈ peaks R I, R a b := by
  letI : Preorder A :=
    { le := R
      lt := fun x y => R x y ∧ ¬ R y x
      le_refl := rr
      le_trans := rt
      lt_iff_le_not_ge := fun _ _ => Iff.rfl }
  obtain ⟨b,hab,hb,hmax⟩ := I.exists_le_maximal ha
  exact ⟨b,(peaks_mem R).mpr ⟨hb,fun c hc hbc => ra c b (hmax hc hbc) hbc⟩,hab⟩

include rr rt ra in
theorem hull_peaks {S I : Finset A} (hI : I ∈ ideals R S) :
    hull R S (peaks R I) = I := by
  ext a
  rw [hull_mem]
  obtain ⟨hsub,hdown⟩ := (ideal_mem R).mp hI
  constructor
  · rintro ⟨ha,b,hb,hab⟩
    exact hdown b ((peaks_mem R).mp hb).1 a ha hab
  · intro ha
    exact ⟨hsub ha,has_peak R rr rt ra I a ha⟩

include rt in
theorem hull_ideal {S C : Finset A} : hull R S C ∈ ideals R S := by
  refine (ideal_mem R).mpr ⟨fun x hx => ((hull_mem R).mp hx).1,?_⟩
  intro x hx y hy hyr
  obtain ⟨_,a,ha,hxa⟩ := (hull_mem R).mp hx
  exact (hull_mem R).mpr ⟨hy,a,ha,rt y x a hyr hxa⟩

include rr rt ra in
theorem peaks_hull {S C : Finset A} (hsub : C ⊆ S) (hc : PairFree R C) :
    peaks R (hull R S C) = C := by
  ext a
  constructor
  · intro ha
    obtain ⟨hha,hmax⟩ := (peaks_mem R).mp ha
    obtain ⟨_,b,hb,hab⟩ := (hull_mem R).mp hha
    have hb' : b ∈ hull R S C := (hull_mem R).mpr ⟨hsub hb,b,hb,rr b⟩
    exact (hmax b hb' hab) ▸ hb
  · intro ha
    refine (peaks_mem R).mpr ⟨(hull_mem R).mpr ⟨hsub ha,a,ha,rr a⟩,?_⟩
    intro b hb hab
    obtain ⟨_,c,hc',hbc⟩ := (hull_mem R).mp hb
    have hca := hc a ha c hc' (rt a b c hab hbc)
    exact ra b a (hca.symm ▸ hbc) hab

include rr rt ra in
theorem ideal_count (S : Finset A) : (ideals R S).card = indCount S (edgeSets R S) := by
  classical
  apply card_bij (fun I _ => peaks R I)
  · intro I hi
    have hs : peaks R I ⊆ S := fun a ha => ((ideal_mem R).mp hi).1 ((peaks_mem R).mp ha).1
    refine mem_filter.mpr ⟨mem_powerset.mpr hs,(independent_iff R hs).mpr ?_⟩
    intro a ha b hb hab
    exact (((peaks_mem R).mp ha).2 b ((peaks_mem R).mp hb).1 hab).symm
  · intro I hi J hj he
    exact (hull_peaks R rr rt ra hi).symm.trans ((congrArg (hull R S) he).trans (hull_peaks R rr rt ra hj))
  · intro C hc
    obtain ⟨hs,hi⟩ := mem_filter.mp hc
    have hs' := mem_powerset.mp hs
    exact ⟨hull R S C,hull_ideal R rt,peaks_hull R rr rt ra hs' ((independent_iff R hs').mp hi)⟩

include rr rt ra in
theorem ideal_full (S : Finset A) :
    (ideals R S).card = 2^S.card ↔ (orderedEdges R S).card = 0 := by
  rw [ideal_count R rr rt ra,← raw_card]
  by_cases he : edgeSets R S = ∅
  · simp [he,ind_empty]
  · have hh : (∅ : Finset (Finset A)) ⊂ edgeSets R S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _,Ne.symm he⟩
    have hn := ind_strict S hh (edges_shape R S)
    rw [ind_empty] at hn
    simp [he,ne_of_lt hn]

include rr rt ra in
theorem ideal_half (S : Finset A) :
    2^S.card ≤ 2*(ideals R S).card ↔ rawSparse R S := by
  rw [ideal_count R rr rt ra,sparse_test S _ (edges_shape R S),raw_sparse_eq]

end Ideals

section Cells

variable {A : Type} [Fintype A] [LinearOrder A]
variable (R : A → A → Prop) (x y : A)

def GD (I : Finset A) := ∀ v ∈ I, ∀ t, R t v → t ∈ I

noncomputable def cell (a b : Bool) : Finset (Finset A) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (Finset A)).filter (fun I =>
    GD R I ∧ (x ∈ I ↔ a = true) ∧ (y ∈ I ↔ b = true))

theorem cell_mem {a b : Bool} {I : Finset A} :
    I ∈ cell R x y a b ↔ GD R I ∧ (x ∈ I ↔ a = true) ∧ (y ∈ I ↔ b = true) := by
  classical
  simp [cell]

abbrev dual := fun a b => R b a

noncomputable def dn : Finset A :=
  letI : DecidablePred (fun v => R v x) := Classical.decPred _
  Finset.univ.filter (fun v => R v x)

noncomputable def up : Finset A := dn (dual R) y

noncomputable def lo : Finset A := (dn R x).erase x
noncomputable def hi : Finset A := (up R y).erase y

theorem dn_mem {v : A} : v ∈ dn R x ↔ R v x := by
  classical
  simp [dn]
theorem up_mem {v : A} : v ∈ up R y ↔ R y v := dn_mem (dual R) y
theorem lo_mem {v : A} : v ∈ lo R x ↔ v ≠ x ∧ R v x := by simp [lo,dn_mem]
theorem hi_mem {v : A} : v ∈ hi R y ↔ v ≠ y ∧ R y v := by simp [hi,up_mem]

noncomputable def fringe : Finset A := univ \ (dn R x ∪ up R y)

theorem fringe_mem {z : A} : z ∈ fringe R x y ↔ ¬ R z x ∧ ¬ R y z := by
  simp [fringe,dn_mem,up_mem,not_or]

def Safe := ∀ z ∈ fringe R x y, ∀ v ∈ up R y, ¬ R z v

theorem fringe_dual : fringe (dual R) y x = fringe R x y := by
  ext z
  simp [fringe_mem,dual,and_comm]

theorem complement_inv (I : Finset A) : univ \ (univ \ I) = I := by ext z; simp

theorem complement_down (I : Finset A) : GD R I ↔ GD (dual R) (univ \ I) := by
  have hd (r : A → A → Prop) (J : Finset A) : GD r J → GD (dual r) (univ \ J) := by
    intro h v hv t htv
    refine mem_sdiff.mpr ⟨mem_univ _,fun ht => ?_⟩
    exact (mem_sdiff.mp hv).2 (h t ht v htv)
  exact ⟨hd R I,fun h => by simpa only [complement_inv] using hd (dual R) _ h⟩

theorem dual_cell (a b : Bool) :
    (cell (dual R) y x (!b) (!a)).card = (cell R x y a b).card := by
  symm
  have mem (I : Finset A) (hI : I ∈ cell R x y a b) :
      Finset.univ \ I ∈ cell (dual R) y x (!b) (!a) := by
    obtain ⟨hi,hx,hy⟩ := (cell_mem R x y).mp hI
    refine (cell_mem (dual R) y x).mpr ⟨(complement_down R I).mp hi,?_,?_⟩
    · cases b <;> simp_all
    · cases a <;> simp_all
  apply card_bij (fun I _ => univ \ I) mem
  · intro I _ J _ he
    exact (complement_inv I).symm.trans ((congrArg (fun K => univ \ K) he).trans (complement_inv J))
  · intro J hJ
    have hj : univ \ J ∈ cell R x y a b := by
      obtain ⟨hC,hy,hx⟩ := (cell_mem (dual R) y x).mp hJ
      refine (cell_mem R x y).mpr ⟨(complement_down R _).mpr (by simpa only [complement_inv] using hC),?_,?_⟩
      · cases a <;> simp_all
      · cases b <;> simp_all
    exact ⟨_,hj,complement_inv J⟩

variable (rr : ∀ a, R a a) (rt : ∀ a b c, R a b → R b c → R a c)
  (ra : ∀ a b, R a b → R b a → a = b) (hxy : ¬ R y x)

include rr rt hxy in
theorem dn_witness : dn R x ∈ cell R x y true false := by
  refine (cell_mem R x y).mpr ⟨?_,by simp [dn_mem,rr],by simp [dn_mem,hxy]⟩
  intro v hv t h
  exact (dn_mem R x).mpr (rt t v x h ((dn_mem R x).mp hv))

include rr rt hxy in
theorem witness_pos : 0 < (cell R x y true false).card := card_pos.mpr ⟨_,dn_witness R x y rr rt hxy⟩

include rt hxy in
theorem shore_disjoint : Disjoint (dn R x) (up R y) :=
  disjoint_left.mpr (by intro v ha hb; exact hxy (rt y v x ((up_mem R y).mp hb) ((dn_mem R x).mp ha)))

noncomputable def enc (I : Finset A) : Finset A × Finset A := (I \ up R y,I ∩ hi R y)

noncomputable def store : Finset (Finset A × Finset A) :=
  (cell R x y true false).product (ideals R (hi R y))

include rr rt hxy in
theorem enc_ok {I : Finset A} (hI : I ∈ cell R x y true true) : enc R y I ∈ store R x y := by
  obtain ⟨h,hx,hy⟩ := (cell_mem R x y).mp hI
  apply mem_product.mpr
  constructor
  · refine (cell_mem R x y).mpr ⟨?_,?_ ,?_⟩
    · intro v hv t htv
      obtain ⟨hvI,hvu⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨h v hvI t htv,fun h' => hvu ((up_mem R y).mpr (rt y t v ((up_mem R y).mp h') htv))⟩
    · simp [enc,hx,up_mem,hxy]
    · simp [enc,up_mem,rr]
  · refine (ideal_mem R).mpr ⟨inter_subset_right,?_⟩
    intro v hv t ht htv
    exact mem_inter.mpr ⟨h v (mem_inter.mp hv).1 t htv,ht⟩

theorem enc_one : Set.InjOn (enc R y) (cell R x y true true : Set (Finset A)) := by
  intro I hI J hJ he
  have hd := congrArg Prod.fst he
  have hu := congrArg Prod.snd he
  ext v
  by_cases hv : v = y
  · subst v
    exact ((cell_mem R x y).mp hI).2.2.trans ((cell_mem R x y).mp hJ).2.2.symm
  by_cases h : v ∈ up R y
  · have hm : v ∈ hi R y := mem_erase.mpr ⟨hv,h⟩
    have heq := congrArg (fun t : Finset A => v ∈ t) hu
    simpa [enc,hm] using Iff.of_eq heq
  · have heq := congrArg (fun t : Finset A => v ∈ t) hd
    simpa [enc,h] using Iff.of_eq heq

include rr rt ra in
theorem fill_cell (hs : Safe R x y) {J K : Finset A}
    (hj : J ∈ cell R x y true false) (hk : K ∈ ideals R (hi R y)) :
    ∃ I ∈ cell R x y true true, enc R y I = (J,K) := by
  let I := J ∪ insert y K
  obtain ⟨hJ,hx,hy⟩ := (cell_mem R x y).mp hj
  have hsub := ((ideal_mem R).mp hk).1
  have ht (t : A) (htJ : t ∈ J) : t ∉ up R y := fun h =>
    Bool.false_ne_true (hy.mp (hJ t htJ y ((up_mem R y).mp h)))
  have hiu : insert y K ⊆ up R y := insert_subset_iff.mpr
    ⟨(up_mem R y).mpr (rr y),hsub.trans (erase_subset ..)⟩
  refine ⟨I,(cell_mem R x y).mpr ⟨?_,by simp [I,hx],by simp [I]⟩,?_⟩
  · intro v hv t h
    rcases mem_union.mp hv with hvJ | hvK
    · exact mem_union_left _ (hJ v hvJ t h)
    · by_cases htu : t ∈ up R y
      · apply mem_union_right
        rcases mem_insert.mp hvK with he | hvK
        · exact mem_insert.mpr (Or.inl (ra t y (by rwa [he] at h) ((up_mem R y).mp htu)))
        by_cases he : t = y
        · exact mem_insert.mpr (Or.inl he)
        · exact mem_insert_of_mem (((ideal_mem R).mp hk).2 v hvK t (mem_erase.mpr ⟨he,htu⟩) h)
      · by_cases htd : t ∈ dn R x
        · exact mem_union_left _ (hJ x (hx.mpr rfl) t ((dn_mem R x).mp htd))
        · have hf : t ∈ fringe R x y := mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_union.mp hh).elim htd htu⟩
          exact (hs t hf v (hiu hvK) h).elim
  · apply Prod.ext
    · change I \ up R y = J
      ext t
      constructor
      · intro hm
        rcases mem_union.mp (mem_sdiff.mp hm).1 with h | h
        · exact h
        · exact ((mem_sdiff.mp hm).2 (hiu h)).elim
      · intro hm
        exact mem_sdiff.mpr ⟨mem_union_left _ hm,ht t hm⟩
    · change I ∩ hi R y = K
      ext t
      constructor
      · intro hm
        obtain ⟨hm,htt⟩ := mem_inter.mp hm
        rcases mem_union.mp hm with h | h
        · exact (ht t h (mem_of_mem_erase htt)).elim
        · exact (mem_insert.mp h).resolve_left (mem_erase.mp htt).1
      · intro hm
        exact mem_inter.mpr ⟨mem_union_right _ (mem_insert_of_mem hm),hsub hm⟩

include rr rt hxy in
theorem upper_bound :
    (cell R x y true true).card ≤ (cell R x y true false).card*(ideals R (hi R y)).card := by
  rw [← card_product]
  exact card_le_card_of_injOn (enc R y) (fun _ h => enc_ok R x y rr rt hxy h) (enc_one R x y)

include rr rt ra hxy in
theorem upper_sat :
    (cell R x y true true).card = (cell R x y true false).card*(ideals R (hi R y)).card ↔ Safe R x y := by
  rw [← card_product]
  change (cell R x y true true).card = (store R x y).card ↔ _
  constructor
  · intro he t ht v hv htv
    have hstore : (cell R x y true true).image (enc R y) = store R x y := by
      apply eq_of_subset_of_card_le
      · intro p hp
        obtain ⟨I,hI,rfl⟩ := mem_image.mp hp
        exact enc_ok R x y rr rt hxy hI
      · rw [card_image_of_injOn (enc_one R x y),he]
    have H : (dn R x,hi R y) ∈ store R x y := by
      exact mem_product.mpr ⟨dn_witness R x y rr rt hxy,(ideal_mem R).mpr ⟨Subset.rfl,fun _ _ _ h _ => h⟩⟩
    rw [← hstore] at H
    obtain ⟨I,hI,hiI⟩ := mem_image.mp H
    have vI : v ∈ I := by
      by_cases h : v = y
      · subst v
        exact ((cell_mem R x y).mp hI).2.2.mpr rfl
      · have h' : v ∈ hi R y := mem_erase.mpr ⟨h,hv⟩
        have he : I ∩ hi R y = hi R y := congrArg Prod.snd hiI
        rw [← he] at h'
        exact (mem_inter.mp h').1
    have tI := ((cell_mem R x y).mp hI).1 v vI t htv
    have hf := (fringe_mem R x y).mp ht
    have h' : t ∈ I \ up R y := mem_sdiff.mpr ⟨tI,fun ht' => hf.2 ((up_mem R y).mp ht')⟩
    have heq : I \ up R y = dn R x := congrArg Prod.fst hiI
    rw [heq] at h'
    exact hf.1 ((dn_mem R x).mp h')
  · intro hs
    apply card_bij (fun I _ => enc R y I)
    · intro I hI
      exact enc_ok R x y rr rt hxy hI
    · intro I hi J hj hIJ
      exact enc_one R x y hi hj hIJ
    · rintro ⟨J,K⟩ h
      obtain ⟨I,hI,he⟩ := fill_cell R x y rr rt ra hs (mem_product.mp h).1 (mem_product.mp h).2
      exact ⟨I,hI,he⟩

include rr rt ra in
theorem ideal_dual (S : Finset A) :
    (ideals (dual R) S).card = (ideals R S).card := by
  have he : orderedEdges (dual R) S = orderedEdges R S := by
    ext e
    rw [edge_mem,edge_mem]
    simp [adj,dual,or_comm]
  rw [ideal_count (dual R) rr (fun a b c h h' => rt c b a h' h) (fun a b h h' => ra a b h' h),
    ideal_count R rr rt ra,edgeSets,edgeSets,he]

include rr rt ra hxy in
theorem lower_bound :
    (cell R x y false false).card ≤ (cell R x y true false).card*(ideals R (lo R x)).card := by
  have hu := upper_bound (dual R) y x rr (fun a b c h h' => rt c b a h' h) hxy
  rw [show (cell (dual R) y x true true).card = (cell R x y false false).card from dual_cell R x y false false,
    show (cell (dual R) y x true false).card = (cell R x y true false).card from dual_cell R x y true false] at hu
  change _ ≤ _ * (ideals (dual R) (lo R x)).card at hu
  rwa [ideal_dual R rr rt ra] at hu

include rr rt ra hxy in
theorem lower_sat :
    (cell R x y false false).card = (cell R x y true false).card*(ideals R (lo R x)).card ↔ Safe (dual R) y x := by
  have hu := upper_sat (dual R) y x rr (fun a b c h h' => rt c b a h' h) (fun a b h h' => ra a b h' h) hxy
  rw [show (cell (dual R) y x true true).card = (cell R x y false false).card from dual_cell R x y false false,
    show (cell (dual R) y x true false).card = (cell R x y true false).card from dual_cell R x y true false] at hu
  change (_ = _ * (ideals (dual R) (lo R x)).card) ↔ _ at hu
  rwa [ideal_dual R rr rt ra] at hu

include rr rt hxy in
theorem size_shores :
    (fringe R x y).card + (lo R x).card + (hi R y).card + 2 = Fintype.card A := by
  have hd := shore_disjoint R x y rt hxy
  have hh := card_sdiff_add_card_eq_card (subset_univ (dn R x ∪ up R y))
  rw [card_union_of_disjoint hd,card_univ] at hh
  have hl : (lo R x).card + 1 = (dn R x).card := by
    have hx := (dn_mem R x).mpr (rr x)
    rw [lo,card_erase_of_mem hx]
    have := card_pos.mpr ⟨x,hx⟩
    omega
  have hu : (hi R y).card + 1 = (up R y).card := by
    have hy := (up_mem R y).mpr (rr y)
    rw [hi,card_erase_of_mem hy]
    have := card_pos.mpr ⟨y,hy⟩
    omega
  change (fringe R x y).card + _ = _ at hh
  omega

theorem free_away (rr : ∀ a, R a a) {z : A} (hz : z ∈ fringe R x y) :
    z ≠ x ∧ z ≠ y ∧ z ∉ lo R x ∧ z ∉ hi R y := by
  obtain ⟨h1,h2⟩ := (fringe_mem R x y).mp hz
  exact ⟨fun h => h1 (h.symm ▸ rr x),fun h => h2 (h.symm ▸ rr y),
    fun h => h1 ((lo_mem R x).mp h).2,fun h => h2 ((hi_mem R y).mp h).2⟩

include rt in
theorem isolated_of_safe {z : A} (hz : fringe R x y = {z}) (hu : Safe R x y)
    (hl : Safe (dual R) y x) (t : A) : ¬ adj R z t := by
  have hf : z ∈ fringe R x y := hz.symm ▸ mem_singleton_self _
  have hfd : z ∈ fringe (dual R) y x := by rw [fringe_dual]; exact hf
  obtain ⟨hd,hu'⟩ := (fringe_mem R x y).mp hf
  rintro ⟨hne,ht⟩
  by_cases htD : t ∈ dn R x
  · rcases ht with ht | ht
    · exact hd (rt z t x ht ((dn_mem R x).mp htD))
    · exact hl z hfd t htD ht
  by_cases htU : t ∈ up R y
  · rcases ht with ht | ht
    · exact hu z hf t htU ht
    · exact hu' (rt y t z ((up_mem R y).mp htU) ht)
  have h : t ∈ fringe R x y := by simp [fringe,htD,htU]
  rw [hz,mem_singleton] at h
  exact hne h.symm

theorem safe_of_isolated {z : A} (hz : fringe R x y = {z}) (h : ∀ t, ¬ adj R z t) :
    Safe R x y ∧ Safe (dual R) y x := by
  have hf : z ∈ fringe R x y := hz.symm ▸ mem_singleton_self _
  obtain ⟨hd,hu⟩ := (fringe_mem R x y).mp hf
  constructor
  · intro t ht v hv hr
    rw [hz,mem_singleton] at ht
    subst t
    exact h v ⟨fun he => hu (he.symm ▸ (up_mem R y).mp hv),Or.inl hr⟩
  · intro t ht v hv hr
    rw [fringe_dual,hz,mem_singleton] at ht
    subst t
    exact h v ⟨fun he => hd (he.symm ▸ (dn_mem R x).mp hv),Or.inr hr⟩

theorem safe_of_no_fringe (h : fringe R x y = ∅) :
    Safe R x y ∧ Safe (dual R) y x := by
  constructor
  · intro t ht
    rw [h] at ht
    exact (notMem_empty t ht).elim
  · intro t ht
    rw [fringe_dual,h] at ht
    exact (notMem_empty t ht).elim

def singCase (k : ℕ) := (lo R x).card = k ∧ (hi R y).card = k ∧
  (orderedEdges R (lo R x)).card = 0 ∧ (orderedEdges R (hi R y)).card = 0 ∧
  ∃ v, v ≠ x ∧ v ≠ y ∧ v ∉ lo R x ∧ v ∉ hi R y ∧ ∀ t, ¬ adj R v t

def splitCase (k : ℕ) (L H : Finset A) :=
  L.card = k ∧ H.card = k+1 ∧ (orderedEdges R L).card = 0 ∧ rawSparse R H

include rr rt ra hxy in
theorem classification (k : ℕ) (hA : Fintype.card A = 2*k+3) :
    (min (cell R x y true true).card (cell R x y false false).card = 2^k*(cell R x y true false).card) ↔
      singCase R x y k ∨ splitCase R k (lo R x) (hi R y) ∨ splitCase R k (hi R y) (lo R x) := by
  let L := lo R x
  let H := hi R y
  let W := (cell R x y true false).card
  let B := (cell R x y true true).card
  let C := (cell R x y false false).card
  let P := 2^k
  let iL := (ideals R L).card
  let iH := (ideals R H).card
  have hW : 0 < W := witness_pos R x y rr rt hxy
  have hB : B ≤ W*iH := upper_bound R x y rr rt hxy
  have hC : C ≤ W*iL := lower_bound R x y rr rt ra hxy
  have hsz := size_shores R x y rr rt hxy
  rw [hA] at hsz
  change (fringe R x y).card + L.card + H.card + 2 = _ at hsz
  have upper (S : Finset A) : (ideals R S).card ≤ 2^S.card := by
    rw [ideal_count R rr rt ra]
    exact ind_bound _ _
  have boundL : iL ≤ 2^L.card := upper L
  have boundH : iH ≤ 2^H.card := upper H
  have fullL : iL = 2^L.card ↔ (orderedEdges R L).card = 0 := ideal_full R rr rt ra L
  have fullH : iH = 2^H.card ↔ (orderedEdges R H).card = 0 := ideal_full R rr rt ra H
  have exB : B = W*iH ↔ Safe R x y := upper_sat R x y rr rt ra hxy
  have exC : C = W*iL ↔ Safe (dual R) y x := lower_sat R x y rr rt ra hxy
  have halfL : 2^L.card ≤ 2*iL ↔ rawSparse R L := ideal_half R rr rt ra L
  have halfH : 2^H.card ≤ 2*iH ↔ rawSparse R H := ideal_half R rr rt ra H
  have hP : 0 < P := by dsimp [P]; positivity
  change min B C = P*W ↔ _
  rw [Nat.mul_comm P W]
  constructor
  · intro he
    have hWB : W*P ≤ B := he ▸ min_le_left B C
    have hWC : W*P ≤ C := he ▸ min_le_right B C
    have hl := (Nat.mul_le_mul_left_iff hW).mp (hWC.trans hC)
    have hh := (Nat.mul_le_mul_left_iff hW).mp (hWB.trans hB)
    have leL : k ≤ L.card := (pow_le_pow_iff_right₀ (show 1 < (2:ℕ) by decide)).mp (hl.trans boundL)
    have leH : k ≤ H.card := (pow_le_pow_iff_right₀ (show 1 < (2:ℕ) by decide)).mp (hh.trans boundH)
    have cardCases : (L.card=k ∧ H.card=k) ∨ (L.card=k ∧ H.card=k+1) ∨ (H.card=k ∧ L.card=k+1) := by omega
    have eL (heL : L.card=k) : iL = P := by apply le_antisymm _ hl; simpa only [P,heL] using boundL
    have eH (heH : H.card=k) : iH = P := by apply le_antisymm _ hh; simpa only [P,heH] using boundH
    have aL (hL : L.card=k) : (orderedEdges R L).card=0 := fullL.mp (by simpa only [P,hL] using eL hL)
    have aH (hH : H.card=k) : (orderedEdges R H).card=0 := fullH.mp (by simpa only [P,hH] using eH hH)
    rcases cardCases with ⟨hL,hH⟩ | ⟨hL,hH⟩ | ⟨hH,hL⟩
    · left
      have sB := exB.mp (by rw [eH hH]; exact le_antisymm (by simpa only [eH hH] using hB) hWB)
      have sC := exC.mp (by rw [eL hL]; exact le_antisymm (by simpa only [eL hL] using hC) hWC)
      obtain ⟨z,hz⟩ := card_eq_one.mp (show (fringe R x y).card=1 by omega)
      obtain ⟨hx,hy,hlo,hhi⟩ := free_away R x y rr (hz.symm ▸ mem_singleton_self z)
      exact ⟨hL,hH,aL hL,aH hH,z,hx,hy,hlo,hhi,isolated_of_safe R x y rt hz sB sC⟩
    · right; left
      refine ⟨hL,hH,aL hL,halfH.mp ?_⟩
      rw [hH,pow_succ]
      exact Nat.mul_le_mul_right 2 hh |>.trans_eq (Nat.mul_comm _ _)
    · right; right
      refine ⟨hH,hL,aH hH,halfL.mp ?_⟩
      rw [hL,pow_succ]
      exact Nat.mul_le_mul_right 2 hl |>.trans_eq (Nat.mul_comm _ _)
  · have eqL {h : L.card=k} (h0 : (orderedEdges R L).card=0) : iL=P := by rw [fullL.mpr h0,h]
    have eqH {h : H.card=k} (h0 : (orderedEdges R H).card=0) : iH=P := by rw [fullH.mpr h0,h]
    rintro (⟨hL,hH,hL0,hH0,z,hzx,hzy,hzl,hzh,hiso⟩ | ⟨hL,hH,hL0,hsH⟩ | ⟨hH,hL,hH0,hsL⟩)
    · change L.card = k at hL
      change H.card = k at hH
      have hz : z ∈ fringe R x y := (fringe_mem R x y).mpr
        ⟨fun h => hzl ((lo_mem R x).mpr ⟨hzx,h⟩),fun h => hzh ((hi_mem R y).mpr ⟨hzy,h⟩)⟩
      have hf : fringe R x y = {z} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr hz) (by simp; omega)).symm
      obtain ⟨hu,hl⟩ := safe_of_isolated R x y hf hiso
      rw [exB.mpr hu,exC.mpr hl,eqL (h := hL) hL0,eqH (h := hH) hH0,min_self]
    · change L.card = k at hL
      change H.card = k+1 at hH
      have hf : fringe R x y=∅ := card_eq_zero.mp (by omega)
      obtain ⟨hu,hl⟩ := safe_of_no_fringe R x y hf
      have hv := halfH.mpr hsH
      rw [hH,pow_succ] at hv
      have hge : P ≤ iH := Nat.le_of_mul_le_mul_left (by rwa [Nat.mul_comm 2 P] : 2*P ≤ 2*iH) (by decide)
      rw [exB.mpr hu,exC.mpr hl,eqL (h := hL) hL0,min_eq_right (Nat.mul_le_mul_left _ hge)]
    · change H.card = k at hH
      change L.card = k+1 at hL
      have hf : fringe R x y=∅ := card_eq_zero.mp (by omega)
      obtain ⟨hu,hl⟩ := safe_of_no_fringe R x y hf
      have hv := halfL.mpr hsL
      rw [hL,pow_succ] at hv
      have hge : P ≤ iL := Nat.le_of_mul_le_mul_left (by rwa [Nat.mul_comm 2 P] : 2*P ≤ 2*iL) (by decide)
      rw [exB.mpr hu,exC.mpr hl,eqH (h := hH) hH0,min_eq_left (Nat.mul_le_mul_left _ hge)]

end Cells

end PEqualNP.Outside.L_lib_1944_aux

theorem PEqualNP.Outside.L_lib_1944 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
let U := Fin (2*k+3)
  ∀ (R : U → U → Prop) (x y : U),
(∀ u, R u u) → (∀ u v w, R u v → R v w → R u w) →
(∀ u v, R u v → R v u → u = v) → ¬ R y x →
let all : Finset U := Finset.univ
  let lo := all.filter (fun u => u ≠ x ∧ R u x)
  let hi := all.filter (fun u => u ≠ y ∧ R y u)
  let adj := fun u v : U => u ≠ v ∧ (R u v ∨ R v u)
  let edges := fun S : Finset U =>
  (S.product S).filter (fun e => e.1 < e.2 ∧ adj e.1 e.2)
  let sparse := fun S : Finset U =>
  let es := edges S
  es.card ≤ 2 ∨ (∃ c ∈ S, ∀ e ∈ es, e.1 = c ∨ e.2 = c) ∨
    (es.card = 3 ∧ ((es.image Prod.fst) ∪ (es.image Prod.snd)).card ≤ 4)
  let split := fun A B : Finset U =>
  A.card = k ∧ B.card = k+1 ∧ (edges A).card = 0 ∧ sparse B
  let single := lo.card = k ∧ hi.card = k ∧ (edges lo).card = 0 ∧ (edges hi).card = 0 ∧
  ∃ v : U, v ≠ x ∧ v ≠ y ∧ v ∉ lo ∧ v ∉ hi ∧ ∀ t : U, ¬ adj v t
  let cell := fun (a b : Bool) =>
  ((Finset.univ : Finset (Finset U)).filter fun I =>
    (∀ v ∈ I, ∀ t, R t v → t ∈ I) ∧ (x ∈ I ↔ a = true) ∧ (y ∈ I ↔ b = true)).card
  (min (cell true true) (cell false false) = 2^k * cell true false) ↔
  (single ∨ split lo hi ∨ split hi lo) := by
  intro k U R x y rr rt ra hxy all lo hi adj edges sparse split single cell
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hL : lo = PEqualNP.Outside.L_lib_1944_aux.lo R x := by
    ext v
    rw [PEqualNP.Outside.L_lib_1944_aux.lo_mem]
    simp [lo,all]
  have hH : hi = PEqualNP.Outside.L_lib_1944_aux.hi R y := by
    ext v
    rw [PEqualNP.Outside.L_lib_1944_aux.hi_mem]
    simp [hi,all]
  have hE (S : Finset U) : edges S = PEqualNP.Outside.L_lib_1944_aux.orderedEdges R S := by
    ext e
    rw [PEqualNP.Outside.L_lib_1944_aux.edge_mem]
    simp [edges,adj,PEqualNP.Outside.L_lib_1944_aux.adj,and_assoc]
  have hS (S : Finset U) : sparse S ↔ PEqualNP.Outside.L_lib_1944_aux.rawSparse R S := by
    dsimp [sparse,PEqualNP.Outside.L_lib_1944_aux.rawSparse]
    rw [hE]
    let es := PEqualNP.Outside.L_lib_1944_aux.orderedEdges R S
    have hF : (es.image Prod.fst ∪ es.image Prod.snd) =
        PEqualNP.Outside.L_lib_1944_aux.rawSupport R S := by
      ext v
      simp only [es,PEqualNP.Outside.L_lib_1944_aux.rawSupport,Finset.mem_union,Finset.mem_image]
    rw [hF]
  have hC (a b : Bool) : cell a b = (PEqualNP.Outside.L_lib_1944_aux.cell R x y a b).card := by
    apply congrArg Finset.card
    ext v
    rw [PEqualNP.Outside.L_lib_1944_aux.cell_mem]
    simp [cell,PEqualNP.Outside.L_lib_1944_aux.GD]
  have hp := PEqualNP.Outside.L_lib_1944_aux.classification R x y rr rt ra hxy k
    (Fintype.card_fin _)
  rw [hC true true,hC false false,hC true false]
  simpa only [hL,hH,hE,hS,split,single,PEqualNP.Outside.L_lib_1944_aux.splitCase,
    PEqualNP.Outside.L_lib_1944_aux.singCase,PEqualNP.Outside.L_lib_1944_aux.adj] using hp
