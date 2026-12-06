import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1713_aux

open Finset

abbrev Bit (k b : ℕ) := Fin k × Fin b
abbrev Pin (k b : ℕ) := Bit k b × Bool
abbrev Mask (k b : ℕ) := Finset (Pin k b)

def legal {k b : ℕ} (X : Mask k b) :=
  ∀ i : Bit k b, (i,true) ∈ X ↔ (i,false) ∉ X

def heavy {k b : ℕ} (X : Mask k b) :=
  ∀ i : Fin k, (univ.filter (fun j : Fin b => ((i,j),true) ∈ X)).card = 1

def hit {A : Type} (G : Finset (A × A)) (C : Finset A) :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

def opt {A : Type} (G : Finset (A × A)) (w : A → ℕ) (C : Finset A) :=
  hit G C ∧ ∀ T, hit G T → C.sum w ≤ T.sum w

noncomputable def collect {A : Type} [Fintype A] (P : A → Prop) : Finset A :=
  letI : DecidablePred P := Classical.decPred _
  univ.filter P

theorem collect_mem {A : Type} [Fintype A] {P : A → Prop} {a : A} : a ∈ collect P ↔ P a := by
  classical
  simp [collect]

def omitted {A : Type} [DecidableEq A] {k b : ℕ} (s : Pin k b → A) (C : Finset A) : Mask k b :=
  univ.filter (fun i => s i ∉ C)

noncomputable def family {A : Type} [Fintype A] [DecidableEq A] {k b : ℕ}
    (G : Finset (A × A)) (s : Pin k b → A) (w : A → ℕ) (X : Mask k b) :=
  collect (fun C => opt G w C ∧ omitted s C = X)

def bip {A : Type} (G : Finset (A × A)) (D S : Finset A) :=
  ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)

noncomputable def need {k b : ℕ} (X : Mask k b) (M : ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if legal X then (if heavy X then M else 1) else 0

def Realizes (k b M d : ℕ) :=
  ∃ (n : ℕ) (G : Finset (Fin n × Fin n)) (s : Pin k b → Fin n) (w : Fin n → ℕ),
    Function.Injective s ∧ (∀ i, w (s i) = 1) ∧ (∀ e ∈ G, e.1 < e.2) ∧
    (∃ D S : Finset (Fin n), D.card ≤ d ∧ bip G D S) ∧
    ∀ X : Mask k b, (family G s w X).card = need X M

section Lower

variable {A : Type} [DecidableEq A] [Fintype A]

def flip (I S : Finset A) := symmDiff I S

theorem mflip (I S : Finset A) (a : A) :
    a ∈ flip I S ↔ (a ∈ I ∧ a ∉ S) ∨ (a ∈ S ∧ a ∉ I) := mem_symmDiff

theorem flip_twice (I S : Finset A) : flip (flip I S) S = I := symmDiff_symmDiff_cancel_right _ _

def recomb (C T S : Finset A) (both : Bool) :=
  flip (if both then flip C S ∩ flip T S else flip C S ∪ flip T S) S

theorem recomb_mem (C T S : Finset A) (both : Bool) (v : A) :
    v ∈ recomb C T S both ↔
      if (both = true ↔ v ∉ S) then v ∈ C ∩ T else v ∈ C ∪ T := by
  classical
  cases both <;> by_cases hC : v ∈ C <;> by_cases hT : v ∈ T <;> by_cases hS : v ∈ S <;>
    simp [recomb,flip,mem_symmDiff,hC,hT,hS]

theorem recomb_agree {C T S : Finset A} (both : Bool) (v : A) (h : v ∈ C ↔ v ∈ T) :
    v ∈ recomb C T S both ↔ v ∈ C := by
  rw [recomb_mem]
  split <;> simp [h]

theorem recomb_hit {G : Finset (A × A)} {D S C T : Finset A} (hb : bip G D S)
    (ha : ∀ v ∈ D, v ∈ C ↔ v ∈ T) (hC : hit G C) (hT : hit G T) (both : Bool) :
    hit G (recomb C T S both) := by
  intro e he
  by_cases hl : e.1 ∈ D
  · by_cases hh : e.1 ∈ C
    · exact Or.inl ((recomb_agree both _ (ha _ hl)).mpr hh)
    · exact Or.inr (by
        have h₀ := (hC e he).resolve_left hh
        have h₁ := (hT e he).resolve_left (fun h => hh ((ha _ hl).mpr h))
        simp [recomb_mem,h₀,h₁])
  by_cases hr : e.2 ∈ D
  · by_cases hh : e.2 ∈ C
    · exact Or.inr ((recomb_agree both _ (ha _ hr)).mpr hh)
    · exact Or.inl (by
        have h₀ := (hC e he).resolve_right hh
        have h₁ := (hT e he).resolve_right (fun h => hh ((ha _ hr).mpr h))
        simp [recomb_mem,h₀,h₁])
  have h := hb e he hl hr
  rcases hC e he with h₁ | h₁ <;> rcases hT e he with h₂ | h₂ <;>
    cases both <;> by_cases hS : e.1 ∈ S <;>
    simp_all [recomb_mem,Finset.mem_inter,Finset.mem_union]

theorem sum_indicator (X : Finset A) (w : A → ℕ) :
    X.sum w = ∑ v : A, if v ∈ X then w v else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

theorem recomb_weight (C T S : Finset A) (w : A → ℕ) :
    (recomb C T S false).sum w + (recomb C T S true).sum w = C.sum w + T.sum w := by
  rw [sum_indicator (recomb C T S false),sum_indicator (recomb C T S true),sum_indicator C,sum_indicator T,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases hC : v ∈ C <;> by_cases hT : v ∈ T <;> by_cases hS : v ∈ S <;> simp [recomb_mem,hC,hT,hS]

theorem recomb_opt {G : Finset (A × A)} {w : A → ℕ} {D S C T : Finset A}
    (hb : bip G D S) (ha : ∀ v ∈ D, v ∈ C ↔ v ∈ T) (hC : opt G w C) (hT : opt G w T)
    (b : Bool) : opt G w (recomb C T S b) := by
  have hh := recomb_weight C T S w
  have hf := recomb_hit hb ha hC.1 hT.1 false
  have ht := recomb_hit hb ha hC.1 hT.1 true
  have hl := hC.2 _ hf
  have hr := hT.2 _ ht
  cases b
  · exact ⟨hf,fun X h => by have := hC.2 X h; omega⟩
  · exact ⟨ht,fun X h => by have := hT.2 X h; omega⟩

def block {k b : ℕ} (v : Fin k → Fin b) : Mask k b :=
  univ.filter (fun pin => (pin.2 = true ↔ pin.1.2 = v pin.1.1))

theorem block_mem {k b : ℕ} (v : Fin k → Fin b) (i : Fin k) (j : Fin b) (s : Bool) :
    ((i,j),s) ∈ block v ↔ (s = true ↔ j = v i) := by simp [block]

theorem block_legal {k b : ℕ} (v : Fin k → Fin b) : legal (block v) := by
  intro i
  obtain ⟨j,t⟩ := i
  rw [block_mem,block_mem]
  simp

theorem block_heavy {k b : ℕ} (v : Fin k → Fin b) : heavy (block v) := by
  intro i
  have h : (univ.filter (fun j => ((i,j),true) ∈ block v)) = {v i} := by
    ext j
    simp [block_mem]
  rw [h,card_singleton]

theorem block_eq {k b : ℕ} {u v : Fin k → Fin b} (he : block u = block v) : u=v := by
  funext i
  have hm : ((i,u i),true) ∈ block u := by simp [block_mem]
  rw [he,block_mem] at hm
  exact hm.mp rfl

theorem cross_mask {k b : ℕ} (s : Pin k b → A) (S C T : Finset A)
    {u v : Fin k → Fin b} (hC : omitted s C = block u) (hT : omitted s T = block v)
    (i : Fin k) (hi : u i ≠ v i)
    (hside : (s ((i,u i),true) ∈ S ↔ s ((i,v i),true) ∈ S)) :
    ∀ z : Bool, ¬ heavy (omitted s (recomb C T S z)) := by
  classical
  intro z
  let j := u i
  let j' := v i
  have hC0 : s ((i,j),true) ∉ C := by
    have hh : ((i,j),true) ∈ omitted s C := by simp [hC,block_mem,j]
    exact (mem_filter.mp hh).2
  have hT1 : s ((i,j'),true) ∉ T := by
    have hh : ((i,j'),true) ∈ omitted s T := by simp [hT,block_mem,j']
    exact (mem_filter.mp hh).2
  let K := univ.filter (fun l : Fin b => ((i,l),true) ∈ omitted s (recomb C T S z))
  have hm (l : Fin b) : l ∈ K ↔ s ((i,l),true) ∉ recomb C T S z := by
    simp only [K,omitted,mem_filter,mem_univ,true_and]
  have same (l : Fin b) : (s ((i,l),true) ∉ C ↔ l = j) ∧ (s ((i,l),true) ∉ T ↔ l = j') := by
    constructor
    · have h : ((i,l),true) ∈ omitted s C ↔ l=j := by rw [hC,block_mem]; simp [j]
      simpa only [omitted,mem_filter,mem_univ,true_and] using h
    · have h : ((i,l),true) ∈ omitted s T ↔ l=j' := by rw [hT,block_mem]; simp [j']
      simpa only [omitted,mem_filter,mem_univ,true_and] using h
  by_cases hz₀ : (z = true ↔ s ((i,j),true) ∉ S)
  · have hz₁ : (z = true ↔ s ((i,j'),true) ∉ S) := hz₀.trans (not_congr hside)
    have h0 : j ∈ K := by rw [hm,recomb_mem,if_pos hz₀]; simp [hC0]
    have h1 : j' ∈ K := by rw [hm,recomb_mem,if_pos hz₁]; simp [hT1]
    have hsub : ({j,j'} : Finset (Fin b)) ⊆ K :=
      insert_subset_iff.mpr ⟨h0,singleton_subset_iff.mpr h1⟩
    have hh := card_le_card hsub
    have hj : j ≠ j' := hi
    simp [hj] at hh
    exact fun h => by have hm : K.card=1 := h i; omega
  · have hz₁ : ¬ (z = true ↔ s ((i,j'),true) ∉ S) := fun h => hz₀ (h.trans (not_congr hside).symm)
    have hempty : K=∅ := eq_empty_iff_forall_notMem.mpr (fun l hl => by
      have hh := (hm l).mp hl
      by_cases h₁ : l=j
      · subst l
        rw [recomb_mem,if_neg hz₀] at hh
        exact hh (mem_union_right _ (not_not.mp (fun h => hi ((same j).2.mp h))))
      · by_cases h₂ : l=j'
        · subst l
          rw [recomb_mem,if_neg hz₁] at hh
          exact hh (mem_union_left _ (not_not.mp (fun h => hi ((same j').1.mp h).symm)))
        · have hC' : s ((i,l),true) ∈ C := not_not.mp (fun h => h₁ ((same l).1.mp h))
          have hT' : s ((i,l),true) ∈ T := not_not.mp (fun h => h₂ ((same l).2.mp h))
          exact hh ((recomb_agree z _ (iff_of_true hC' hT')).mpr hC'))
    intro hh
    have hc : K.card=1 := hh i
    rw [hempty,card_empty] at hc
    cases hc

abbrev Branch (D : Finset A) := ↥(D.powerset)

def branch (D C : Finset A) : Branch D := ⟨C ∩ D,mem_powerset.mpr inter_subset_right⟩

theorem branch_agree {D C C' : Finset A} (h : branch D C = branch D C') :
    ∀ v ∈ D, v ∈ C ↔ v ∈ C' := by
  intro v hv
  have hh := congrArg (fun q : Branch D => v ∈ q.val) h
  simpa [branch,hv] using Iff.of_eq hh

theorem branch_card (D : Finset A) : Fintype.card (Branch D) = 2^D.card := by
  rw [Fintype.card_coe,card_powerset]

theorem bits_enough {b : ℕ} (f : Fin b → Prop) (P Q : Finset (Fin b))
    (hp : ∀ j, j ∈ P ↔ f j) (hq : ∀ j, j ∈ Q ↔ ¬ f j) :
    (b+1)/2 ≤ P.card ∨ (b+1)/2 ≤ Q.card := by
  have hd : Disjoint P Q := disjoint_left.mpr (by intro j ha hb; exact (hq j).mp hb ((hp j).mp ha))
  have hU : P∪Q=univ := eq_univ_of_forall (fun j => by
    by_cases h : f j
    · exact mem_union_left _ ((hp j).mpr h)
    · exact mem_union_right _ ((hq j).mpr h))
  have he : P.card+Q.card=b := by rw [← card_union_of_disjoint hd,hU,card_univ,Fintype.card_fin]
  omega

theorem same_omit {k b : ℕ} {s : Pin k b → A} {C T : Finset A} (h : omitted s C = omitted s T)
    (p : Pin k b) : s p ∈ C ↔ s p ∈ T := by
  have e := congrArg (fun X : Mask k b => p ∈ X) h
  simp only [omitted,mem_filter,mem_univ,true_and] at e
  simpa only [not_not] using not_congr (Iff.of_eq e)

theorem pair_collision {k b : ℕ} {G : Finset (A × A)} {w : A → ℕ} {s : Pin k b → A}
    {D S C C' T T' : Finset A} (hb : bip G D S)
    (unique : ∀ X, ¬ heavy X → (family G s w X).card ≤ 1)
    (hC : opt G w C) (hC' : opt G w C') (hT : opt G w T) (hT' : opt G w T')
    {u v : Fin k → Fin b} (hC0 : omitted s C = block u) (hC1 : omitted s C' = block u)
    (hT0 : omitted s T = block v) (hT1 : omitted s T' = block v)
    (hD : branch D C = branch D T) (hD' : branch D C' = branch D T')
    (hne : branch D C ≠ branch D C') (i : Fin k) (hi : u i ≠ v i)
    (hside : s ((i,u i),true) ∈ S ↔ s ((i,v i),true) ∈ S) : False := by
  let z := false
  have hz := cross_mask s S C T hC0 hT0 i hi hside z
  let X := omitted s (recomb C T S z)
  have hX : omitted s (recomb C' T' S z) = X := by
    ext p
    simp only [X,omitted,mem_filter,mem_univ,true_and,recomb_mem,mem_inter,mem_union]
    simp [same_omit (hC1.trans hC0.symm) p,same_omit (hT1.trans hT0.symm) p]
  have h0 : recomb C T S z ∈ family G s w X :=
    collect_mem.mpr ⟨recomb_opt hb (branch_agree hD) hC hT z,rfl⟩
  have h1 : recomb C' T' S z ∈ family G s w X :=
    collect_mem.mpr ⟨recomb_opt hb (branch_agree hD') hC' hT' z,hX⟩
  have branchKeep (U V : Finset A) (hh : branch D U = branch D V) :
      branch D (recomb U V S z) = branch D U := by
    apply Subtype.ext
    ext a
    change (a ∈ recomb U V S z ∩ D ↔ a ∈ U ∩ D)
    by_cases ha : a ∈ D
    · simp [ha,recomb_agree z _ (branch_agree hh a ha)]
    · simp [ha]
  have e := congrArg (branch D) (card_le_one.mp (unique X hz) _ h0 _ h1)
  exact hne ((branchKeep C T hD).symm.trans (e.trans (branchKeep C' T' hD')))

theorem obstruction {k b M d : ℕ} (hB : 2 ≤ b) (hM : 2 ≤ M) (H : Realizes k b M d) :
    ((b+1)/2)^k ≤ 2^d ∨ ((b+1)/2)^k * M.choose 2 ≤ (2^d).choose 2 := by
  classical
  obtain ⟨n,G,s,w,_,_,_,⟨D,S,hD,hb⟩,h⟩ := H
  let r := (b+1)/2
  let K := Fin k → Fin r
  let P (i : Fin k) := univ.filter (fun j : Fin b => s ((i,j),true) ∈ S)
  let Q (i : Fin k) := univ.filter (fun j : Fin b => s ((i,j),true) ∉ S)
  have hSide (i : Fin k) : ∃ f : Fin r ↪ Fin b, ∀ a c, s ((i,f a),true) ∈ S ↔ s ((i,f c),true) ∈ S := by
    have hh := bits_enough (fun j => s ((i,j),true) ∈ S) (P i) (Q i)
      (fun j => by simp [P]) (fun j => by simp [Q])
    rcases hh with hh | hh
    · obtain ⟨U,hU,huc⟩ := exists_subset_card_eq hh
      let f := U.equivFinOfCardEq huc
      exact ⟨(f.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))),fun a c =>
        iff_of_true ((mem_filter.mp (hU (f.symm a).property)).2)
          ((mem_filter.mp (hU (f.symm c).property)).2)⟩
    · obtain ⟨U,hU,huc⟩ := exists_subset_card_eq hh
      let f := U.equivFinOfCardEq huc
      exact ⟨(f.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))),fun a c =>
        iff_of_false ((mem_filter.mp (hU (f.symm a).property)).2)
          ((mem_filter.mp (hU (f.symm c).property)).2)⟩
  let f (i : Fin k) := (hSide i).choose
  let W (a : K) (i : Fin k) := f i (a i)
  let U (a : K) := family G s w (block (W a))
  have hu (a : K) : (U a).card=M := by
    unfold U
    rw [h]
    simp [need,block_legal,block_heavy]
  have unique (X : Mask k b) (hX : ¬ heavy X) : (family G s w X).card ≤ 1 := by
    rw [h]
    by_cases hl : legal X <;> simp [need,hl,hX]
  have hl (a a' : K) (hn : a ≠ a') : ∃ i, W a i ≠ W a' i := by
    by_contra! hh
    exact hn (funext fun i => (f i).injective (hh i))
  let br := branch D
  let B := 2^d
  have hbr : Fintype.card (Branch D) ≤ B := by
    rw [branch_card]
    exact Nat.pow_le_pow_right (by decide) hD
  have hc : Fintype.card K = r^k := by simp [K,Fintype.card_fun]
  by_cases hSmall : Fintype.card K ≤ B
  · exact Or.inl (by simpa [hc,r,B] using hSmall)
  have duplicate_exclusive (a : K) {C C' : Finset (Fin n)} (hC : C ∈ U a) (hC' : C' ∈ U a)
      (he : br C = br C') (hne : C ≠ C') :
      ∀ a' : K, a' ≠ a → br C ∉ (U a').image br := by
    intro a' ha' hr
    obtain ⟨T,hT,hr⟩ := mem_image.mp hr
    obtain ⟨hc0,hs0⟩ := collect_mem.mp hC
    obtain ⟨hc1,hs1⟩ := collect_mem.mp hC'
    obtain ⟨ht,hs2⟩ := collect_mem.mp hT
    obtain ⟨i,hi⟩ := hl a a' ha'.symm
    have hM' (z' : Bool) : recomb C T S z' = recomb C' T S z' := by
      have hz := cross_mask s S C T hs0 hs2 i hi ((hSide i).choose_spec (a i) (a' i)) z'
      let X := omitted s (recomb C T S z')
      have hX : omitted s (recomb C' T S z') = X := by
        ext p
        simp only [X,omitted,mem_filter,mem_univ,true_and,recomb_mem,mem_inter,mem_union]
        simp [same_omit (hs1.trans hs0.symm) p]
      have h0 : recomb C T S z' ∈ family G s w X :=
        collect_mem.mpr ⟨recomb_opt hb (branch_agree hr.symm) hc0 ht z',rfl⟩
      have h1 : recomb C' T S z' ∈ family G s w X :=
        collect_mem.mpr ⟨recomb_opt hb (branch_agree (he.symm.trans hr.symm)) hc1 ht z',hX⟩
      exact card_le_one.mp (unique X hz) _ h0 _ h1
    apply hne
    apply Finset.ext
    intro v
    have hL := congrArg (fun Z : Finset (Fin n) => v ∈ Z) (hM' false)
    have hU := congrArg (fun Z : Finset (Fin n) => v ∈ Z) (hM' true)
    by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;> simp [recomb_mem,hS,hT] at hL hU ⊢ <;> tauto
  right
  have hpair (a a' : K) (hne : a ≠ a') :
      ((U a).image br ∩ (U a').image br).card ≤ 1 := by
    apply card_le_one.mpr
    intro c hc c' hc'
    by_contra hn
    obtain ⟨T,hT,h1⟩ := mem_image.mp (mem_inter.mp hc).1
    obtain ⟨R,hR,h2⟩ := mem_image.mp (mem_inter.mp hc).2
    obtain ⟨T',hT',h1'⟩ := mem_image.mp (mem_inter.mp hc').1
    obtain ⟨R',hR',h2'⟩ := mem_image.mp (mem_inter.mp hc').2
    obtain ⟨hoT,hmT⟩ := collect_mem.mp hT
    obtain ⟨hoT',hmT'⟩ := collect_mem.mp hT'
    obtain ⟨hoR,hmR⟩ := collect_mem.mp hR
    obtain ⟨hoR',hmR'⟩ := collect_mem.mp hR'
    obtain ⟨i,hi⟩ := hl a a' hne
    exact pair_collision hb unique hoT hoT' hoR hoR' hmT hmT' hmR hmR'
      (h1.trans h2.symm) (h1'.trans h2'.symm) (fun e => hn (h1.symm.trans (e.trans h1'))) i hi
      ((hSide i).choose_spec (a i) (a' i))
  let good := univ.filter (fun a : K => Set.InjOn br (U a : Set (Finset (Fin n))))
  let bad := (univ : Finset K) \ good
  have hsplit : good.card+bad.card = Fintype.card K := by
    rw [show bad = univ \ good from rfl,add_comm,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  have hbad (a : ↥bad) :
      ∃ C ∈ U a.val, ∃ C' ∈ U a.val, br C = br C' ∧ C ≠ C' := by
    have h' := (mem_sdiff.mp a.property).2
    by_contra! hn
    exact h' (mem_filter.mpr ⟨mem_univ _,fun C hC C' hC' hh => hn C hC C' hC' hh⟩)
  let own (a : ↥bad) := br (hbad a).choose
  have own_mem (a : ↥bad) : own a ∈ (U a.val).image br :=
    mem_image.mpr ⟨_,(hbad a).choose_spec.1,rfl⟩
  have own_ex (a : ↥bad) (x : K) (hx : x ≠ a.val) : own a ∉ (U x).image br := by
    obtain ⟨h₁,C',h₂,h₃,h₄⟩ := (hbad a).choose_spec
    exact duplicate_exclusive a.val h₁ h₂ h₃ h₄ x hx
  have own_inj : Function.Injective own := by
    intro a b hab
    by_contra hn
    have h' : b.val ≠ a.val := fun h' => hn (Subtype.ext h'.symm)
    exact own_ex a b.val h' (hab.symm ▸ own_mem b)
  let taken := (univ : Finset (↥bad)).image own
  let free := (univ : Finset (Branch D)) \ taken
  have htake : taken.card=bad.card := by simp [taken,card_image_of_injective _ own_inj]
  have hfree : free.card+bad.card = Fintype.card (Branch D) := by
    rw [← htake,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  have hbudget : free.card+bad.card ≤ B := hfree ▸ hbr
  have lo : free.card < good.card := by omega
  have hGood : 0 < good.card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp hGood
  have inside (a : K) (ha : a ∈ good) : (U a).image br ⊆ free := by
    intro t ht
    refine mem_sdiff.mpr ⟨mem_univ _,fun hh => ?_⟩
    obtain ⟨b,_,hb'⟩ := mem_image.mp hh
    have hne : a ≠ b.val := fun he => (mem_sdiff.mp b.property).2 (he ▸ ha)
    exact own_ex b a hne (hb'.symm ▸ ht)
  have img_size (a : K) (ha : a ∈ good) : ((U a).image br).card = M := by
    rw [card_image_of_injOn ((mem_filter.mp ha).2),hu]
  have hMfree := card_le_card (inside a ha)
  rw [img_size a ha] at hMfree
  let pairs (a : K) := ((U a).image br).powersetCard 2
  have dp : (good : Set K).PairwiseDisjoint pairs := by
    intro a _ a' _ hn
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨h1,hc⟩ := mem_powersetCard.mp hp
    have h2 := (mem_powersetCard.mp hp').1
    have ht := card_le_card (subset_inter h1 h2)
    have hh := hpair a a' hn
    omega
  have hcount (a : K) (ha : a ∈ good) : (pairs a).card = M.choose 2 := by
    change (((U a).image br).powersetCard 2).card = _
    rw [card_powersetCard,img_size a ha]
  have hsub : good.biUnion pairs ⊆ free.powersetCard 2 := by
    intro t ht
    obtain ⟨a,ha,hp⟩ := mem_biUnion.mp ht
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hp).1.trans (inside a ha),(mem_powersetCard.mp hp).2⟩
  have hh := card_le_card hsub
  rw [card_biUnion dp,card_powersetCard] at hh
  have hsum : (∑ a ∈ good, (pairs a).card) = good.card*M.choose 2 := by
    calc
      _ = ∑ _a ∈ good, M.choose 2 := sum_congr rfl hcount
      _ = _ := by simp
  rw [hsum] at hh
  have hMB : M.choose 2 ≤ free.card := by
    by_contra! hn
    have hf0 : 0 < free.card := by omega
    have h' : free.card.choose 2 ≤ free.card*free.card := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    have hg : free.card*free.card ≤ good.card*free.card :=
      Nat.mul_le_mul_right _ lo.le
    exact (not_lt_of_ge (hh.trans (h'.trans hg))) (Nat.mul_lt_mul_of_pos_left hn hGood)
  have pad (v : ℕ) : v*M.choose 2 + free.card.choose 2 ≤ (free.card+v).choose 2 := by
    induction v with
    | zero => simp
    | succ v ih =>
      have hR : M.choose 2 ≤ free.card+v := hMB.trans (Nat.le_add_right ..)
      calc
        v.succ*M.choose 2 + free.card.choose 2 = (v*M.choose 2 + free.card.choose 2) + M.choose 2 := by
          rw [Nat.succ_mul]
          ac_rfl
        _ ≤ (free.card+v).choose 2 + (free.card+v) := Nat.add_le_add ih hR
        _ = (free.card+v.succ).choose 2 := by
          rw [Nat.add_succ,Nat.choose_succ_succ,Nat.choose_one_right]
          exact add_comm _ _
  have htotal : (good.card+bad.card)*M.choose 2 ≤ (free.card+bad.card).choose 2 := by
    rw [Nat.add_mul,Nat.add_comm (good.card*M.choose 2)]
    exact (Nat.add_le_add_left hh _).trans (pad bad.card)
  simpa [hsplit,hc,r,B] using htotal.trans (Nat.choose_le_choose 2 hbudget)

end Lower

section Transfer

variable {A : Type} [Fintype A] [DecidableEq A] {k b : ℕ}

theorem transfer (G : Finset (A × A)) (s : Pin k b → A) (w : A → ℕ) (D S : Finset A)
    (M d : ℕ) (hs : Function.Injective s) (hp : ∀ i, w (s i)=1)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hD : D.card ≤ d) (hb : bip G D S)
    (hX : ∀ X, (family G s w X).card = need X M) : Realizes k b M d := by
  let n := Fintype.card A
  let f := Fintype.equivFin A
  let send (C : Finset A) := C.map f.toEmbedding
  let get (C : Finset (Fin n)) := C.map f.symm.toEmbedding
  let enc (e : A × A) := (min (f e.1) (f e.2),max (f e.1) (f e.2))
  let H := G.image enc
  let u := f ∘ s
  let weight (v : Fin n) := w (f.symm v)
  have ms (C : Finset A) (v : A) : f v ∈ send C ↔ v ∈ C := by simp [send]
  have on (e : A × A) : enc e = (f e.1,f e.2) ∨ enc e = (f e.2,f e.1) := by
    rcases le_total (f e.1) (f e.2) with h | h
    · exact Or.inl (by simp [enc,min_eq_left h,max_eq_right h])
    · exact Or.inr (by simp [enc,min_eq_right h,max_eq_left h])
  have back (C : Finset (Fin n)) : send (get C) = C := by
    ext v
    simp [send,get,map_map,Function.Embedding.trans]
  have cov (C : Finset A) : hit G C ↔ hit H (send C) := by
    constructor
    · intro h e he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      rcases on p with he | he <;> rw [he] <;> simp only [ms] <;> exact (by have := h p hp; tauto)
    · intro h e he
      have hh := h (enc e) (mem_image.mpr ⟨e,he,rfl⟩)
      rcases on e with hp | hp <;> rw [hp] at hh <;> simp only [ms] at hh <;> tauto
  have cost (C : Finset A) : (send C).sum weight = C.sum w := by simp [send,weight,sum_map]
  have optimal (C : Finset A) : opt G w C ↔ opt H weight (send C) := by
    simp only [opt,← cov C,cost]
    refine and_congr_right (fun _ => ⟨?_,?_⟩)
    · intro h T ht
      rw [← back T] at ht ⊢
      rw [cost]
      exact h _ ((cov _).mpr ht)
    · intro h T ht
      simpa only [cost] using h (send T) ((cov T).mp ht)
  have omit_eq (C : Finset A) : omitted u (send C) = omitted s C := by
    ext p
    simp [omitted,u,ms]
  refine ⟨n,H,u,weight,f.injective.comp hs,fun p => by simp [u,weight,hp],?_,
    ⟨send D,send S,by simpa [send] using hD,?_⟩,?_⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact min_lt_max.mpr (fun h => hG p hp (f.injective h))
  · intro e he h1 h2
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    rcases on p with he | he
    · rw [he] at h1 h2 ⊢
      exact (ms ..).trans ((hb p hp (fun h => h1 ((ms ..).mpr h))
        (fun h => h2 ((ms ..).mpr h))).trans (not_congr (ms ..)).symm)
    · rw [he] at h1 h2 ⊢
      simp only [ms] at h1 h2 ⊢
      have hh := hb p hp h2 h1
      tauto
  · intro X
    rw [← hX X]
    have hh (C : Finset A) : C ∈ family G s w X ↔ send C ∈ family H u weight X := by
      rw [family,family,collect_mem,collect_mem,optimal,omit_eq]
    symm
    apply card_bij (fun C _ => send C) (fun C hm => (hh C).mp hm)
    · intro C _ T _ h
      ext v
      rw [← ms C v,← ms T v,h]
    · intro C hC
      exact ⟨get C,(hh _).mpr (by rwa [back]),back C⟩

end Transfer

section PairTools

variable {A : Type} [DecidableEq A] [Fintype A]

abbrev has (C : Finset (A × Bool)) (a : A) (b : Bool) : Prop := (a,b) ∈ C

def paid (C : Finset (A × Bool)) (w : A × Bool → ℕ) (a : A) : ℕ :=
  (if (a,false) ∈ C then w (a,false) else 0) + if (a,true) ∈ C then w (a,true) else 0

theorem paid_all (C : Finset (A × Bool)) (w : A × Bool → ℕ) :
    C.sum w = ∑ a : A, paid C w a := by
  rw [sum_indicator,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_bool]
  exact add_comm _ _

def choice {A : Type} (C : Finset (A × Bool)) (a : A) := has C a false ↔ ¬ has C a true

theorem chosen_once {a : A} {C : Finset (A × Bool)} (h : choice C a) :
    ∃! b : Bool, has C a b := by
  classical
  by_cases ht : has C a false
  · exact ⟨false,ht,fun b hb => by cases b; rfl; exact (h.mp ht hb).elim⟩
  · have hn : has C a true := not_not.mp (fun hh => ht (h.mpr hh))
    exact ⟨true,hn,fun b hb => by cases b; exact (ht hb).elim; rfl⟩

theorem pair_paid (C : Finset (A × Bool)) (w : A × Bool → ℕ) (a : A) :
    paid C w a = (if has C a false then w (a,false) else 0) +
      if has C a true then w (a,true) else 0 := rfl

theorem pair_cost {C : Finset (A × Bool)} {w : A × Bool → ℕ} {a : A} {x : ℕ}
    (h : has C a false ∨ has C a true)
    (hw1 : w (a,false)=x) (hw2 : w (a,true)=x) (hx : 0 < x) :
    x ≤ paid C w a ∧ (paid C w a=x ↔ choice C a) := by
  classical
  rw [pair_paid,hw1,hw2]
  unfold choice
  by_cases h0 : has C a false <;> by_cases h1 : has C a true <;> simp_all <;> omega

theorem pair_asym {C : Finset (A × Bool)} {w : A × Bool → ℕ} {a : A} {s : Bool}
    (h : has C a false ∨ has C a true) (h0 : w (a,s)=2) (h1 : w (a,!s)=1) :
    (1 ≤ paid C w a) ∧ (paid C w a=1 ↔ ¬ has C a s ∧ has C a (!s)) ∧
      (has C a s → 2 ≤ paid C w a) ∧ (has C a s → (paid C w a=2 ↔ ¬ has C a (!s))) := by
  classical
  rw [pair_paid]
  cases s <;> by_cases hc : has C a false <;> by_cases hd : has C a true <;> simp_all

theorem chain_enum {n : ℕ} (f : Fin n → Bool)
    (h : ∀ i j, i<j → f j=true → f i=true) :
    ∃ r : Fin (n+1), ∀ i, f i=true ↔ i.val < r.val := by
  classical
  let T := univ.filter (fun i : Fin n => f i=true)
  by_cases ht : T.Nonempty
  · let a := T.max' ht
    have ha : f a=true := (mem_filter.mp (Finset.max'_mem _ ht)).2
    refine ⟨⟨a.val+1,by have := a.isLt; omega⟩,fun i => ?_⟩
    change f i=true ↔ i.val<a.val+1
    constructor
    · intro hi
      exact Nat.lt_add_one_iff.mpr (Finset.le_max' T i (mem_filter.mpr ⟨mem_univ _,hi⟩))
    · intro hi
      rcases lt_or_eq_of_le (show i ≤ a from Nat.lt_add_one_iff.mp hi) with hi | rfl
      · exact h i a hi ha
      · exact ha
  · refine ⟨0,fun i => ?_⟩
    exact ⟨fun h' => (ht ⟨i,mem_filter.mpr ⟨mem_univ _,h'⟩⟩).elim,fun hh => (Nat.not_lt_zero _ hh).elim⟩

theorem chain_unique {n : ℕ} (r s : Fin (n+1))
    (h : ∀ i : Fin n, i.val < r.val ↔ i.val < s.val) : r=s := by
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with h₀ | h₀
  · have hr : r.val<n := by have := s.isLt; omega
    exact Nat.lt_irrefl _ ((h ⟨r.val,hr⟩).mpr h₀)
  · have hs : s.val<n := by have := r.isLt; omega
    exact Nat.lt_irrefl _ ((h ⟨s.val,hs⟩).mp h₀)

end PairTools

section Gadget

variable {I J T H : Type} [Fintype I] [Fintype J] [Fintype T] [Fintype H]
  [DecidableEq I] [DecidableEq J] [DecidableEq T] [DecidableEq H] {c : ℕ}

abbrev Name (I J T H : Type) (c : ℕ) := (I ⊕ Bool) ⊕ ((J × Bool) ⊕ (T × (Option H ⊕ Fin c)))
abbrev Vtx (I J T H : Type) (c : ℕ) := Name I J T H c × Bool

abbrev bound {I J T H : Type} {c : ℕ} (p : I ⊕ Bool) : Name I J T H c := .inl p
abbrev selector {I J T H : Type} {c : ℕ} (j : J) (b : Bool) : Name I J T H c := .inr (.inl (j,b))
abbrev localPair {I J T H : Type} {c : ℕ} (t : T) (p : Option H ⊕ Fin c) : Name I J T H c := .inr (.inr (t,p))
abbrev guard {I J T H : Type} {c : ℕ} (t : T) : Name I J T H c := localPair t (.inl none)
abbrev test {I J T H : Type} {c : ℕ} (t : T) (h : H) : Name I J T H c := localPair t (.inl (some h))
abbrev strip {I J T H : Type} {c : ℕ} (t : T) (i : Fin c) : Name I J T H c := localPair t (.inr i)

variable (code : T → J → Bool) (base : T) (term : T → H → Bool → I ⊕ Bool)

def sideIs {I J T H : Type} {c : ℕ} (b : Bool) (v : Vtx I J T H c) := v.2=b

def signal {I J T H : Type} {c : ℕ} (j : J) (a b : Bool) : Vtx I J T H c :=
  if a then (selector j false,false) else (selector j b,!b)

noncomputable def selectors (cut : Bool) : Finset (Vtx I J T H c) :=
  collect (fun v => ∃ j : J, v=(selector j false,cut))

theorem selectors_size (cut : Bool) : (selectors (I := I) (J := J) (T := T) (H := H) (c := c) cut).card =
    Fintype.card J := by
  classical
  let f (j : J) : Vtx I J T H c := (selector j false,cut)
  have hinj : Function.Injective f := fun _ _ hh =>
    congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj (congrArg Prod.fst hh)))
  have he : selectors cut = univ.image f := by
    ext v
    simp only [selectors,collect_mem,mem_image,mem_univ,true_and,f]
    exact exists_congr (fun _ => eq_comm)
  rw [he,card_image_of_injective _ hinj,card_univ]

def IsEdge (e : Vtx I J T H c × Vtx I J T H c) : Prop :=
  (∃ i, e = ((i,false),(i,true))) ∨
  (∃ t j, e = ((guard t,false),signal j (code t j) false)) ∨
  (∃ t h j b, e = ((test t h,b),signal j (code t j) b)) ∨
  (∃ t h b, e = ((test t h,!b),(bound (term t h b),b))) ∨
  (∃ (t : T) (a b : Fin c), a<b ∧ e = ((strip t a,false),(strip t b,true))) ∨
  (∃ (t : T) (i : Fin c), e = ((guard t,true),(strip t i,false))) ∨
  (∃ i : Fin c, e = ((guard base,false),(strip base i,true))) ∨
  (∃ j : J, e = ((selector j false,false),(selector j true,false)))

noncomputable def graph : Finset (Vtx I J T H c × Vtx I J T H c) := collect (IsEdge code base term)

theorem no_loop : ∀ e ∈ (graph code base term : Finset (Vtx I J T H c × Vtx I J T H c)), e.1≠e.2 := by
  intro e he
  rcases collect_mem.mp he with ⟨i,rfl⟩ | ⟨t,j,rfl⟩ | ⟨t,h,j,b,rfl⟩ | ⟨t,h,b,rfl⟩ |
    ⟨t,a,b,_,rfl⟩ | ⟨t,i,rfl⟩ | ⟨i,rfl⟩ | ⟨j,rfl⟩ <;> simp [signal]
  all_goals split <;> simp

theorem graph_bip : bip (graph code base term : Finset (Vtx I J T H c × Vtx I J T H c))
    (selectors false) (collect (sideIs false)) := by
  intro e he h₁ h₂
  rcases collect_mem.mp he with ⟨i,rfl⟩ | ⟨t,j,rfl⟩ | ⟨t,h,j,b,rfl⟩ | ⟨t,h,b,rfl⟩ |
    ⟨t,a,b,_,rfl⟩ | ⟨t,i,rfl⟩ | ⟨i,rfl⟩ | ⟨j,rfl⟩
  · simp [collect_mem,sideIs]
  · cases hc : code t j
    · simp [collect_mem,sideIs,signal,hc]
    · exact (h₂ (collect_mem.mpr ⟨j,by simp [signal,hc]⟩)).elim
  · cases hc : code t j
    · cases b <;> simp [collect_mem,sideIs,signal,hc]
    · exact (h₂ (collect_mem.mpr ⟨j,by simp [signal,hc]⟩)).elim
  · cases b <;> simp [collect_mem,sideIs]
  · simp [collect_mem,sideIs]
  · simp [collect_mem,sideIs]
  · simp [collect_mem,sideIs]
  · exact (h₁ (collect_mem.mpr ⟨j,rfl⟩)).elim

structure Rules (C : Finset (Vtx I J T H c)) : Prop where
  pair : ∀ i : Name I J T H c, has C i false ∨ has C i true
  missGuard : ∀ t j, signal j (code t j) false ∉ C → has C (guard t) false
  missTest : ∀ t h j b, signal j (code t j) b ∉ C → has C (test t h) b
  boundary : ∀ t h b, has C (test t h) (!b) ∨ has C (bound (term t h b)) b
  chain : ∀ t (a b : Fin c), a<b → has C (strip t a) false ∨ has C (strip t b) true
  quiet : ∀ t (i : Fin c), has C (guard t) true ∨ has C (strip t i) false
  baseFixed : ∀ i : Fin c, has C (guard base) false ∨ has C (strip base i) true
  selExtra : ∀ j : J, has C (selector j false) false ∨ has C (selector j true) false

theorem rules_iff (C : Finset (Vtx I J T H c)) :
    hit (graph code base term) C ↔ Rules code base term C := by
  classical
  constructor
  · intro h
    refine ⟨fun i => h _ (collect_mem.mpr (Or.inl ⟨i,rfl⟩)),
      fun t j hj => (h _ (collect_mem.mpr (Or.inr (Or.inl ⟨t,j,rfl⟩)))).resolve_right hj,
      fun t v j b hj => (h _ (collect_mem.mpr (Or.inr (Or.inr (Or.inl ⟨t,v,j,b,rfl⟩))))).resolve_right hj,
      fun t v b => h _ (collect_mem.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,v,b,rfl⟩))))),
      fun t a b hab => h _ (collect_mem.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,a,b,hab,rfl⟩)))))),
      fun t i => h _ (collect_mem.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,i,rfl⟩))))))),
      fun i => h _ (collect_mem.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)))))))),
      fun j => h _ (collect_mem.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,rfl⟩))))))))⟩
  · intro h e he
    rcases collect_mem.mp he with ⟨i,rfl⟩ | ⟨t,j,rfl⟩ | ⟨t,v,j,b,rfl⟩ | ⟨t,v,b,rfl⟩ |
      ⟨t,a,b,hab,rfl⟩ | ⟨t,i,rfl⟩ | ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact h.pair i
    · by_cases hh : signal j (code t j) false ∈ C
      · exact Or.inr hh
      · exact Or.inl (h.missGuard t j hh)
    · by_cases hh : signal j (code t j) b ∈ C
      · exact Or.inr hh
      · exact Or.inl (h.missTest t v j b hh)
    · exact h.boundary t v b
    · exact h.chain t a b hab
    · exact h.quiet t i
    · exact h.baseFixed i
    · exact h.selExtra j

def selectorWeight (I T H : Type) [Fintype I] [Fintype T] [Fintype H] (c : ℕ) :=
  Fintype.card I+2+Fintype.card T*(2*(Fintype.card H+1)+c)+1

def weight : Vtx I J T H c → ℕ
  | (.inl (.inl _),_) => 1
  | (.inl (.inr b),s) => if s=b then 2 else 1
  | (.inr (.inl (_,false)),s) => if s then selectorWeight I T H c else 2*selectorWeight I T H c-1
  | (.inr (.inl (_,true)),s) => if s then 1 else selectorWeight I T H c
  | (.inr (.inr (_, .inl none)),s) => if s=false then 2 else 1
  | _ => 1

def selBudget (w : ℕ) (a s : Bool) : ℕ :=
  if a then if s then 1 else 2*w-1 else w

def budget (σ : J → Bool) (Q : T → Prop) [DecidablePred Q] : Name I J T H c → ℕ
  | .inl _ => 1
  | .inr (.inl (j,s)) => selBudget (selectorWeight I T H c) (σ j) s
  | .inr (.inr (t,.inl _)) => if Q t then 1 else 2
  | .inr (.inr (_,.inr _)) => 1

theorem selector_positive : 2 ≤ selectorWeight I T H c := by unfold selectorWeight; omega

noncomputable def setting (C : Finset (Vtx I J T H c)) (j : J) :=
  letI : Decidable (has C (selector j false) false) := Classical.propDecidable _
  decide (has C (selector j false) false)

theorem set_true (C : Finset (Vtx I J T H c)) (j : J) :
    setting C j=true ↔ has C (selector j false) false := by
  simp [setting]

theorem sel_pay (C : Finset (Vtx I J T H c)) (h : Rules code base term C) (j : J) (s : Bool) :
    selBudget (selectorWeight I T H c) (setting C j) s ≤
      paid C weight (selector j s) := by
  classical
  have hW : 2 ≤ selectorWeight I T H c := selector_positive
  have sel := set_true C j
  have h0 := h.pair (selector j false)
  have h1 := h.pair (selector j true)
  have h2 := h.selExtra j
  by_cases ha : has C (selector j false) false <;>
    by_cases hb : has C (selector j false) true <;>
    by_cases hd : has C (selector j true) false <;>
    by_cases he : has C (selector j true) true <;>
    cases hs : setting C j <;> cases s <;>
    simp_all [pair_paid,weight,selBudget] <;> omega

theorem pay_min (C : Finset (Vtx I J T H c)) (h : Rules code base term C)
    (Q : T → Prop) [DecidablePred Q]
    (hQ : ∀ t, ¬ Q t → ∀ b, ∃ j, signal j (code t j) b ∉ C) :
    ∀ a : Name I J T H c, budget (setting C) Q a ≤ paid C weight a := by
  rintro (a | (j | ⟨t,p⟩))
  · cases a with
    | inl i => exact (pair_cost (w := weight) (h.pair (bound (.inl i))) rfl rfl (by exact Nat.zero_lt_one)).1
    | inr b =>
      have hh := pair_asym (w := weight) (h.pair (bound (.inr b))) (s := b) (by simp [weight])
        (by cases b <;> rfl)
      exact hh.1
  · exact sel_pay code base term C h j.1 j.2
  · cases p with
    | inl o =>
      by_cases ht : Q t
      · cases o with
        | none =>
          exact (by simpa [budget,ht] using
            (pair_asym (w := weight) (h.pair (guard t)) (s := false) rfl rfl).1)
        | some v =>
          exact (by simpa [budget,ht] using
            (pair_cost (w := weight) (x := 1) (h.pair (test t v)) rfl rfl Nat.zero_lt_one).1)
      · cases o with
        | none =>
          obtain ⟨j,hj⟩ := hQ t ht false
          exact (by simpa [budget,ht] using
            (pair_asym (w := weight) (h.pair (guard t)) (s := false) rfl rfl).2.2.1 (h.missGuard t j hj))
        | some v =>
          obtain ⟨j,hj⟩ := hQ t ht false
          obtain ⟨k,hk⟩ := hQ t ht true
          have h1 := h.missTest t v j false hj
          have h2 := h.missTest t v k true hk
          simp [budget,ht,pair_paid,h1,h2,weight]
    | inr i => exact (pair_cost (w := weight) (h.pair (strip t i)) rfl rfl Nat.zero_lt_one).1

def selClean (C : Finset (Vtx I J T H c)) (j : J) :=
  (has C (selector j false) true ↔ ¬ has C (selector j false) false) ∧
    (has C (selector j true) false ↔ ¬ has C (selector j false) false)

theorem unclean_cost (C : Finset (Vtx I J T H c)) (h : Rules code base term C)
    (j : J) (hn : ¬ selClean C j) :
    ∃ s, selBudget (selectorWeight I T H c) (setting C j) s + (selectorWeight I T H c-1) ≤
      paid C weight (selector j s) := by
  classical
  have hW : 2 ≤ selectorWeight I T H c := selector_positive
  have h0 := h.pair (selector j false)
  have h2 := h.selExtra j
  by_cases ha : has C (selector j false) false
  · have hs := (set_true C j).mpr ha
    by_cases hb : has C (selector j false) true
    · refine ⟨false,?_⟩
      simp only [selBudget,hs,if_true,Bool.false_eq_true,if_false,pair_paid,ha,hb,weight]
      omega
    · have hd : has C (selector j true) false := by
        by_contra hd
        exact hn (by simp [selClean,ha,hb,hd])
      refine ⟨true,?_⟩
      by_cases he : has C (selector j true) true <;>
        simp [selBudget,hs,pair_paid,hd,he,weight] <;> omega
  · exfalso
    exact hn (by simp [selClean,ha,h0.resolve_left ha,h2.resolve_left ha])

theorem signal_mem (C : Finset (Vtx I J T H c)) (j : J) (a b : Bool) (h : selClean C j) :
    signal j a b ∈ C ↔ setting C j = a := by
  have hh := set_true C j
  cases a <;> cases b <;> cases hs : setting C j <;>
    simp_all [selClean,signal]

theorem budget_cost (σ : J → Bool) (Q : T → Prop) [DecidablePred Q] :
    (∑ a : Name I J T H c, budget σ Q a) =
      Fintype.card I + 2 + Fintype.card J * (2 * selectorWeight I T H c) +
        (Fintype.card T * (Fintype.card H+1+c) +
          ∑ t : T, if Q t then 0 else Fintype.card H+1) := by
  have sj (j : J) :
      budget (I := I) (T := T) (H := H) (c := c) σ Q (selector j true) +
        budget (I := I) (T := T) (H := H) (c := c) σ Q (selector j false) = 2 * selectorWeight I T H c := by
    have hw : 2 ≤ selectorWeight I T H c := selector_positive
    cases ht : σ j <;> simp [budget,selBudget,ht] <;> omega
  have st (t : T) :
      (∑ p : Option H ⊕ Fin c, budget (I := I) σ Q (localPair t p)) =
        (Fintype.card H+1+c) + (if Q t then 0 else Fintype.card H+1) := by
    rw [Fintype.sum_sum_type,Fintype.sum_option]
    by_cases h : Q t <;> simp [budget,h,nsmul_eq_mul] <;> omega
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [st,sum_add_distrib,sj]
  simp [budget,nsmul_eq_mul,add_assoc]
  have et (t : T) :
      (if Q t then Fintype.card H+1 else (Fintype.card H+1)*2) =
        (Fintype.card H+1) + (if Q t then 0 else Fintype.card H+1) := by
    by_cases h : Q t <;> simp [h] <;> ring
  simp only [et,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  ring

def roughCost (I J T H : Type) [Fintype I] [Fintype J] [Fintype T] [Fintype H] (c : ℕ) :=
  Fintype.card I + 2 + Fintype.card J*(2*selectorWeight I T H c) +
    Fintype.card T*(Fintype.card H+1+c)

def targetCost (I J T H : Type) [Fintype I] [Fintype J] [Fintype T] [Fintype H] (c : ℕ) :=
  roughCost I J T H c + (Fintype.card T-1)*(Fintype.card H+1)

theorem sum_rough (σ : J → Bool) :
    (∑ a : Name I J T H c, budget σ (fun _ => True) a) = roughCost I J T H c := by
  rw [budget_cost]
  simp [roughCost]

theorem sum_target (σ : J → Bool) (t : T) :
    (∑ a : Name I J T H c, budget σ (fun u => u=t) a) = targetCost I J T H c := by
  rw [budget_cost]
  have he : (∑ u : T, if u=t then 0 else Fintype.card H+1) =
      (Fintype.card T-1)*(Fintype.card H+1) := by
    rw [← sum_erase_add _ _ (mem_univ t)]
    simp only [ite_true,add_zero]
    calc
      _ = ∑ _u ∈ (univ : Finset T).erase t, (Fintype.card H+1) := by
        apply sum_congr rfl
        intro u hu
        rw [if_neg (mem_erase.mp hu).1]
      _ = _ := by simp [card_erase_of_mem (mem_univ t),nsmul_eq_mul]
  rw [he]
  simp only [targetCost,roughCost,add_assoc]

theorem target_gap : targetCost I J T H c < roughCost I J T H c + (selectorWeight I T H c-1) := by
  unfold targetCost
  apply Nat.add_lt_add_left
  have h₀ := Nat.mul_le_mul_right (Fintype.card H+1) (Nat.sub_le (Fintype.card T) 1)
  have h₁ := Nat.mul_le_mul_left (Fintype.card T) (show Fintype.card H+1 ≤ 2*(Fintype.card H+1)+c by omega)
  unfold selectorWeight
  omega

theorem clean_if_bounded (C : Finset (Vtx I J T H c)) (h : Rules code base term C)
    (hc : C.sum weight ≤ targetCost I J T H c) : ∀ j, selClean C j := by
  intro j
  by_contra hn
  obtain ⟨s,hs⟩ := unclean_cost code base term C h j hn
  let a : Name I J T H c := selector j s
  let f : Name I J T H c → ℕ := budget (setting C) (fun _ => True)
  have hle : ∀ x, f x ≤ paid C weight x :=
    pay_min code base term C h _ (fun _ hu _ => (hu trivial).elim)
  have atA : f a + (selectorWeight I T H c-1) ≤ paid C weight a := hs
  have hsum : (∑ x ∈ (univ : Finset (Name I J T H c)).erase a, f x) ≤
      ∑ x ∈ (univ : Finset (Name I J T H c)).erase a, paid C weight x :=
    sum_le_sum (fun x _ => hle x)
  have htot : (∑ x, f x) + (selectorWeight I T H c-1) ≤ C.sum weight := by
    rw [paid_all,← sum_erase_add _ f (mem_univ a),← sum_erase_add _ (paid C weight) (mem_univ a),
      Nat.add_assoc]
    exact Nat.add_le_add hsum atA
  have he : (∑ x, f x) = roughCost I J T H c := sum_rough _
  exact (not_lt_of_ge ((he ▸ htot).trans hc)) target_gap

theorem point_bound (hc : Function.Injective code) (C : Finset (Vtx I J T H c))
    (h : Rules code base term C) (hn : ∀ j, selClean C j) (t : T) (ht : code t = setting C) :
    ∀ a : Name I J T H c, budget (setting C) (fun u => u=t) a ≤ paid C weight a := by
  apply pay_min code base term C h
  intro u hu b
  by_contra! hb
  apply hu
  apply hc
  funext j
  exact ((signal_mem C j (code u j) b (hn j)).mp (hb j)).symm.trans (congrFun ht.symm j)

def boundarySide (a : I → Bool) : I ⊕ Bool → Bool
  | .inl i => a i
  | .inr b => !b

def allowed (a : I → Bool) (t : T) (h : H) (b : Bool) :=
  b = boundarySide a (term t h b)

def passes (a : I → Bool) (t : T) := ∀ h, ∃ b, allowed term a t h b

def uniquePass (a : I → Bool) (t : T) := ∀ h, ∃! b, allowed term a t h b

noncomputable def covering (t : T) (a : I → Bool) (r : Fin (c+1)) : Finset (Vtx I J T H c) :=
  collect (fun (v,b) =>
    match v with
    | .inl p => b = boundarySide a p
    | .inr (.inl (j,s)) => b = if s then code t j else !code t j
    | .inr (.inr (u,.inl none)) => b = decide (u=t)
    | .inr (.inr (u,.inl (some h))) => u≠t ∨ allowed term a u h b
    | .inr (.inr (u,.inr i)) => b = decide (u=t ∧ (t=base ∨ r.val ≤ i.val)))

theorem cover_has (t : T) (a : I → Bool) (r : Fin (c+1)) (v : Name I J T H c) (b : Bool) :
    has (covering code base term t a r) v b ↔
      match v with
      | .inl p => b = boundarySide a p
      | .inr (.inl (j,s)) => b = if s then code t j else !code t j
      | .inr (.inr (u,.inl none)) => b = decide (u=t)
      | .inr (.inr (u,.inl (some h))) => u≠t ∨ allowed term a u h b
      | .inr (.inr (u,.inr i)) => b = decide (u=t ∧ (t=base ∨ r.val ≤ i.val)) :=
  collect_mem

theorem cover_signal (t : T) (a : I → Bool) (r : Fin (c+1)) (j : J) (u b : Bool) :
    signal j u b ∈ covering code base term t a r ↔ code t j = u := by
  cases u <;> cases b <;> cases h : code t j <;> simp [signal,cover_has,h]

theorem cover_rules (t : T) (a : I → Bool) (r : Fin (c+1)) (hp : passes term a t) :
    Rules code base term (covering code base term t a r) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (p | (⟨j,s⟩ | ⟨u,(o | i)⟩))
    · cases he : boundarySide a p <;> simp [cover_has,he]
    · cases s <;> cases he : code t j <;> simp [cover_has,he]
    · cases o with
      | none => by_cases hu : u=t <;> simp [cover_has,hu]
      | some h =>
        by_cases hu : u=t
        · subst u
          obtain ⟨b,hb⟩ := hp h
          cases b <;> simp [cover_has,hb]
        · simp [cover_has,hu]
    · by_cases hu : u=t ∧ (t=base ∨ r.val ≤ i.val) <;> simp [cover_has,hu]
  · intro u j hj
    have hne : u ≠ t := fun he => hj ((cover_signal code base term t a r j _ _).mpr (congrArg (fun z => code z j) he.symm))
    simp [cover_has,hne]
  · intro u h j b hj
    have hne : u ≠ t := fun he => hj ((cover_signal code base term t a r j _ _).mpr (congrArg (fun z => code z j) he.symm))
    simp [cover_has,hne]
  · intro u h b
    by_cases hu : u=t
    · subst u
      obtain ⟨b',hb'⟩ := hp h
      cases b <;> cases b' <;> simp_all [cover_has,allowed]
    · exact Or.inl (by simp [cover_has,hu])
  · intro u i j hij
    by_cases hu : u=t
    · subst u
      by_cases hb : t=base
      · simp [cover_has,hb]
      · by_cases hr : r.val ≤ i.val
        · exact Or.inr (by simp [cover_has,hb,hr.trans (show i.val ≤ j.val from hij.le)])
        · exact Or.inl (by simp [cover_has,hb,hr])
    · exact Or.inl (by simp [cover_has,hu])
  · intro u i
    by_cases hu : u=t <;> simp [cover_has,hu]
  · intro i
    by_cases hu : base=t
    · subst t
      simp [cover_has]
    · simp [cover_has,hu]
  · intro j
    cases he : code t j <;> simp [cover_has,he]

theorem unique_bool {P : Bool → Prop} (h : ∃! b, P b) : P false ↔ ¬ P true := by
  obtain ⟨b,hb,he⟩ := h
  cases b
  · exact ⟨fun _ ht => Bool.noConfusion (he true ht),fun _ => hb⟩
  · exact ⟨fun hf => Bool.noConfusion (he false hf),fun ht => (ht hb).elim⟩

theorem cover_setting (t : T) (a : I → Bool) (r : Fin (c+1)) :
    setting (covering code base term t a r) = code t := by
  funext j
  have hh := set_true (covering code base term t a r) j
  cases h₁ : code t j <;> cases h₂ : setting (covering code base term t a r) j <;>
    simp_all [cover_has]

theorem cover_cost_point (t : T) (a : I → Bool) (r : Fin (c+1)) (hp : uniquePass term a t) :
    ∀ v : Name I J T H c, paid (covering code base term t a r) weight v =
      budget (code t) (fun u => u=t) v := by
  rintro (p | (⟨j,s⟩ | ⟨u,(o | i)⟩))
  · cases p with
    | inl i => cases ha : a i <;> simp [pair_paid,cover_has,boundarySide,ha,weight,budget]
    | inr b => cases b <;> simp [pair_paid,cover_has,boundarySide,weight,budget]
  · cases s <;> cases h : code t j <;> simp [pair_paid,cover_has,h,weight,budget,selBudget]
  · cases o with
    | none => by_cases hu : u=t <;> simp [pair_paid,cover_has,weight,budget,hu]
    | some h =>
      by_cases hu : u=t
      · subst u
        have he := unique_bool (hp h)
        by_cases ha : allowed term a t h false
        · simp [pair_paid,cover_has,weight,budget,ha,he.mp ha]
        · have hb : allowed term a t h true := by simpa [ha] using he
          simp [pair_paid,cover_has,weight,budget,ha,hb]
      · simp [pair_paid,cover_has,weight,budget,hu]
  · by_cases hu : u=t ∧ (t=base ∨ r.val ≤ i.val) <;> simp [pair_paid,cover_has,weight,budget,hu]

theorem cover_cost (t : T) (a : I → Bool) (r : Fin (c+1)) (hp : uniquePass term a t) :
    (covering code base term t a r).sum weight = targetCost I J T H c := by
  rw [paid_all]
  simp_rw [cover_cost_point code base term t a r hp]
  exact sum_target _ _

theorem all_bound (hcode : Function.Bijective code) (C : Finset (Vtx I J T H c))
    (h : Rules code base term C) : targetCost I J T H c ≤ C.sum weight := by
  by_cases hw : C.sum weight ≤ targetCost I J T H c
  · have hn := clean_if_bounded code base term C h hw
    obtain ⟨t,ht⟩ := hcode.2 (setting C)
    rw [← sum_target (setting C) t,paid_all]
    exact sum_le_sum (fun v _ => point_bound code base term hcode.1 C h hn t ht v)
  · exact (Nat.lt_of_not_ge hw).le

theorem cover_opt (hcode : Function.Bijective code) (t : T) (a : I → Bool) (r : Fin (c+1))
    (hp : uniquePass term a t) : opt (graph code base term) weight (covering code base term t a r) := by
  refine ⟨(rules_iff code base term _).mpr (cover_rules code base term t a r (fun h => (hp h).exists)),
    fun C hC => ?_⟩
  rw [cover_cost code base term t a r hp]
  exact all_bound code base term hcode C ((rules_iff code base term C).mp hC)

theorem optimal_shape (hcode : Function.Bijective code) (hb : ∃ a, uniquePass term a base)
    (C : Finset (Vtx I J T H c)) (h : opt (graph code base term) weight C) :
    ∃ t : T, code t = setting C ∧ (∀ j, selClean C j) ∧
       ∀ v : Name I J T H c, paid C weight v = budget (setting C) (fun u => u=t) v := by
  obtain ⟨a,ha⟩ := hb
  let r : Fin (c+1) := ⟨0,Nat.zero_lt_succ c⟩
  have h0 := (rules_iff code base term C).mp h.1
  have hle := h.2 _ (cover_opt code base term hcode base a r ha).1
  rw [cover_cost code base term base a r ha] at hle
  have hc := clean_if_bounded code base term C h0 hle
  obtain ⟨t,ht⟩ := hcode.2 (setting C)
  refine ⟨t,ht,hc,?_⟩
  have hpoint := point_bound code base term hcode.1 C h0 hc t ht
  have hsum : (∑ v : Name I J T H c, budget (setting C) (fun u => u=t) v) = ∑ v, paid C weight v := by
    rw [sum_target,← paid_all]
    exact le_antisymm (all_bound code base term hcode C h0) hle
  intro v
  exact ((Finset.sum_eq_sum_iff_of_le (fun v _ => hpoint v)).mp hsum v (mem_univ v)).symm

theorem choice_excludes {A : Type} {C : Finset (A × Bool)} {v : A} (h : choice C v) {b : Bool}
    (hb : has C v b) : ¬ has C v (!b) := by
  cases b
  · exact h.mp hb
  · exact fun hf => h.mp hf hb

theorem choice_value {A : Type} {C : Finset (A × Bool)} {v : A} (h : choice C v) (z : Bool)
    (hz : has C v true ↔ z=true) (b : Bool) : has C v b ↔ b=z := by
  cases b <;> cases z <;> simp_all [choice]

theorem decode (hcode : Function.Bijective code) (hb : ∃ a, uniquePass term a base)
    (huq : ∀ a t, passes term a t → uniquePass term a t)
    (C : Finset (Vtx I J T H c)) (h : opt (graph code base term) weight C) (a : I → Bool)
    (ha : ∀ i, has C (bound (.inl i)) true ↔ a i=true) :
    ∃ (t : T) (r : Fin (c+1)), uniquePass term a t ∧ C = covering code base term t a r := by
  classical
  obtain ⟨t,ht, hclean,hpay⟩ := optimal_shape code base term hcode hb C h
  rw [← ht] at hpay
  have hR := (rules_iff code base term C).mp h.1
  have bm (p : I ⊕ Bool) (b : Bool) : has C (bound p) b ↔ b=boundarySide a p := by
    cases p with
    | inl i =>
      have hi := (pair_cost (w := weight) (hR.pair (bound (.inl i))) rfl rfl Nat.zero_lt_one).2.mp
        (hpay (bound (.inl i)))
      exact choice_value hi (a i) (ha i) b
    | inr z =>
      have hz := (pair_asym (w := weight) (hR.pair (bound (.inr z))) (s := z)
        (by simp [weight]) (by cases z <;> rfl)).2.1.mp (hpay (bound (.inr z)))
      cases z <;> cases b <;> simp_all [boundarySide]
  have sl (j : J) (s b : Bool) :
      has C (selector j s) b ↔ b=(if s then code t j else !code t j) := by
    have ha' : has C (selector j false) false ↔ code t j=true := by
      rw [ht]
      exact (set_true C j).symm
    have hg := hclean j
    have hp := hpay (selector j true)
    have hp' := hR.pair (selector j true)
    cases hs : code t j
    · have h0 : ¬ has C (selector j false) false := fun h0 => Bool.noConfusion (hs ▸ ha'.mp h0)
      have h1 := hg.1.mpr h0
      have h2 := hg.2.mpr h0
      have h3 : ¬ has C (selector j true) true := by
        intro hh
        simp [pair_paid,h2,hh,weight,budget,selBudget,hs] at hp
      cases s <;> cases b <;> simp [hs,h0,h1,h2,h3]
    · have h0 := ha'.mpr hs
      have h1 : ¬ has C (selector j false) true := fun z => hg.1.mp z h0
      have h2 : ¬ has C (selector j true) false := fun z => hg.2.mp z h0
      have h3 := hp'.resolve_left h2
      cases s <;> cases b <;> simp [hs,h0,h1,h2,h3]
  have miss (u : T) (hne : u≠t) (b : Bool) : ∃ j, signal j (code u j) b ∉ C := by
    by_contra! hh
    exact hne (hcode.1 (funext (fun j =>
      ((signal_mem C j (code u j) b (hclean j)).mp (hh j)).symm.trans (congrFun ht.symm j))))
  have gm (u : T) (b : Bool) : has C (guard u) b ↔ b=decide (u=t) := by
    have he := hpay (guard u)
    have hh := pair_asym (w := weight) (hR.pair (guard u)) (s := false) rfl rfl
    by_cases hEq : u=t
    · subst u
      have ⟨ha,hb⟩ := hh.2.1.mp (by simpa [budget] using he)
      change has C (guard t) true at hb
      cases b <;> simp [ha,hb]
    · obtain ⟨j,hj⟩ := miss u hEq false
      have ha := hR.missGuard u j hj
      have hb := (hh.2.2.2 ha).mp (by simpa [budget,hEq] using he)
      change ¬ has C (guard u) true at hb
      cases b <;> simp [hEq,ha,hb]
  have tc (h : H) : choice C (test t h) := by
    apply (pair_cost (w := weight) (x := 1) (hR.pair (test t h)) rfl rfl Nat.zero_lt_one).2.mp
    simpa [budget] using hpay (test t h)
  have test_sound (h : H) (b : Bool) (hC : has C (test t h) b) : allowed term a t h b :=
    (bm _ _).mp ((hR.boundary t h b).resolve_left (choice_excludes (tc h) hC))
  have pass : uniquePass term a t := huq a t (fun h => by
    rcases hR.pair (test t h) with hf | hr
    · exact ⟨false,test_sound h false hf⟩
    · exact ⟨true,test_sound h true hr⟩)
  have tm (u : T) (h : H) (b : Bool) :
      has C (test u h) b ↔ u≠t ∨ allowed term a u h b := by
    by_cases hEq : u=t
    · subst u
      refine ⟨fun hh => Or.inr (test_sound h b hh), ?_⟩
      intro hh
      have hA := hh.resolve_left (not_not.mpr rfl)
      obtain ⟨z,hz,_⟩ := chosen_once (tc h)
      have he := (pass h).unique (test_sound h z hz) hA
      simpa [he] using hz
    · obtain ⟨j,hj⟩ := miss u hEq b
      exact ⟨fun _ => Or.inl hEq,fun _ => hR.missTest u h j b hj⟩
  have stripChoice (u : T) (i : Fin c) : choice C (strip u i) :=
    (pair_cost (w := weight) (hR.pair (strip u i)) rfl rfl Nat.zero_lt_one).2.mp (hpay (strip u i))
  let f (i : Fin c) := decide (has C (strip t i) false)
  have hf (i : Fin c) : f i=true ↔ has C (strip t i) false := by simp [f]
  have hmono (i j : Fin c) (hij : i<j) (hj : f j=true) : f i=true :=
    (hf i).mpr ((hR.chain t i j hij).resolve_right (choice_excludes (stripChoice t j) ((hf j).mp hj)))
  obtain ⟨r,hr⟩ := chain_enum f hmono
  have stripMem (u : T) (i : Fin c) (b : Bool) :
      has C (strip u i) b ↔ b=decide (u=t ∧ (t=base ∨ r.val ≤ i.val)) := by
    by_cases hut : u=t
    · subst u
      by_cases htb : t=base
      · have hf' : ¬ has C (guard base) false := by rw [gm]; simp [htb]
        have ht' := (hR.baseFixed i).resolve_left hf'
        have hf'' := choice_excludes (stripChoice t i) (htb ▸ ht')
        cases b <;> simp_all
      · have hFalse : has C (strip t i) false ↔ i.val<r.val := (hf i).symm.trans (hr i)
        have hh : has C (strip t i) false ↔ ¬ has C (strip t i) true := stripChoice t i
        have hTrue : has C (strip t i) true ↔ r.val ≤ i.val :=
          (not_not.symm.trans (not_congr hh.symm)).trans ((not_congr hFalse).trans Nat.not_lt)
        cases b <;> simp [htb,hFalse,hTrue,Nat.not_le]
    · have hg : ¬ has C (guard u) true := by rw [gm]; simp [hut]
      have hf' := (hR.quiet u i).resolve_left hg
      have ht' := choice_excludes (stripChoice u i) hf'
      change ¬ has C (strip u i) true at ht'
      cases b <;> simp [hut,hf',ht']
  refine ⟨t,r,pass,?_⟩
  apply Finset.ext
  rintro ⟨v,b⟩
  change has C v b ↔ has (covering code base term t a r) v b
  rw [cover_has code base term]
  rcases v with p | (⟨j,s⟩ | ⟨u,(o | i)⟩)
  · exact bm p b
  · exact sl j s b
  · cases o
    · exact gm u b
    · exact tm u _ b
  · exact stripMem u i b

theorem cover_base_eq (a : I → Bool) (r r' : Fin (c+1)) :
    covering code base term base a r = covering code base term base a r' := by
  ext ⟨v,b⟩
  simp only [cover_has]
  rcases v with p | (j | ⟨u,(o | i)⟩)
  · rfl
  · rfl
  · cases o <;> rfl
  · simp

theorem cover_branch_inj (a : I → Bool) (t : T) (hne : t≠base) :
    Function.Injective (covering code base term t a (c := c)) := by
  intro r s he
  apply chain_unique
  intro i
  have hh (x) : has (covering code base term t a x) (strip t i) false ↔ i.val<x.val := by
    simp [cover_has,hne,Nat.not_le]
  exact (hh r).symm.trans (he ▸ hh s)

end Gadget

section Ports

variable {k b : ℕ} {J T H : Type} {c : ℕ}

def portSide (σ : Fin b → Bool) (p : Pin k b) : Bool :=
  if p.2 then !σ p.1.2 else σ p.1.2

def ports (σ : Fin b → Bool) (p : Pin k b) : Vtx (Bit k b) J T H c :=
  (bound (.inl p.1),portSide σ p)

theorem ports_inj (σ : Fin b → Bool) :
    Function.Injective (ports (k := k) (J := J) (T := T) (H := H) (c := c) σ) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have hi : i=j := Sum.inl.inj (Sum.inl.inj (congrArg Prod.fst h))
  subst j
  have hv := congrArg Prod.snd h
  change (if x then !σ i.2 else σ i.2) = (if y then !σ i.2 else σ i.2) at hv
  have he : x=y := by
    cases x <;> cases y <;> cases hσ : σ i.2 <;> simp_all
  rw [he]

def bitsFor (σ : Fin b → Bool) (X : Mask k b) (i : Bit k b) :=
  if (i,true) ∈ X then σ i.2 else !σ i.2

def bitTrue (σ : Fin b → Bool) (a : Bit k b → Bool) (i : Fin k) (j : Fin b) :=
  a (i,j) = σ j

theorem bits_true (σ : Fin b → Bool) (X : Mask k b) (i : Fin k) (j : Fin b) :
    bitTrue σ (bitsFor σ X) i j ↔ ((i,j),true) ∈ X := by
  by_cases h : ((i,j),true) ∈ X <;> cases hs : σ j <;> simp [bitTrue,bitsFor,h,hs]

theorem true_ex (σ : Fin b → Bool) (X : Mask k b) :
    heavy X ↔ ∀ i : Fin k, ∃! j, bitTrue σ (bitsFor σ X) i j := by
  classical
  constructor
  · intro h i
    obtain ⟨j,he⟩ := card_eq_one.mp (h i)
    have hh (l : Fin b) : bitTrue σ (bitsFor σ X) i l ↔ l=j := by
      rw [bits_true,← mem_singleton,← he,mem_filter]
      simp
    exact ⟨j,(hh j).mpr rfl,fun l hl => (hh l).mp hl⟩
  · intro h i
    obtain ⟨j,hj,hu⟩ := h i
    apply card_eq_one.mpr
    refine ⟨j,?_⟩
    ext l
    simp only [mem_filter,mem_univ,true_and,mem_singleton,← bits_true σ]
    exact ⟨fun hl => hu l hl,fun hl => hl ▸ hj⟩

variable [Fintype J] [Fintype T] [Fintype H] [DecidableEq J] [DecidableEq T] [DecidableEq H]
  (code : T → J → Bool) (base : T) (term : T → H → Bool → Bit k b ⊕ Bool)
  (σ : Fin b → Bool)

set_option synthInstance.maxSize 8192 in
theorem cover_omits (X : Mask k b) (hl : legal X) (t : T) (r : Fin (c+1)) :
    omitted (ports σ) (covering code base term t (bitsFor σ X) r)=X := by
  ext ⟨i,z⟩
  have hh := hl i
  cases z <;> by_cases h : (i,true) ∈ X <;> cases hs : σ i.2 <;>
    simp_all [omitted,ports,cover_has,boundarySide,portSide,bitsFor]

set_option synthInstance.maxSize 8192 in
theorem family_port_choice (hcode : Function.Bijective code)
    (hb : ∀ a, uniquePass term a base) (X : Mask k b) (C : Finset (Vtx (Bit k b) J T H c))
    (hC : C ∈ family (graph code base term) (ports σ) weight X) :
    ∀ i : Bit k b, choice C (bound (.inl i)) := by
  obtain ⟨ho,_⟩ := collect_mem.mp hC
  obtain ⟨t,_,_,hp⟩ := optimal_shape code base term hcode ⟨fun _ => false,hb _⟩ C ho
  intro i
  have tmp := ((rules_iff code base term C).mp ho.1).pair (bound (.inl i))
  exact (pair_cost (x := 1) (w := weight) tmp rfl rfl Nat.zero_lt_one).2.mp (hp (bound (.inl i)))

set_option synthInstance.maxSize 8192 in
theorem family_legal (hcode : Function.Bijective code)
    (hb : ∀ a, uniquePass term a base) (X : Mask k b) (C : Finset (Vtx (Bit k b) J T H c))
    (hC : C ∈ family (graph code base term) (ports σ) weight X) : legal X := by
  have hc := family_port_choice code base term σ hcode hb X C hC
  obtain ⟨_,ho⟩ := collect_mem.mp hC
  rw [← ho]
  intro i
  have hi := hc i
  unfold choice at hi
  have hm (z : Bool) : (i,z) ∈ omitted (ports σ) C ↔
      ¬ has C (bound (.inl i)) (portSide σ (i,z)) := by
    unfold omitted
    rw [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩
  rw [hm true,not_congr (hm false)]
  cases hs : σ i.2 <;> simp [portSide,hs] <;> tauto

set_option synthInstance.maxSize 8192 in
theorem family_enum (hcode : Function.Bijective code)
    (hb : ∀ a, uniquePass term a base) (huq : ∀ a t, passes term a t → uniquePass term a t)
    (X : Mask k b) (hl : legal X) (C : Finset (Vtx (Bit k b) J T H c)) :
    C ∈ family (graph code base term) (ports σ) weight X ↔
      ∃ (t : T) (r : Fin (c+1)), uniquePass term (bitsFor σ X) t ∧
         C = covering code base term t (bitsFor σ X) r := by
  constructor
  · intro hC
    have hsel := family_port_choice code base term σ hcode hb X C hC
    obtain ⟨hp,hX⟩ := collect_mem.mp hC
    apply decode code base term hcode ⟨fun _ => false,hb _⟩ huq C hp
    intro i
    have ht : (i,true) ∈ X ↔ ¬ (ports (J := J) (T := T) (H := H) (c := c) σ (i,true)) ∈ C := by
      rw [← hX]
      simp [omitted]
    have hv := hsel i
    unfold choice at hv
    cases hs : σ i.2 <;> simp [bitsFor,hs] <;>
      simp [ports,portSide,hs] at ht <;> tauto
  · rintro ⟨t,r,hv,rfl⟩
    exact collect_mem.mpr ⟨cover_opt code base term hcode t _ r hv,
      cover_omits code base term σ X hl t r⟩

set_option synthInstance.maxSize 8192 in
theorem count_families (hcode : Function.Bijective code)
    (hb : ∀ a, uniquePass term a base) (huq : ∀ a t, passes term a t → uniquePass term a t)
    (hYes : ∀ X : Mask k b, heavy X →
      ∃! t : T, t≠base ∧ uniquePass term (bitsFor σ X) t)
    (hNo : ∀ X : Mask k b, ¬heavy X →
      ∀ t : T, uniquePass term (bitsFor σ X) t → t=base)
    (X : Mask k b) :
    (family (graph (c := c) code base term) (ports σ) weight X).card = need X (c+2) := by
  classical
  let a := bitsFor σ X
  let r₀ : Fin (c+1) := ⟨0,Nat.zero_lt_succ c⟩
  let U : Finset (Finset (Vtx (Bit k b) J T H c)) :=
    family (graph code base term) (ports σ) weight X
  let A := covering code base term base a r₀
  change U.card = _
  by_cases hl : legal X
  · have hm (C : Finset (Vtx (Bit k b) J T H c)) :
        C ∈ U ↔ ∃ (t : T) (r : Fin (c+1)), uniquePass term a t ∧
          C = covering code base term t a r :=
      family_enum code base term σ hcode hb huq X hl C
    by_cases hh : heavy X
    · obtain ⟨t,⟨ht,htv⟩,hu⟩ := hYes X hh
      let B : Finset (Finset (Vtx (Bit k b) J T H c)) := univ.image (covering code base term t a)
      have e : U = insert A B := by
        ext C
        rw [hm,mem_insert]
        constructor
        · rintro ⟨u,r,hp,rfl⟩
          by_cases he : u=base
          · subst u
            exact Or.inl (cover_base_eq code base term a r r₀)
          · have he' := hu u ⟨he,hp⟩
            subst u
            exact Or.inr (mem_image.mpr ⟨r,mem_univ _,rfl⟩)
        · rintro (he | he)
          · exact ⟨base,r₀,hb a,he⟩
          · obtain ⟨r,_,hr⟩ := mem_image.mp he
            exact ⟨t,r,htv,hr.symm⟩
      have hA : A ∉ B := by
        intro h
        obtain ⟨r,_,he⟩ := mem_image.mp h
        have eqCode : code t = code base := (cover_setting code base term t a r).symm.trans
          ((congrArg setting he).trans (cover_setting code base term base a r₀))
        exact ht (hcode.1 eqCode)
      rw [e,card_insert_of_notMem hA,card_image_of_injective _ (cover_branch_inj code base term a t ht)]
      simp [need,hl,hh,Nat.add_assoc]
    · have e : U = {A} := by
        ext C
        rw [hm,mem_singleton]
        constructor
        · rintro ⟨u,r,hp,rfl⟩
          have he := hNo X hh u hp
          subst u
          exact cover_base_eq code base term a r r₀
        · intro he
          exact ⟨base,r₀,hb a,he⟩
      simp [e,need,hl,hh]
  · have he : U = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun C hc => hl (family_legal code base term σ hcode hb X C hc))
    simp [he,need,hl]

end Ports

section BlockTests

variable {k b : ℕ}

abbrev PairIndex (b : ℕ) := Fin ((b+1)/2)
abbrev Group (k b : ℕ) := Fin k → PairIndex b
abbrev Tests (k b : ℕ) := Bit k b ⊕ (Fin k × Bool)

def parity (j : Fin b) : Bool := decide (j.val % 2 = 1)
def groupOf (j : Fin b) : PairIndex b := ⟨j.val/2,by have := j.isLt; omega⟩
def first (g : PairIndex b) : Fin b := ⟨2*g.val,by have := g.isLt; omega⟩
def second (g : PairIndex b) (h : 2*g.val+1 < b) : Fin b := ⟨2*g.val+1,h⟩

theorem group_first (g : PairIndex b) : groupOf (first g) = g := by
  apply Fin.ext
  change 2*g.val/2 = g.val
  omega

theorem group_second (g : PairIndex b) (h : 2*g.val+1<b) : groupOf (second g h) = g := by
  apply Fin.ext
  change (2*g.val+1)/2 = g.val
  omega

theorem parity_first (g : PairIndex b) : parity (first g)=false := by
  have hn : ¬ (2*g.val)%2=1 := by omega
  simp [parity,first,hn]

theorem parity_second (g : PairIndex b) (h) : parity (second g h)=true := by
  have hn : (2*g.val+1)%2=1 := by omega
  simp [parity,second,hn]

theorem first_ne_second (g : PairIndex b) (h) : first g ≠ second g h := by
  intro he
  have := congrArg Fin.val he
  change 2*g.val = 2*g.val+1 at this
  omega

theorem group_slots (j : Fin b) (g : PairIndex b) (he : groupOf j=g) :
    if h : 2*g.val+1<b then j=first g ∨ j=second g h else j=first g := by
  have hh : j.val/2=g.val := congrArg Fin.val he
  have hj := j.isLt
  by_cases hz : 2*g.val+1<b
  · rw [dif_pos hz]
    by_cases h' : j.val=2*g.val
    · exact Or.inl (Fin.ext h')
    · exact Or.inr (Fin.ext (show j.val=2*g.val+1 by omega))
  · rw [dif_neg hz]
    exact Fin.ext (show j.val=2*g.val by omega)

theorem bool_some (P : Bool → Prop) : (∃ b, P b) ↔ P false ∨ P true := by
  constructor
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

theorem bool_all (P : Bool → Prop) : (∀ b, P b) ↔ P false ∧ P true := by
  exact ⟨fun h => ⟨h false,h true⟩,fun h b => by cases b; exact h.1; exact h.2⟩

theorem bool_eq_one (P : Bool → Prop) :
    (∃! b, P b) ↔ (P false ∧ ¬ P true) ∨ (P true ∧ ¬ P false) := by
  constructor
  · intro h
    have he := unique_bool h
    rcases (bool_some _).mp h.exists with h₀ | h₁
    · exact Or.inl ⟨h₀,he.mp h₀⟩
    · exact Or.inr ⟨h₁,fun hf => he.mp hf h₁⟩
  · rintro (⟨h₀,h₁⟩ | ⟨h₀,h₁⟩)
    · exact ⟨false,h₀,fun b hb => by cases b; rfl; exact (h₁ hb).elim⟩
    · exact ⟨true,h₀,fun b hb => by cases b; exact (h₁ hb).elim; rfl⟩

def pairTerm (i : Fin k) (g : PairIndex b) (f z : Bool) : Bit k b ⊕ Bool :=
  if h : 2*g.val+1<b then
    .inl (i, if z = !f then first g else second g h)
  else if f then
    if z = false then .inl (i,first g) else .inr z
  else .inr false

def groupTerm (g : Group k b) (p : Tests k b) (z : Bool) : Bit k b ⊕ Bool :=
  match p with
  | .inl (i,j) =>
    if groupOf j = g i then .inr false
    else if z = !parity j then .inl (i,j) else .inr z
  | .inr (i,f) => pairTerm i (g i) f z

def paired (a : Bit k b → Bool) (i : Fin k) (g : PairIndex b) : Prop :=
  if h : 2*g.val+1<b then a (i,first g)=a (i,second g h) else a (i,first g)=false

theorem pair_test_iff (a : Bit k b → Bool) (i : Fin k) (g : PairIndex b) :
    (∀ f, ∃ z, z=boundarySide a (pairTerm i g f z)) ↔ paired a i g := by
  by_cases h : 2*g.val+1<b
  · cases he : a (i,first g) <;> cases ho : a (i,second g h) <;>
      simp [bool_all,bool_some,paired,pairTerm,boundarySide,h,he,ho]
  · cases he : a (i,first g) <;>
      simp [bool_all,bool_some,paired,pairTerm,boundarySide,h,he]

theorem pair_test_one (a : Bit k b → Bool) (i : Fin k) (g : PairIndex b)
    (hp : paired a i g) (f : Bool) : ∃! z, z=boundarySide a (pairTerm i g f z) := by
  by_cases h : 2*g.val+1<b
  · have hEq : a (i,first g)=a (i,second g h) := by simpa [paired,h] using hp
    cases f <;> cases he : a (i,first g) <;>
      have ho := hEq.symm.trans he <;>
      simp [bool_eq_one,pairTerm,boundarySide,h,he,ho]
  · have he : a (i,first g)=false := by simpa [paired,h] using hp
    cases f <;> simp [bool_eq_one,pairTerm,boundarySide,h,he]

theorem unit_test_off (a : Bit k b → Bool) (i : Fin k) (j : Fin b) (g : Group k b)
    (hn : groupOf j ≠ g i) :
    (∃ z, allowed groupTerm a g (.inl (i,j)) z) ↔ ¬ bitTrue parity a i j := by
  cases hp : parity j <;> cases he : a (i,j) <;>
    simp [bool_some,allowed,groupTerm,boundarySide,hn,hp,he,bitTrue]

theorem unit_test_off_one (a : Bit k b → Bool) (i : Fin k) (j : Fin b) (g : Group k b)
    (hn : groupOf j ≠ g i) (ht : ¬ bitTrue parity a i j) :
    ∃! z, allowed groupTerm a g (.inl (i,j)) z := by
  cases hp : parity j <;> cases he : a (i,j) <;>
    simp_all [bool_eq_one,allowed,groupTerm,boundarySide,hn,hp,he,bitTrue]

theorem unit_test_on (a : Bit k b → Bool) (i : Fin k) (j : Fin b) (g : Group k b)
    (he : groupOf j = g i) : ∃! z, allowed groupTerm a g (.inl (i,j)) z := by
  simp [bool_eq_one,allowed,groupTerm,boundarySide,he]

def groupGood (a : Bit k b → Bool) (g : Group k b) :=
  ∀ i, (∀ j, groupOf j ≠ g i → ¬ bitTrue parity a i j) ∧ paired a i (g i)

theorem group_pass_iff (a : Bit k b → Bool) (g : Group k b) :
    passes groupTerm a g ↔ groupGood a g := by
  constructor
  · intro h i
    exact ⟨fun j hn => (unit_test_off a i j g hn).mp (h (.inl (i,j))),
      (pair_test_iff a i (g i)).mp (fun f => h (.inr (i,f)))⟩
  · intro h
    rintro (⟨i,j⟩ | ⟨i,f⟩)
    · by_cases he : groupOf j=g i
      · exact (unit_test_on a i j g he).exists
      · exact (unit_test_off a i j g he).mpr ((h i).1 j he)
    · exact ((pair_test_iff a i (g i)).mpr (h i).2) f

theorem group_pass_unique (a : Bit k b → Bool) (g : Group k b) (hq : passes groupTerm a g) :
    uniquePass groupTerm a g := by
  have h := (group_pass_iff a g).mp hq
  rintro (⟨i,j⟩ | ⟨i,f⟩)
  · by_cases he : groupOf j=g i
    · exact unit_test_on a i j g he
    · exact unit_test_off_one a i j g he ((h i).1 j he)
  · exact pair_test_one a i (g i) (h i).2 f

def matchWord (a : Bit k b → Bool) (g : Group k b) :=
  ∀ i, ∃ j : Fin b, groupOf j=g i ∧ ∀ l, bitTrue parity a i l ↔ l=j

theorem good_matches (a : Bit k b → Bool) (G : Group k b) :
    groupGood a G ↔ matchWord a G := by
  classical
  constructor
  · intro h i
    let g := G i
    obtain ⟨hx,hy⟩ := h i
    have hslot (l : Fin b) (hl : bitTrue parity a i l) : groupOf l=g :=
      by_contra (fun hne => hx l hne hl)
    by_cases ho : 2*g.val+1<b
    · have hb : a (i,first g)=a (i,second g ho) := by simpa [paired,g,ho] using hy
      have hn := first_ne_second g ho
      cases he : a (i,first g)
      · have hs := hb.symm.trans he
        refine ⟨first g,group_first g,fun l => ⟨?_,?_⟩⟩
        · intro hl
          have hh := group_slots l g (hslot l hl)
          rw [dif_pos ho] at hh
          rcases hh with h0 | rfl
          · exact h0
          · simp [bitTrue,parity_second,hs] at hl
        · rintro rfl
          simp [bitTrue,parity_first,he]
      · have hs := hb.symm.trans he
        refine ⟨second g ho,group_second g ho,fun l => ⟨?_,?_⟩⟩
        · intro hl
          have hh := group_slots l g (hslot l hl)
          rw [dif_pos ho] at hh
          rcases hh with rfl | h1
          · simp [bitTrue,parity_first,he] at hl
          · exact h1
        · rintro rfl
          simp [bitTrue,parity_second,hs]
    · have he : a (i,first g)=false := by simpa [paired,g,ho] using hy
      refine ⟨first g,group_first g,fun l => ⟨?_,?_⟩⟩
      · intro hl
        have hh := group_slots l g (hslot l hl)
        rwa [dif_neg ho] at hh
      · rintro rfl
        simp [bitTrue,parity_first,he]
  · intro h i
    let g := G i
    obtain ⟨j,hj,hu⟩ := h i
    refine ⟨fun l hne hl => hne (((hu l).mp hl).symm ▸ hj),?_⟩
    change paired a i g
    have hslot := group_slots j g hj
    have hev := hu (first g)
    simp only [bitTrue,parity_first] at hev
    unfold paired
    by_cases ho : 2*g.val+1<b
    · rw [dif_pos ho] at hslot ⊢
      have hn := first_ne_second g ho
      have hod := hu (second g ho)
      simp only [bitTrue,parity_second] at hod
      rcases hslot with h₀ | h₁
      · have he := hev.mpr h₀.symm
        have hn' : a (i,second g ho) ≠ true := fun x => hn ((hod.mp x).trans h₀).symm
        cases hs : a (i,second g ho) <;> simp_all
      · have hs := hod.mpr h₁.symm
        have hn' : a (i,first g) ≠ false := fun x => hn ((hev.mp x).trans h₁)
        cases he : a (i,first g) <;> simp_all
    · rw [dif_neg ho] at hslot ⊢
      exact hev.mpr hslot.symm

end BlockTests

section Realization

variable {k b : ℕ} {T : Type} (embed : Option (Group k b) ↪ T)

noncomputable def branchKind (t : T) : Option (Option (Group k b)) := by
  classical
  exact if h : ∃ g, embed g=t then some h.choose else none

theorem branch_kind (t : T) (g : Option (Group k b)) :
    branchKind embed t = some g ↔ embed g=t := by
  classical
  by_cases h : ∃ u, embed u=t
  · rw [branchKind,dif_pos h,Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,fun he => embed.injective (h.choose_spec.trans he.symm)⟩
  · simp [branchKind,h]
    exact fun he => h ⟨g,he⟩

noncomputable def branchTerm (t : T) (h : Tests k b) (z : Bool) : Bit k b ⊕ Bool :=
  match branchKind embed t with
  | none => .inr z
  | some none => .inr false
  | some (some g) => groupTerm g h z

theorem branch_base (a : Bit k b → Bool) : uniquePass (branchTerm embed) a (embed none) := by
  have he := (branch_kind embed (embed none) none).mpr rfl
  intro h
  simp [bool_eq_one,allowed,branchTerm,he,boundarySide]

theorem branch_pass (hk : 0<k) (a : Bit k b → Bool) (t : T) :
    passes (branchTerm embed) a t ↔
      match branchKind embed t with
      | none => False
      | some none => True
      | some (some g) => matchWord a g := by
  cases he : branchKind embed t with
  | none =>
    refine ⟨?_,False.elim⟩
    intro h
    obtain ⟨z,hz⟩ := h (.inr (⟨0,hk⟩,false))
    cases z <;> simp [allowed,branchTerm,he,boundarySide] at hz
  | some u =>
    cases u with
    | none =>
      refine ⟨fun _ => trivial,fun _ h => ⟨true,?_⟩⟩
      simp [allowed,branchTerm,he,boundarySide]
    | some g =>
      have hh : passes (branchTerm embed) a t ↔ passes groupTerm a g := by
        simp only [passes,allowed,branchTerm,he]
      exact hh.trans ((group_pass_iff a g).trans (good_matches a g))

theorem branch_unique (hk : 0<k) (a : Bit k b → Bool) (t : T)
    (hp : passes (branchTerm embed) a t) : uniquePass (branchTerm embed) a t := by
  have hh := (branch_pass embed hk a t).mp hp
  cases he : branchKind embed t with
  | none => rw [he] at hh; exact False.elim hh
  | some u =>
    cases u with
    | none =>
      have et := (branch_kind embed t none).mp he
      rw [← et]
      exact branch_base embed a
    | some g =>
      have hp' : passes groupTerm a g := by
        simpa only [passes,allowed,branchTerm,he] using hp
      simpa only [uniquePass,allowed,branchTerm,he] using group_pass_unique a g hp'

theorem more_iff (hk : 0<k) (a : Bit k b → Bool) (t : T) :
    (t ≠ embed none ∧ uniquePass (branchTerm embed) a t) ↔
      ∃ g, matchWord a g ∧ t = embed (some g) := by
  constructor
  · rintro ⟨hne,hp⟩
    have hh := (branch_pass embed hk a t).mp (fun v => (hp v).exists)
    cases he : branchKind embed t with
    | none => rw [he] at hh; exact False.elim hh
    | some u =>
      cases u with
      | none => exact (hne ((branch_kind embed t none).mp he).symm).elim
      | some g => exact ⟨g,by simpa [he] using hh,((branch_kind embed t (some g)).mp he).symm⟩
  · rintro ⟨g,hg,rfl⟩
    have he := (branch_kind embed (embed (some g)) (some g)).mpr rfl
    refine ⟨fun eq => ?_,branch_unique embed hk a _ ?_⟩
    · have h' : some g = (none : Option (Group k b)) := embed.injective eq
      cases h'
    · exact (branch_pass embed hk a _).mpr (by simpa [he] using hg)

theorem matching_groups (a : Bit k b → Bool) :
    (∀ i : Fin k, ∃! j, bitTrue parity a i j) ↔ ∃! g, matchWord a g := by
  classical
  constructor
  · intro h
    let g : Group k b := fun i => groupOf (h i).choose
    refine ⟨g,fun i => ?_,fun g' hg' => ?_⟩
    · obtain ⟨hj,huniq⟩ := (h i).choose_spec
      exact ⟨_,rfl,fun j => ⟨huniq j,fun he => he ▸ hj⟩⟩
    · funext i
      obtain ⟨j,hj,hU⟩ := hg' i
      have he := (h i).unique ((hU j).mpr rfl) (h i).choose_spec.1
      exact hj.symm.trans (congrArg groupOf he)
  · rintro ⟨g,hg,_⟩ i
    obtain ⟨j,_,h⟩ := hg i
    exact ⟨j,(h j).mpr rfl,fun l hl => (h l).mp hl⟩

set_option synthInstance.maxSize 8192 in
theorem enough_branches {M d : ℕ} (hk : 0 < k) (hM : 2 ≤ M)
    (hc : ((b+1)/2)^k+1 ≤ 2^d) : Realizes k b M d := by
  classical
  let J := Fin d
  let T := J → Bool
  let H := Tests k b
  let c := M-2
  have hCard : Fintype.card (Option (Group k b)) ≤ Fintype.card T := by
    simpa [T,J,Fintype.card_fun,Fintype.card_option] using hc
  let em : Option (Group k b) ↪ T :=
    (Fintype.equivFin _).toEmbedding.trans
      ((Fin.castLEEmb hCard).trans (Fintype.equivFin T).symm.toEmbedding)
  let base := em none
  let code : T → J → Bool := id
  let term : T → H → Bool → Bit k b ⊕ Bool := branchTerm em
  have cb : c+2=M := by omega
  have hcode : Function.Bijective code := Function.bijective_id
  have hBase (a : Bit k b → Bool) : uniquePass term a base := branch_base em a
  have hn (X : Mask k b) (hX : ¬ heavy X) (t : T) (h : uniquePass term (bitsFor parity X) t) :
      t=base := by
    by_contra hne
    obtain ⟨g,hg,_⟩ := (more_iff em hk _ t).mp ⟨hne,h⟩
    apply hX
    apply (true_ex parity X).mpr
    intro i
    obtain ⟨j,_,h⟩ := hg i
    exact ⟨j,(h j).mpr rfl,fun l hl => (h l).mp hl⟩
  have hy (X : Mask k b) (hX : heavy X) :
      ∃! t : T, t≠base ∧ uniquePass term (bitsFor parity X) t := by
    obtain ⟨g,hg,hu⟩ := (matching_groups _).mp ((true_ex parity X).mp hX)
    refine ⟨em (some g),(more_iff em hk _ _).mpr ⟨g,hg,rfl⟩,?_⟩
    intro t ht
    obtain ⟨g',hm,rfl⟩ := (more_iff em hk _ _).mp ht
    exact congrArg (fun v => em (some v)) (hu g' hm)
  refine transfer (graph (c := c) code base term) (ports parity) weight (selectors false)
    (collect (sideIs false)) M d (ports_inj parity) (fun ⟨i,z⟩ => rfl)
    (no_loop code base term) (by rw [selectors_size]; exact le_of_eq (Fintype.card_fin _))
    (graph_bip code base term) ?_
  intro X
  rw [← cb]
  exact count_families code base term parity hcode hBase (branch_unique em hk) hy hn X

set_option synthInstance.maxSize 8192 in
theorem single_branch (k b : ℕ) : Realizes k b 1 0 := by
  classical
  let J := Fin 0
  let T := J → Bool
  let H := Unit
  let code : T → J → Bool := id
  let base : T := fun j => Fin.elim0 j
  let term : T → H → Bool → Bit k b ⊕ Bool := fun _ _ _ => .inr false
  let σ : Fin b → Bool := fun _ => false
  have hcode : Function.Bijective code := Function.bijective_id
  have hBase (a : Bit k b → Bool) (t : T) : uniquePass term a t := by
    intro h
    simp [bool_eq_one,allowed,term,boundarySide]
  have sub (t : T) : t=base := funext (fun j => Fin.elim0 j)
  refine transfer (graph (c := 0) code base term) (ports σ) weight (selectors false)
    (collect (sideIs false)) 1 0 (ports_inj σ) (fun ⟨i,z⟩ => rfl)
    (no_loop code base term) (by rw [selectors_size]; exact le_of_eq (Fintype.card_fin _))
    (graph_bip code base term) ?_
  intro X
  let U := family (graph (c := 0) code base term) (ports σ) weight X
  let A := covering code base term base (bitsFor σ X) (0 : Fin (0+1))
  change U.card = _
  by_cases hL : legal X
  · have hh : U = {A} := by
      ext C
      rw [family_enum code base term σ hcode (fun a => hBase a base) (fun a t _ => hBase a t) X hL,
        mem_singleton]
      constructor
      · rintro ⟨t,r,_,rfl⟩
        rw [sub t]
        exact cover_base_eq code base term _ r _
      · intro h
        exact ⟨base,0,hBase _ _,h⟩
    simp [hh,need,hL]
  · have hh : U=∅ := eq_empty_iff_forall_notMem.mpr (fun C h =>
      hL (family_legal code base term σ hcode (fun a => hBase a base) X C h))
    simp [hh,need,hL]

end Realization

theorem twice_choose (n : ℕ) : 2*n.choose 2 = n*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.mul_add,ih]
    cases n with
    | zero => rfl
    | succ n =>
      change 2*(n+1) + (n+1)*n = (n+2)*(n+1)
      ring

theorem tight {B C M : ℕ} (hM : 2 ≤ M) (hc : C ≤ M*(M-1)+2)
    (h : C ≤ B ∨ C*(M.choose 2) ≤ B.choose 2) : C ≤ B := by
  by_contra! hn
  have hh := h.resolve_left (Nat.not_le.mpr hn)
  have e₀ : B*(B-1) ≤ (C-1)*(C-2) := Nat.mul_le_mul (by omega) (by omega)
  have e₁ : (C-1)*(C-2) ≤ (C-1)*(M*(M-1)) := Nat.mul_le_mul_left _ (by omega)
  have hpos : 0 < M*(M-1) := Nat.mul_pos (by omega) (by omega)
  have e₂ : (C-1)*(M*(M-1)) < C*(M*(M-1)) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hpos
  have e₃ : C*(M*(M-1)) ≤ B*(B-1) := by
    rw [← twice_choose M,← twice_choose B,← Nat.mul_assoc,Nat.mul_comm C 2,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 hh
  exact (not_lt_of_ge e₃) (e₀.trans_lt (e₁.trans_lt e₂))

theorem result (k b M d : ℕ) (hk : 0<k) (hb : 2≤b) (hM : 2≤M) :
    let B := 2^d
    let C := ((b+1)/2)^k
    Realizes k b 1 0 ∧
    (Realizes k b M d → C ≤ B ∨ C * Nat.choose M 2 ≤ Nat.choose B 2) ∧
    (C+1 ≤ B → Realizes k b M d) ∧
    ((¬ ∃ j : Nat, C = 2^j) → C ≤ M*(M-1)+2 → (Realizes k b M d ↔ C ≤ B)) := by
  intro B C
  refine ⟨single_branch k b,obstruction hb hM,enough_branches hk hM,?_⟩
  intro hn hc
  refine ⟨fun h => tight hM hc (obstruction hb hM h),fun h => enough_branches hk hM ?_⟩
  have hne : C ≠ B := fun hh => hn ⟨d,hh⟩
  exact Nat.succ_le_of_lt (lt_of_le_of_ne h hne)

def heavyFilter {k b : ℕ} (X : Mask k b) (i : Fin k) : Finset (Fin b) :=
  Finset.univ.filter (fun j : Fin b => ((i,j),true) ∈ X)

theorem heavy_eq {k b : ℕ} (X : Mask k b) : heavy X ↔ ∀ i, (heavyFilter X i).card=1 := Iff.rfl

end PEqualNP.Outside.L_lib_1713_aux

theorem PEqualNP.Outside.L_lib_1713 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k b M d : Nat), 0 < k → 2 ≤ b → 2 ≤ M →
let Bit := Fin k × Fin b
  let Port := Bit × Bool
  let legal := fun (X : Finset Port) => ∀ i : Bit, (i,true) ∈ X ↔ (i,false) ∉ X
  let heavy := fun (X : Finset Port) => ∀ i : Fin k,
  (Finset.univ.filter (fun j : Fin b => ((i,j),true) ∈ X)).card = 1
  let realizes := fun (amount budget : Nat) =>
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Port → Fin n) (w : Fin n → Nat),
    Function.Injective s ∧ (∀ i, w (s i) = 1) ∧ (∀ edge ∈ G, edge.1 < edge.2) ∧
    (∃ D S : Finset (Fin n), D.card ≤ budget ∧ ∀ edge ∈ G,
      edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) ∧
    ∀ X : Finset Port,
      let hit := fun (C : Finset (Fin n)) => ∀ edge ∈ G, edge.1 ∈ C ∨ edge.2 ∈ C
      (Finset.univ.filter (fun C : Finset (Fin n) =>
        hit C ∧ Finset.univ.filter (fun i => s i ∉ C) = X ∧
        ∀ T, hit T → C.sum w ≤ T.sum w)).card =
        if legal X then (if heavy X then amount else 1) else 0
  let B := 2^d
  let C := ((b+1)/2)^k
  realizes 1 0 ∧
(realizes M d → C ≤ B ∨ C * Nat.choose M 2 ≤ Nat.choose B 2) ∧
(C+1 ≤ B → realizes M d) ∧
((¬ ∃ j : Nat, C = 2^j) → C ≤ M*(M-1)+2 → (realizes M d ↔ C ≤ B)) := by
  intro k b M d hk hb hM Bit Port legal heavy realizes B C
  let raw (n : ℕ) (G : Finset (Fin n × Fin n)) (s : Port → Fin n) (w : Fin n → ℕ) (X : Finset Port) :=
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    (Finset.univ.filter (fun A : Finset (Fin n) =>
      (∀ e ∈ G, e.1 ∈ A ∨ e.2 ∈ A) ∧ Finset.univ.filter (fun i => s i ∉ A) = X ∧
      ∀ T : Finset (Fin n), (∀ e ∈ G, e.1 ∈ T ∨ e.2 ∈ T) → A.sum w ≤ T.sum w)).card
  have raw_eq (n : ℕ) (G : Finset (Fin n × Fin n)) (s : Port → Fin n) (w : Fin n → ℕ)
      (X : Finset Port) :
      raw n G s w X = (PEqualNP.Outside.L_lib_1713_aux.family G s w X).card := by
    apply congrArg Finset.card
    apply Finset.ext
    intro A
    have he : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
        Finset.univ.filter (fun i => s i ∉ A)) = PEqualNP.Outside.L_lib_1713_aux.omitted s A := by
      apply Finset.ext
      intro i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,PEqualNP.Outside.L_lib_1713_aux.omitted]
    rw [PEqualNP.Outside.L_lib_1713_aux.family,PEqualNP.Outside.L_lib_1713_aux.collect_mem]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,he,PEqualNP.Outside.L_lib_1713_aux.opt,
      PEqualNP.Outside.L_lib_1713_aux.hit]
    exact ⟨fun ⟨hc,hm,ho⟩ => ⟨⟨hc,ho⟩,hm⟩,fun ⟨⟨hc,ho⟩,hm⟩ => ⟨hc,hm,ho⟩⟩
  have hl (X : Finset Port) : legal X ↔ PEqualNP.Outside.L_lib_1713_aux.legal X := Iff.rfl
  have hv (X : Finset Port) : heavy X ↔ PEqualNP.Outside.L_lib_1713_aux.heavy X := by
    have he (i : Fin k) : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
        Finset.univ.filter (fun j : Fin b => ((i,j),true) ∈ X)) =
        PEqualNP.Outside.L_lib_1713_aux.heavyFilter X i := by
      ext j
      simp only [PEqualNP.Outside.L_lib_1713_aux.heavyFilter,Finset.mem_filter,Finset.mem_univ,true_and]
    change (∀ i : Fin k, (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      Finset.univ.filter (fun j : Fin b => ((i,j),true) ∈ X)).card=1) ↔ _
    simp only [he,PEqualNP.Outside.L_lib_1713_aux.heavy_eq]
  have hn (X : Finset Port) (m : ℕ) :
      (@ite ℕ (legal X) (Classical.propDecidable _) (@ite ℕ (heavy X) (Classical.propDecidable _) m 1) 0) =
        PEqualNP.Outside.L_lib_1713_aux.need X m := by
    unfold PEqualNP.Outside.L_lib_1713_aux.need
    by_cases h : legal X
    · rw [if_pos h,if_pos ((hl X).mp h)]
      by_cases hh : heavy X
      · rw [if_pos hh,if_pos ((hv X).mp hh)]
      · rw [if_neg hh,if_neg (fun h => hh ((hv X).mpr h))]
    · rw [if_neg h,if_neg (fun hh => h ((hl X).mpr hh))]
  have bridge (m cap : ℕ) : realizes m cap ↔ PEqualNP.Outside.L_lib_1713_aux.Realizes k b m cap := by
    constructor
    · rintro ⟨n,G,s,w,h₁,h₂,h₃,h₄,h₅⟩
      refine ⟨n,G,s,w,h₁,h₂,h₃,h₄,fun X => ?_⟩
      exact (raw_eq n G s w X).symm.trans ((h₅ X).trans (hn X m))
    · rintro ⟨n,G,s,w,h₁,h₂,h₃,h₄,h₅⟩
      refine ⟨n,G,s,w,h₁,h₂,h₃,h₄,fun X => ?_⟩
      exact (raw_eq n G s w X).trans ((h₅ X).trans (hn X m).symm)
  rw [bridge 1 0,bridge M d]
  exact PEqualNP.Outside.L_lib_1713_aux.result k b M d hk hb hM
