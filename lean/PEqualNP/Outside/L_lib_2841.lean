import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2841_aux

open Finset
open scoped Classical

noncomputable section

def eg {V : Type} [DecidableEq V] (a b : V) : Finset V := {a,b}
def pairs (v : ℕ) : Finset (Finset (Fin v)) := univ.filter (fun e => e.card=2)
abbrev K (m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2}

lemma eg_swap {V : Type} [DecidableEq V] (a b : V) : eg a b=eg b a := by ext; simp [eg,or_comm]
lemma eg_card {V : Type} [DecidableEq V] {a b : V} (h : a≠b) : (eg a b).card=2 := by simp [eg,h]

lemma pair_count (v : ℕ) : (pairs v).card = v*(v-1)/2 := by
  have e : pairs v = (univ : Finset (Fin v)).powersetCard 2 := by
    ext
    simp [pairs,mem_powersetCard]
  rw [e,card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_two_right]

def neigh {v : ℕ} (A : Finset (Finset (Fin v))) (a : Fin v) :=
  (univ : Finset (Fin v)).filter (fun b => eg a b∈A)

lemma neighbor_tot {v : ℕ} {A : Finset (Finset (Fin v))} (hA : A⊆pairs v) :
    (∑ a : Fin v,(neigh A a).card)=2*A.card := by
  let D := (univ : Finset (Fin v × Fin v)).filter (fun p => eg p.1 p.2∈A)
  let f := fun p : Fin v × Fin v => eg p.1 p.2
  have hm : ∀ p∈D,f p∈A := by
    intro p hp
    exact (mem_filter.mp hp).2
  have count (e : Finset (Fin v)) (he : e∈A) : ((D.filter (fun p => f p=e))).card=2 := by
    have hc := (mem_filter.mp (hA he)).2
    obtain ⟨a,b,hn,rfl⟩ := Finset.card_eq_two.mp hc
    have eq : D.filter (fun p => f p={a,b}) = {(a,b),(b,a)} := by
      ext p
      obtain ⟨u,w⟩ := p
      simp only [D,f,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Prod.mk.injEq]
      constructor
      · intro hp
        have uMem : u∈({a,b} : Finset (Fin v)) := hp.2 ▸ (by simp [eg] : u∈eg u w)
        have wMem : w∈({a,b} : Finset (Fin v)) := hp.2 ▸ (by simp [eg] : w∈eg u w)
        simp only [mem_insert,mem_singleton] at uMem wMem
        rcases uMem with rfl | rfl <;> rcases wMem with rfl | rfl
        · have h := congrArg Finset.card hp.2
          simp [eg,hn] at h
        · exact Or.inl ⟨rfl,rfl⟩
        · exact Or.inr ⟨rfl,rfl⟩
        · have h := congrArg Finset.card hp.2
          simp [eg,hn] at h
      · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact ⟨he,rfl⟩
        · rw [eg_swap]
          exact ⟨he,rfl⟩
    rw [eq]
    simp [hn]
  have hTot : D.card=2*A.card := by
    rw [card_eq_sum_card_fiberwise hm]
    simp only [sum_congr rfl count]
    simp [Nat.mul_comm]
  have Ddist : D = (univ : Finset (Fin v)).biUnion (fun a => (neigh A a).image (fun b => (a,b))) := by
    ext p
    rcases p with ⟨a,b⟩
    simp [D,neigh,mem_biUnion,mem_image,Prod.mk.injEq]
  have disj : ((univ : Finset (Fin v)) : Set (Fin v)).PairwiseDisjoint
      (fun a => (neigh A a).image (fun b => (a,b))) := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    obtain ⟨w,_,e⟩ := mem_image.mp hq
    exact hab (congrArg Prod.fst e).symm
  rw [Ddist,card_biUnion disj] at hTot
  simpa only [card_image_of_injective _ (Prod.mk_right_injective _)] using hTot

lemma many_high {v m t : ℕ} (hv : 4≤v) (ht : 0<t) (hm : 16*t*m≤v)
    (A : Finset (Finset (Fin v))) (hA : A⊆pairs v) (hd : (pairs v).card≤t*A.card) :
    ∃ r : Fin m ↪ Fin v, ∀ i, v ≤ 4*t*(neigh A (r i)).card := by
  let high := (univ : Finset (Fin v)).filter (fun i => v≤4*t*(neigh A i).card)
  have hsum := neighbor_tot hA
  have hi : v*(v-1) ≤ t*(2*A.card) := by
    rw [pair_count] at hd
    have even : v*(v-1)%2=0 := by
      by_cases hv : v%2=0
      · rw [Nat.mul_mod,hv,zero_mul,Nat.zero_mod]
      · have h : (v-1)%2=0 := by omega
        rw [Nat.mul_mod,h,mul_zero,Nat.zero_mod]
    have H : 2*(v*(v-1)/2)=v*(v-1) := by omega
    rw [← H,←mul_assoc]
    exact (Nat.mul_le_mul_left 2 hd).trans_eq (by ring)
  have hvsum : v*(v-1) ≤ ∑ x : Fin v, t*(neigh A x).card := by
    rw [←mul_sum,hsum]
    exact hi
  have hcard : m≤ high.card := by
    by_contra! H
    have hsum' : ∑ x : Fin v, 4*t*(neigh A x).card ≤ high.card*(4*t*v)+v*v := by
      calc
        _ ≤ ∑ x : Fin v, ((if x∈high then 4*t*v else 0)+v) := by
          apply sum_le_sum
          intro i _
          by_cases hh : i∈high
          · rw [if_pos hh]
            have hn := card_le_univ (neigh A i)
            have he : (neigh A i).card≤v := by simpa using hn
            exact (Nat.mul_le_mul_left _ he).trans (Nat.le_add_right _ _)
          · rw [if_neg hh,zero_add]
            exact le_of_lt (not_le.mp (fun e => hh (mem_filter.mpr ⟨mem_univ _,e⟩)))
        _ = _ := by
          rw [sum_add_distrib,←sum_filter]
          have e : univ.filter (fun x => x∈ high)=high := by ext; simp
          rw [e]
          simp [Nat.mul_comm]
    have upper : high.card*(4*t*v) ≤ v*v := by
      have e : high.card*(4*t) ≤ v := by
        calc
          _ ≤ m*(4*t) := Nat.mul_le_mul_right _ H.le
          _ ≤ v := by nlinarith only [hm]
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right v e
    have lx : 4*(v*(v-1))≤4*(∑ x : Fin v,t*(neigh A x).card) := Nat.mul_le_mul_left 4 hvsum
    rw [mul_sum] at lx
    simp only [←mul_assoc] at lx
    have big : 2*v*v < 4*(v*(v-1)) := by
      obtain ⟨p,e⟩ := Nat.exists_eq_add_of_le hv
      rw [e,show (4+p)-1=3+p by omega]
      nlinarith
    nlinarith only [lx,hsum',upper,big]
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_coe] using hcard :
    Fintype.card (Fin m)≤Fintype.card high)
  exact ⟨r.trans (Function.Embedding.subtype _),fun i => (mem_filter.mp (r i).prop).2⟩

abbrev complementType {V : Type} {W : Type} (f : W ↪ V) := {a : V // a∉Set.range f}

lemma compl_card {V W : Type} [Fintype V] [Fintype W] (f : W ↪ V) [Fintype (complementType f)] :
    Fintype.card (complementType f) = Fintype.card V-Fintype.card W := by
  let S := (Finset.univ : Finset W).map f
  have h : Fintype.card (complementType f) = Sᶜ.card := by
    apply Fintype.card_of_subtype Sᶜ
    intro a
    simp [S,complementType,Set.mem_range,mem_map]
  rw [h,Finset.card_compl,card_map,card_univ]

lemma restrict_count {U N P : Type} [Fintype U] [Fintype N] [Fintype P]
    (H : Finset U) [Fintype {f : (N ⊕ P) ↪ U // ∀ i, f (Sum.inl i)∉H}] :
    Fintype.card {f : (N ⊕ P) ↪ U // ∀ i, f (Sum.inl i)∉H} =
      ((Fintype.card U-H.card).descFactorial (Fintype.card N)) *
        ((Fintype.card U-Fintype.card N).descFactorial (Fintype.card P)) := by
  classical
  let F := {f : (N ⊕ P) ↪ U // ∀ i, f (Sum.inl i)∉H}
  let E := Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted (α:=N) (β:=P) (γ:=U)
  let S := {f : N ↪ U // ∀ i, f i∉H}
  let B (f : S) := P ↪ ↥((Set.range f.val)ᶜ : Set U)
  have hE (f : (N ⊕ P) ↪ U) (i : N) : (E f).1 i=f (Sum.inl i) := rfl
  let Q : F ≃ Σ f : S, B f :=
    (E.subtypeEquiv (fun f => by simp only [hE])).trans (Equiv.subtypeSigmaEquiv _ _)
  letI : Fintype S := by unfold S; infer_instance
  letI (f : S) : Fintype (B f) := by unfold B; infer_instance
  have hB (f : S) : Fintype.card (B f) =
      (Fintype.card U - Fintype.card N).descFactorial (Fintype.card P) := by
    rw [Fintype.card_embedding_eq]
    change (Fintype.card (complementType f.val)).descFactorial _ = _
    rw [compl_card]
  have hS : Fintype.card S = (Fintype.card U-H.card).descFactorial (Fintype.card N) := by
    let e : S ≃ (N ↪ ↥((H : Set U)ᶜ : Set U)) := Equiv.codRestrict N ((H : Set U)ᶜ)
    rw [Fintype.card_congr e,Fintype.card_embedding_eq]
    have h : Fintype.card ↥((H : Set U)ᶜ : Set U) = Hᶜ.card :=
      Fintype.card_of_subtype Hᶜ (by simp)
    rw [h,Finset.card_compl]
  calc
    _ = Fintype.card (Σ f : S, B f) := Fintype.card_congr Q
    _ = _ := by simp [Fintype.card_sigma,hB,sum_const,nsmul_eq_mul,hS,Nat.mul_comm]

lemma ratio_factorial (n s l : ℕ) (hs : s≤n) (hl : l≤n) :
    ((n-s).descFactorial l:ℝ) ≤ (1-(s:ℝ)/n)^l * (n.descFactorial l:ℝ) := by
  by_cases hz : n=0
  · subst n
    have : l=0 := by omega
    subst l
    simp
  · have nn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hsn : (s:ℝ)≤n := by exact_mod_cast hs
    have nonneg : (0:ℝ)≤1-(s:ℝ)/n := sub_nonneg.mpr ((div_le_one nn).mpr hsn)
    simp only [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    have ep : (∏ _i ∈ range l, (1-(s:ℝ)/n)) = (1-(s:ℝ)/n)^l := by simp
    rw [←ep,←prod_mul_distrib]
    apply prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
    intro i hi
    have hij := mem_range.mp hi
    have hh : i≤n := by omega
    by_cases he : i≤n-s
    · push_cast [Nat.cast_sub hs,Nat.cast_sub he,Nat.cast_sub hh]
      have hx : (0:ℝ) ≤ (s:ℝ)/n * i := by positivity
      have fact : (s:ℝ)/n*(n:ℝ)=s := by field_simp
      nlinarith [mul_sub_left_distrib ((s:ℝ)/n) (n:ℝ) i]
    · have h : n-s-i=0 := by omega
      rw [h,Nat.cast_zero]
      exact mul_nonneg nonneg (Nat.cast_nonneg _)

abbrev Slot (m l : ℕ) := Fin m × Fin l

def groupMap {m l : ℕ} (j : Fin m) : Fin l ↪ Slot m l :=
  ⟨fun b => (j,b),Prod.mk_right_injective _⟩

lemma group_split {m l : ℕ} (j : Fin m) :
    ∃ e : (Fin l ⊕ complementType (groupMap (l:=l) j)) ≃ Slot m l,
      ∀ b,e (.inl b)=(j,b) := by
  let G : Set (Slot m l) := Set.range (groupMap (l:=l) j)
  let e := (Equiv.sumCongr (Equiv.ofInjective _ (groupMap (l:=l) j).injective)
          (Equiv.refl ↥Gᶜ)).trans (Equiv.Set.sumCompl G)
  refine ⟨e,fun b => ?_⟩
  change (Equiv.Set.sumCompl G) (Sum.inl (Equiv.ofInjective _ (groupMap (l:=l) j).injective b))=(j,b)
  rw [Equiv.Set.sumCompl_apply_inl]
  rfl

lemma bad_card {U : Type} [Fintype U] {m l : ℕ} (j : Fin m) (A : Finset U) :
    Fintype.card {f : Slot m l ↪ U // ∀ b, f (j,b)∉A} =
      ((Fintype.card U-A.card).descFactorial l) *
        ((Fintype.card U-l).descFactorial (m*l-l)) := by
  classical
  obtain ⟨e,he⟩ := group_split (l:=l) j
  let Z := complementType (groupMap (l:=l) j)
  let B := {f : Slot m l ↪ U // ∀ b, f (j,b)∉A}
  let D := {f : (Fin l ⊕ Z) ↪ U // ∀ b, f (.inl b)∉A}
  letI : Fintype Z := by unfold Z; infer_instance
  letI : Fintype D := by unfold D; infer_instance
  let E : B ≃ D :=
    { toFun := fun f => ⟨e.toEmbedding.trans f.val,by intro b; change f.val (e (.inl b))∉A; rw [he]; exact f.prop b⟩
      invFun := fun f => ⟨e.symm.toEmbedding.trans f.val,by
        intro b
        change f.val (e.symm (j,b))∉A
        rw [← he, e.symm_apply_apply]
        exact f.prop b⟩
      left_inv := by
        intro f
        apply Subtype.ext
        ext i
        exact congrArg f.val (e.apply_symm_apply i)
      right_inv := by
        intro f
        apply Subtype.ext
        ext i
        exact congrArg f.val (e.symm_apply_apply i) }
  have zc : Fintype.card Z=m*l-l := by
    have hh := compl_card (groupMap (l:=l) j)
    simpa only [Fintype.card_prod,Fintype.card_fin] using hh
  calc
    _ = Fintype.card D := Fintype.card_congr E
    _ = _ := by
      have hh := restrict_count (U:=U) (N:=Fin l) (P:=Z) A
      simpa only [Fintype.card_fin,zc] using hh

lemma missing_ratio {U : Type} [Fintype U] {m l : ℕ} (mp : 0 < m)
    (ht : m*l≤Fintype.card U) (j : Fin m) (A : Finset U) :
    (Fintype.card {f : Slot m l ↪ U // ∀ b, f (j,b)∉A} : ℝ) ≤
      (1-(A.card:ℝ)/Fintype.card U)^l * (Fintype.card (Slot m l ↪ U):ℝ) := by
  let n := Fintype.card U
  have hml : l ≤ m*l := by
    have h := Nat.mul_le_mul_right l (show 1 ≤ m by omega)
    simpa using h
  have hr := ratio_factorial n A.card l (card_le_univ A) (hml.trans ht)
  have allc : Fintype.card (Slot m l ↪ U) = n.descFactorial (m*l) := by
    rw [Fintype.card_embedding_eq,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rw [bad_card,allc,←Nat.descFactorial_mul_descFactorial hml,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ (1-(A.card:ℝ)/n)^l * (n.descFactorial l:ℝ) * ((n-l).descFactorial (m*l-l):ℝ) :=
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
    _ = _ := by ring

lemma probBound {n d t h : ℕ} (nt : 0<n) (tt : 0<t) (ds : d≤n) (low : n≤8*t*d) :
    (1-(d:ℝ)/n)^(16*t*h) ≤ ((2:ℝ)^(2*h))⁻¹ := by
  have nn : (0:ℝ)<n := by exact_mod_cast nt
  have tt' : (0:ℝ)<t := by exact_mod_cast tt
  have h1 : (n:ℝ)≤8*(t:ℝ)*(d:ℝ) := by exact_mod_cast low
  have h2 : (d:ℝ)≤n := by exact_mod_cast ds
  have lower : (1:ℝ)/(8*(t:ℝ))≤(d:ℝ)/n :=
    (div_le_div_iff₀ (by positivity) nn).mpr (by linarith)
  have dpos : (0:ℝ) ≤ 1-(d:ℝ)/n := sub_nonneg.mpr (div_le_one_of_le₀ h2 nn.le)
  let l : ℕ := 16*t*h
  have eq : (l:ℝ) * ((1:ℝ)/(8*(t:ℝ))) = 2*(h:ℝ) := by
    dsimp [l]
    push_cast
    field_simp
    ring
  have p : (1-(d:ℝ)/n)^l ≤ Real.exp (-(2*(h:ℝ))) := by
    calc
      _ ≤ Real.exp (-(1/(8*(t:ℝ))))^l :=
        pow_le_pow_left₀ dpos ((sub_le_sub_left lower 1).trans (Real.one_sub_le_exp_neg _)) l
      _ = _ := by rw [←Real.exp_nat_mul,mul_neg,eq]
  apply p.trans
  rw [Real.exp_neg]
  apply inv_anti₀ (by positivity)
  rw [show 2*(h:ℝ) = ((2*h:ℕ):ℝ)*1 by push_cast; ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num)
    (by simpa only [show (1:ℝ)+1=2 by norm_num] using Real.add_one_le_exp (1:ℝ)) _

lemma choose_banks {U : Type} [Fintype U] {m t h : ℕ}
    (hm : 0 < m) (ht : 0 < t) (hh : m<2^h)
    (hr : m*(16*t*h)≤Fintype.card U) (N : Fin m → Finset U)
    (hN : ∀ i, Fintype.card U ≤ 8*t*(N i).card) :
    ∃ f : Slot m (16*t*h) ↪ U, ∀ i j, ∃ b, f (j,b)∈N i := by
  classical
  let l := 16*t*h
  let T := Slot m l ↪ U
  let X (p : Fin m × Fin m) : Finset T := univ.filter (fun f => ∀ b, f (p.2,b)∉N p.1)
  have hp : 0 < h := by
    by_contra! hh'
    have : h=0 := by omega
    subst h
    simp at hh
    omega
  have ht' : 0 < Fintype.card U := (by positivity : 0 < m*(16*t*h)).trans_le hr
  have exist : Nonempty T := Function.Embedding.nonempty_of_card_le (by simpa [T,Fintype.card_prod] using hr)
  let V := (univ : Finset (Fin m × Fin m)).biUnion X
  have P : 0 < Fintype.card T := Fintype.card_pos_iff.mpr exist
  have ub (p : Fin m × Fin m) : ((X p).card:ℝ) ≤ (((2:ℝ)^(2*h))⁻¹) * Fintype.card T := by
    have h := missing_ratio (l:=l) hm hr p.2 (N p.1)
    have hs : (X p).card = Fintype.card {f : T // ∀ b, f (p.2,b)∉N p.1} :=
      (Fintype.card_of_subtype (X p) (by simp [X])).symm
    rw [hs]
    exact h.trans (mul_le_mul_of_nonneg_right (probBound ht' ht (card_le_univ _) (hN p.1)) (Nat.cast_nonneg _))
  have hCt : (V.card:ℝ) < Fintype.card T := by
    have hi := card_biUnion_le (s := (univ : Finset (Fin m × Fin m))) (t := X)
    have hi' : (V.card:ℝ)≤∑ p : Fin m × Fin m, ((X p).card:ℝ) := by exact_mod_cast hi
    have hpos : (0:ℝ)<Fintype.card T := by exact_mod_cast P
    refine hi'.trans_lt ((sum_le_sum (fun p _ => ub p)).trans_lt ?_)
    simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    rw [←mul_assoc,←div_eq_mul_inv]
    have den := pow_pos (by norm_num : (0:ℝ)<2) (2*h)
    have main : (m:ℝ)*m/(2:ℝ)^(2*h)<1 := by
      apply (div_lt_one den).mpr
      have hh' : (m:ℝ)<(2:ℝ)^h := by exact_mod_cast hh
      have hb := pow_lt_pow_left₀ hh' (by positivity : (0:ℝ) ≤ m) (by decide : (2:ℕ)≠0)
      rw [pow_two] at hb
      rw [mul_comm 2 h,pow_mul]
      exact hb
    simpa only [one_mul] using mul_lt_mul_of_pos_right main hpos
  have hc : V.card < Fintype.card T := by exact_mod_cast hCt
  have he : ¬univ⊆V := fun h => (not_le_of_gt hc) (by simpa using card_le_card h)
  obtain ⟨f,_,hf⟩ := not_subset.mp he
  refine ⟨f,fun i j => ?_⟩
  by_contra! hn
  exact hf (mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)

lemma dense_banks {v m t h : ℕ} (hm : 2 ≤ m) (ht : 0 < t) (hh : m<2^h)
    (hv : 4096*(4*t*h*m+1)≤v) (A : Finset (Finset (Fin v)))
    (ha : A⊆pairs v) (hd : (pairs v).card≤t*A.card) :
    ∃ r : Fin m ↪ Fin v, ∃ f : Slot m (16*t*h) ↪ Fin v,
      (∀ p i, f p≠r i) ∧ (∀ i j, ∃ b, eg (r i) (f (j,b))∈A) := by
  have hp : 0<h := by
    by_contra! hn
    have : h=0 := by omega
    subst h
    simp at hh
    omega
  have h4 : 4≤v := by omega
  have ver : 16*t*m≤v := by
    have e := Nat.mul_le_mul_right (16*t*m) (show 1≤h by omega)
    nlinarith only [hv,e]
  obtain ⟨r,hr⟩ := many_high h4 ht ver A ha hd
  let U := complementType r
  letI : Fintype U := by unfold U; infer_instance
  let R : Finset (Fin v) := univ.map r
  let N (i : Fin m) : Finset U := univ.filter (fun x => x.val∈neigh A (r i))
  have hU : Fintype.card U=v-m := by
    have hh := compl_card r
    simpa only [Fintype.card_fin] using hh
  have hN (i : Fin m) : (N i).card = ((neigh A (r i))\R).card := by
    refine card_bij (fun x _ => x.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
    · intro x hx
      apply mem_sdiff.mpr
      refine ⟨(mem_filter.mp hx).2,?_⟩
      exact fun e => x.prop (by simpa [R,Set.mem_range] using e)
    · intro x hx
      obtain ⟨hp,hq⟩ := mem_sdiff.mp hx
      have he : x∉Set.range r := by simpa [R,Set.mem_range] using hq
      exact ⟨⟨x,he⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  have repair (i : Fin m) : Fintype.card U≤8*t*(N i).card := by
    have s : (neigh A (r i)).card ≤ (N i).card+m := by
      have eq := card_sdiff_add_card_inter (neigh A (r i)) R
      have eR : R.card=m := by simp [R]
      have hh := (card_le_card (inter_subset_right : neigh A (r i) ∩ R ⊆ R))
      rw [←hN i] at eq
      rw [eR] at hh
      omega
    have h1 := (hr i).trans (Nat.mul_le_mul_left (4*t) s)
    have h2 : 8*t*m≤v := by nlinarith only [ver]
    rw [hU]
    have h3 := Nat.sub_le v m
    nlinarith only [h1,h2,h3]
  have room : m*(16*t*h)≤Fintype.card U := by
    have he := Nat.mul_le_mul_right m (show 1≤16*t*h from by
      have hp' : 0<16*t*h := by positivity
      omega)
    simp only [one_mul] at he
    rw [hU]
    have hl : m+ m*(16*t*h)≤v := by nlinarith only [hv,he]
    omega
  obtain ⟨f,hf⟩ := choose_banks (by omega) ht hh room N repair
  refine ⟨r,f.trans (Function.Embedding.subtype _),fun p i e => (f p).prop ⟨i,e.symm⟩,fun i j => ?_⟩
  obtain ⟨b,hb⟩ := hf i j
  exact ⟨b,(mem_filter.mp (mem_filter.mp hb).2).2⟩

def bit (b : Bool) : ℕ := if b then 1 else 0

lemma bit_inj : Function.Injective bit := by intro b c; cases b <;> cases c <;> decide
lemma bit_le (b : Bool) : bit b≤1 := by cases b <;> decide

def readBin : {h : ℕ} → (Fin h → Bool) → ℕ
  | 0,_ => 0
  | h+1,f => bit (f 0)+2*readBin (Fin.tail f)

lemma read_cons {h : ℕ} (b : Bool) (f : Fin h→Bool) :
    readBin (Fin.cons b f)=bit b+2*readBin f := by simp [readBin]

lemma read_hi {h : ℕ} (a : Fin h→Bool) : readBin a<2^h := by
  induction h with
  | zero => simp [readBin]
  | succ h ih =>
    have hi := ih (Fin.tail a)
    have j := bit_le (a 0)
    simp only [readBin,pow_succ]
    omega

lemma read_zero {h : ℕ} : readBin (fun _ : Fin h => false)=0 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change bit false+2*readBin (fun _ : Fin h => false)=0
    rw [ih]
    decide

lemma read_inj (h : ℕ) : Function.Injective (@readBin h) := by
  induction h with
  | zero =>
    intro a b _
    funext i
    exact Fin.elim0 i
  | succ h ih =>
    intro a b hh
    simp only [readBin] at hh
    have ha := bit_le (a 0)
    have hb := bit_le (b 0)
    have e1 : bit (a 0)=bit (b 0) := by omega
    have e2 : readBin (Fin.tail a)=readBin (Fin.tail b) := by omega
    funext i
    refine Fin.cases (bit_inj e1) (fun i => ?_) i
    exact congrFun (ih e2) i

lemma read_surj (h n : ℕ) (hn : n<2^h) : ∃ x : Fin h→Bool, readBin x=n := by
  induction h generalizing n with
  | zero => exact ⟨Fin.elim0,by simpa [readBin] using (show n=0 by simpa using hn).symm⟩
  | succ h ih =>
    have hf : n/2<2^h := by rw [pow_succ] at hn; omega
    obtain ⟨a,ha⟩ := ih (n/2) hf
    refine ⟨Fin.cons (decide (n%2=1)) a,?_⟩
    rw [read_cons,ha]
    by_cases e : n%2=1 <;> simp [bit,e] <;> omega

def Write (h n : ℕ) (hn : n<2^h) : Fin h→Bool := Classical.choose (read_surj h n hn)

lemma read_write (h n : ℕ) (hn : n<2^h) : readBin (Write h n hn)=n :=
  Classical.choose_spec (read_surj h n hn)

def Ripple : {h : ℕ} → (Fin h→Bool) → Bool → (Fin h→Bool) × (Fin (h+1)→Bool)
  | 0,_,b => (Fin.elim0,fun _ => b)
  | h+1,a,b =>
    let r := Ripple (Fin.tail a) ((a 0) && b)
    (Fin.cons (xor (a 0) b) r.1,Fin.cons b r.2)

lemma ripple_zero {h : ℕ} (a : Fin h→Bool) (b : Bool) : (Ripple a b).2 0=b := by
  cases h <;> simp [Ripple]

lemma ripple_bits {h : ℕ} (a : Fin h→Bool) (b : Bool) (j : Fin h) :
    (Ripple a b).1 j = xor (a j) ((Ripple a b).2 j.castSucc) ∧
    (Ripple a b).2 j.succ = (a j && (Ripple a b).2 j.castSucc) := by
  induction h generalizing b with
  | zero => exact Fin.elim0 j
  | succ h ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Ripple,ripple_zero]
    · have h := ih (Fin.tail a) (a 0 && b) k
      have ec : (k.succ).castSucc=(k.castSucc).succ := Fin.ext rfl
      simpa [Ripple,ec,Fin.tail] using h

lemma bit_add (a b : Bool) : bit a + bit b=bit (xor a b)+2*bit (a&&b) := by
  cases a <;> cases b <;> decide

lemma ripple_sound {h : ℕ} (a b : Fin h→Bool) (c : Fin (h+1)→Bool)
    (xorC : ∀ j : Fin h, b j=xor (a j) (c j.castSucc))
    (andC : ∀ j : Fin h, c j.succ=(a j && c j.castSucc)) :
    readBin a+bit (c 0)=readBin b+2^h*bit (c (Fin.last h)) := by
  induction h with
  | zero => simp [readBin,Fin.last]
  | succ h ih =>
    have e := ih (Fin.tail a) (Fin.tail b) (Fin.tail c)
      (by intro j; simpa [Fin.tail,show j.succ.castSucc=j.castSucc.succ from Fin.ext rfl] using xorC j.succ)
      (by intro j; simpa [Fin.tail,show j.succ.castSucc=j.castSucc.succ from Fin.ext rfl] using andC j.succ)
    have k := bit_add (a 0) (c 0)
    have kx : b 0=xor (a 0) (c 0) := xorC 0
    have ka : c ((0 : Fin (h+1)).succ)=(a 0 && c 0) := andC 0
    rw [←kx,←ka] at k
    have hl : (Fin.last h).succ=Fin.last (h+1) := Fin.ext rfl
    simp only [Fin.tail,Fin.succ_zero_eq_one,hl] at e k
    simp only [readBin,pow_succ,mul_assoc,mul_comm (2^h) 2]
    omega

def countBefore {m : ℕ} (s : Fin m→Bool) (i : ℕ) :=
  (univ.filter (fun j : Fin m => j.val < i ∧ s j=true)).card

lemma count_le {m : ℕ} (s : Fin m→Bool) (i : ℕ) : countBefore s i ≤ m := by
  simpa [countBefore] using card_le_univ ((univ : Finset (Fin m)).filter (fun j => j.val < i ∧ s j=true))

lemma count_zero {m : ℕ} (s : Fin m→Bool) : countBefore s 0=0 := by simp [countBefore]

lemma count_succ {m : ℕ} (s : Fin m→Bool) (i : Fin m) :
    countBefore s (i.val+1)=countBefore s i.val+bit (s i) := by
  cases hs : s i
  · have e : univ.filter (fun j : Fin m => j.val < i.val+1 ∧ s j=true) =
        univ.filter (fun j : Fin m => j.val < i.val ∧ s j=true) := by
      ext j
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨hle,h⟩
        by_cases e : j.val=i.val
        · have eq : j=i := Fin.ext e
          rw [eq,hs] at h
          contradiction
        · exact ⟨by omega,h⟩
      · rintro ⟨h,hj⟩
        exact ⟨by omega,hj⟩
    unfold countBefore
    rw [e]
    simp [bit]
  · have e : univ.filter (fun j : Fin m => j.val < i.val+1 ∧ s j=true) =
        insert i (univ.filter (fun j : Fin m => j.val < i.val ∧ s j=true)) := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_insert]
      constructor
      · rintro ⟨hi,hj⟩
        by_cases e : j.val=i.val
        · exact Or.inl (Fin.ext e)
        · exact Or.inr ⟨by omega,hj⟩
      · rintro (rfl | ⟨hk,hj⟩)
        · exact ⟨by omega,hs⟩
        · exact ⟨by omega,hj⟩
    rw [countBefore,e,card_insert_of_notMem (by simp)]
    simp [bit,hs,countBefore]

abbrev Counter (m h : ℕ) := Fin (m+1) → Fin h → Bool
abbrev Carries (m h : ℕ) := Fin m → Fin (h+1) → Bool

def checks {m h k : ℕ} (hk : k<2^h) (s : Fin m→Bool) (w : Counter m h) (c : Carries m h) :=
  (∀ j, w 0 j=false) ∧ (∀ j, w (Fin.last m) j=Write h k hk j) ∧
  (∀ i, c i 0=s i ∧ c i (Fin.last h)=false) ∧
  ∀ (i : Fin m) (j : Fin h),
    w i.succ j=xor (w i.castSucc j) (c i j.castSucc) ∧
    c i j.succ=(w i.castSucc j && c i j.castSucc)

lemma check_count {m h k : ℕ} (hm : m<2^h) (hk : k<2^h) (s : Fin m→Bool) :
    (∃ w c, checks hk s w c) ↔ countBefore s m=k := by
  constructor
  · rintro ⟨w,c,h₁,h₂,h₃,h₄⟩
    have eq (i : Fin (m+1)) : readBin (w i)=countBefore s i.val := by
      induction i using Fin.induction with
      | zero =>
        rw [show w 0=(fun _ => false) from funext h₁,read_zero]
        exact (count_zero s).symm
      | succ i ih =>
        have H := ripple_sound (w i.castSucc) (w i.succ) (c i) (fun j => (h₄ i j).1) (fun j => (h₄ i j).2)
        rw [ih,(h₃ i).1,(h₃ i).2,show bit false=0 from rfl,mul_zero,add_zero] at H
        exact H.symm.trans (count_succ s i).symm
    have last : readBin (w (Fin.last m))=countBefore s m := eq (Fin.last m)
    rw [show w (Fin.last m)=Write h k hk from funext h₂,read_write] at last
    exact last.symm
  · intro he
    by_cases mm : m<2^h
    · let w (i : Fin (m+1)) := Write h (countBefore s i.val) ((count_le s i.val).trans_lt mm)
      let c (i : Fin m) := (Ripple (w i.castSucc) (s i)).2
      have val (i : Fin (m+1)) : readBin (w i)=countBefore s i.val := read_write _ _ _
      have hb (i : Fin m) : (Ripple (w i.castSucc) (s i)).1=w i.succ ∧ c i (Fin.last h)=false := by
        let a := w i.castSucc
        let b := (Ripple a (s i)).1
        have hc : ∀ j, b j=xor (a j) (c i j.castSucc) := fun j => (ripple_bits a (s i) j).1
        have hd : ∀ j, c i j.succ=(a j && c i j.castSucc) := fun j => (ripple_bits a (s i) j).2
        have e := ripple_sound a b (c i) hc hd
        have eo : c i 0=s i := ripple_zero _ _
        have ev : readBin a + bit (s i)=readBin (w i.succ) := by
          change readBin (w i.castSucc)+bit (s i)=_
          rw [val,val]
          exact (count_succ s i).symm
        rw [eo,ev] at e
        have ho : c i (Fin.last h)=false := by
          cases hq : c i (Fin.last h)
          · rfl
          · rw [hq,show bit true=1 from rfl,mul_one] at e
            have hlt := read_hi (w i.succ)
            omega
        rw [ho,show bit false=0 from rfl,mul_zero,add_zero] at e
        exact ⟨read_inj h e.symm,ho⟩
      refine ⟨w,c,?_,?_,?_,?_⟩
      · have hZ : w 0 = fun _ => false := by
          apply read_inj h
          rw [val,read_zero]
          exact count_zero s
        intro j
        rw [hZ]
      · have e : w (Fin.last m)=Write h k hk := by
          apply read_inj h
          rw [val,read_write]
          exact he
        intro j
        rw [e]
      · exact fun i => ⟨ripple_zero _ _,(hb i).2⟩
      · intro i j
        exact ⟨((congrFun (hb i).1 j).symm.trans (ripple_bits _ _ j).1),
          (ripple_bits (w i.castSucc) (s i) j).2⟩
    · exact False.elim (by omega)

abbrev Aux (m h : ℕ) := (Fin (m+1)×Fin h) ⊕ (Fin m×Fin (h+1))
abbrev Sig (m h : ℕ) := Fin m ⊕ Aux m h
abbrev Rule (m h : ℕ) := (Fin h×Bool) ⊕ ((Fin m×Bool) ⊕ (Fin m×Fin h×Bool))
abbrev Pat := Bool × Bool × Bool
abbrev CI (m h : ℕ) := Rule m h × Pat

def wires {m h : ℕ} : Rule m h → Sig m h × Sig m h × Sig m h
  | .inl (j,b) =>
    let u := Sum.inr (Sum.inl (if b then Fin.last m else 0,j))
    (u,u,u)
  | .inr (.inl (i,b)) =>
    let u := Sum.inr (Sum.inr (i,if b then Fin.last h else 0))
    (u,Sum.inl i,u)
  | .inr (.inr (i,j,b)) =>
    let a := Sum.inr (Sum.inl (i.castSucc,j))
    let c := Sum.inr (Sum.inr (i,j.castSucc))
    (a,c,if b then Sum.inr (Sum.inr (i,j.succ)) else Sum.inr (Sum.inl (i.succ,j)))

def ruleOK {m h k : ℕ} (hk : k<2^h) : Rule m h → Pat → Prop
  | .inl (j,b), p => p.1=(if b then Write h k hk j else false)
  | .inr (.inl (_,b)), p => p.1=(if b then false else p.2.1)
  | .inr (.inr (_,_,b)), p => p.2.2=(if b then p.1 && p.2.1 else xor p.1 p.2.1)

def value {m h : ℕ} (a : Sig m h→Bool) (s : Rule m h) : Pat :=
  let q := wires s
  (a q.1,a q.2.1,a q.2.2)

lemma rules_iff {m h k : ℕ} (hk : k<2^h) (a : Sig m h→Bool) :
    (∀ i : Rule m h, ruleOK hk i (value a i)) ↔
      checks hk (a ∘ Sum.inl) (fun i j => a (.inr (.inl (i,j)))) (fun i j => a (.inr (.inr (i,j)))) := by
  constructor
  · intro H
    refine ⟨(fun j => H (.inl (j,false))), (fun j => H (.inl (j,true))),
      (fun i => ⟨H (.inr (.inl (i,false))),H (.inr (.inl (i,true)))⟩),?_⟩
    exact fun i j => ⟨H (.inr (.inr (i,j,false))),H (.inr (.inr (i,j,true)))⟩
  · rintro ⟨h0,h1,h2,h3⟩ q
    rcases q with ⟨j,b⟩ | (⟨i,b⟩ | ⟨i,j,b⟩)
    · cases b
      · exact h0 j
      · exact h1 j
    · cases b
      · exact (h2 i).1
      · exact (h2 i).2
    · cases b
      · exact (h3 i j).1
      · exact (h3 i j).2

def colB (b : Bool) : Fin 3 := if b then 2 else 0
def colR (b : Bool) : Fin 3 := if b then 2 else 1
def readB (c : Fin 3) := decide (c=2)

lemma colB_ne_one (b : Bool) : colB b≠1 := by cases b <;> decide
lemma colR_ne_zero (b : Bool) : colR b≠0 := by cases b <;> decide
lemma read_colB (b : Bool) : readB (colB b)=b := by cases b <;> decide
lemma read_colR (b : Bool) : readB (colR b)=b := by cases b <;> decide

lemma invB : ∀ c : Fin 3, c≠1 → colB (readB c)=c := by decide
lemma invR : ∀ c : Fin 3, c≠0 → colR (readB c)=c := by decide

lemma oppB : ∀ a b : Bool, colB a≠colB b ↔ b=(!a) := by decide
lemma oppR : ∀ a b : Bool, colR a≠colR b ↔ b=(!a) := by decide
lemma joinBits : ∀ a b : Bool, (colB (!a)≠colR b ∧ colB a≠colR (!b)) ↔ a=b := by decide
lemma apart : ∀ a b : Bool, colB a≠colR b ↔ ¬(a=true ∧ b=true) := by decide

def litTruth (x b : Bool) : Bool := if b then !x else x

lemma pattern_mismatch (a p : Pat) :
    (litTruth a.1 p.1=true ∨ litTruth a.2.1 p.2.1=true ∨ litTruth a.2.2 p.2.2=true) ↔ a≠p := by
  have h : ∀ x y : Bool, litTruth x y=true ↔ x≠y := by decide
  rcases a with ⟨a,b,c⟩
  rcases p with ⟨d,e,f⟩
  simp only [h,ne_eq,Prod.mk.injEq,not_and_or]

def EdgeEnd (V : Type) := V×V
def respects {V : Type} (c : V→Fin 3) (x : EdgeEnd V) : Prop := c x.1≠c x.2

def tri {V : Type} (a b c p q r : V) : Fin 6→EdgeEnd V :=
  ![(p,q),(q,r),(r,p),(p,a),(q,b),(r,c)]

def clauseEnd {V : Type} (u : Fin 8→V) (one zero a b c : V) : Fin 15→EdgeEnd V :=
  ![(u 0,one),(u 1,one),(u 0,u 1),(u 2,u 3),(u 3,u 4),(u 4,u 2),
    (u 2,a),(u 3,b),(u 4,u 0),(u 5,u 6),(u 6,u 7),(u 7,u 5),(u 5,u 1),(u 6,c),(u 7,zero)]

def triOk (a b d : Bool) (p q r : Fin 3) :=
  p≠q ∧ q≠r ∧ r≠p ∧ p≠colB a ∧ q≠colB b ∧ r≠colB d

def nae (a b c : Bool) : Prop := ¬(a=b ∧ b=c)

lemma tri_exists : ∀ a b c : Bool, (∃ p q r, triOk a b c p q r) ↔ nae a b c := by
  unfold triOk nae
  decide

lemma clause_NAE : ∀ a b c : Bool,
    (∃ z, nae a b z ∧ nae (!z) c false) ↔ (a=true ∨ b=true ∨ c=true) := by
  unfold nae
  decide

lemma clause_color (a b c : Bool) :
    (∃ d : Fin 8→Fin 3, ∀ i, respects id (clauseEnd d (1:Fin 3) 0 (colB a) (colB b) (colB c) i)) ↔
      (a=true ∨ b=true ∨ c=true) := by
  have H (d : Fin 8→Fin 3) :
      (∀ i, respects id (clauseEnd d (1:Fin 3) 0 (colB a) (colB b) (colB c) i)) ↔
        d 0≠1 ∧ d 1≠1 ∧ d 0≠d 1 ∧
        (d 2≠d 3 ∧ d 3≠d 4 ∧ d 4≠d 2 ∧ d 2≠colB a ∧ d 3≠colB b ∧ d 4≠d 0) ∧
        (d 5≠d 6 ∧ d 6≠d 7 ∧ d 7≠d 5 ∧ d 5≠d 1 ∧ d 6≠colB c ∧ d 7≠0) := by
    simp [clauseEnd,respects,Fin.forall_fin_succ,List.ofFn]
    tauto
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨h0,h1,h01,ha,hb⟩ := (H d).mp hd
    let z := readB (d 0)
    have e₀ : colB z=d 0 := invB _ h0
    have e₁ : colB (!z)=d 1 := by
      have e := invB _ h1
      have eq := (oppB z (readB (d 1))).mp (by rw [e₀,e]; exact h01)
      rw [←eq,e]
    apply (clause_NAE a b c).mp
    refine ⟨z,(tri_exists a b z).mp ⟨d 2,d 3,d 4,?_⟩,
      (tri_exists (!z) c false).mp ⟨d 5,d 6,d 7,?_⟩⟩
    · simpa only [triOk,e₀] using ha
    · simpa only [triOk,e₁,show colB false=0 from rfl] using hb
  · intro h
    obtain ⟨z,hz,hz'⟩ := (clause_NAE a b c).mpr h
    obtain ⟨p,q,r,h₁⟩ := (tri_exists a b z).mpr hz
    obtain ⟨u,v,w,h₂⟩ := (tri_exists (!z) c false).mpr hz'
    let d : Fin 8→Fin 3 := ![colB z,colB (!z),p,q,r,u,v,w]
    refine ⟨d,(H d).mpr ?_⟩
    exact ⟨colB_ne_one _,colB_ne_one _,(oppB _ _).mpr rfl,h₁,h₂⟩

lemma respects_clause_map {V : Type} (c : V→Fin 3) (u : Fin 8→V) (p₁ p₀ r s t : V) (i : Fin 15) :
    respects c (clauseEnd u p₁ p₀ r s t i) =
      respects id (clauseEnd (c ∘ u) (c p₁) (c p₀) (c r) (c s) (c t) i) := by
  fin_cases i <;> rfl

abbrev Base (m l : ℕ) := Fin m ⊕ Slot m l
abbrev Spare (m h l : ℕ) := Fin 3 ⊕ (Aux m h ⊕ (Sig m h ⊕ (Slot m l ⊕ (CI m h × Fin 8))))
abbrev Node (m h l : ℕ) := Base m l ⊕ Spare m h l

def leftV {m h l : ℕ} (i : Fin m) : Node m h l := .inl (.inl i)
def rightV {m h l : ℕ} (i : Slot m l) : Node m h l := .inl (.inr i)
def pal {m h l : ℕ} (a : Fin 3) : Node m h l := .inr (.inl a)
def posV {m h l : ℕ} : Sig m h → Node m h l
  | .inl i => leftV i
  | .inr q => .inr (.inr (.inl q))
def negV {m h l : ℕ} (q : Sig m h) : Node m h l := .inr (.inr (.inr (.inl q)))
def negR {m h l : ℕ} (q : Slot m l) : Node m h l := .inr (.inr (.inr (.inr (.inl q))))
def loc {m h l : ℕ} (p : CI m h) (i : Fin 8) : Node m h l := .inr (.inr (.inr (.inr (.inr (p,i)))))

def lit {m h l : ℕ} (q : Sig m h) (b : Bool) : Node m h l := if b then negV q else posV q

abbrev EdgeId (m h l : ℕ) :=
  Fin 3 ⊕ ((Sig m h × Fin 3) ⊕ ((Slot m l × Fin 5) ⊕ (CI m h × Fin 15)))

def logicEnd {m h l : ℕ} (s : Sig m h) : Fin 3 → EdgeEnd (Node m h l) :=
  ![(posV s,pal 1),(negV s,pal 1),(posV s,negV s)]

def rightEnd {m h l : ℕ} (s : Slot m l) : Fin 5→EdgeEnd (Node m h l) :=
  ![(rightV s,pal 0),(negR s,pal 0),(rightV s,negR s),
    (negV (.inl s.1),rightV s),(leftV s.1,negR s)]

def ruleTag {m h k : ℕ} (hk : k<2^h) (q : CI m h) : Bool :=
  @decide (ruleOK hk q.1 q.2) (Classical.propDecidable _)

lemma tag_yes {m h k : ℕ} (hk : k<2^h) (q : CI m h) (h : ruleOK hk q.1 q.2) :
    ruleTag hk q=true := @decide_eq_true _ (Classical.propDecidable _) h

lemma tag_no {m h k : ℕ} (hk : k<2^h) (q : CI m h) (h : ¬ ruleOK hk q.1 q.2) :
    ruleTag hk q=false := @decide_eq_false _ (Classical.propDecidable _) h

def actualClause {m h l : ℕ} (q : CI m h) (i : Fin 15) : EdgeEnd (Node m h l) :=
  let w := wires q.1
  clauseEnd (loc q) (pal 1) (pal 0) (lit w.1 q.2.1) (lit w.2.1 q.2.2.1) (lit w.2.2 q.2.2.2) i

def chosenClause {m h l k : ℕ} (hk : k<2^h) (q : CI m h) (i : Fin 15) : EdgeEnd (Node m h l) :=
  match ruleTag hk q with
  | true => (pal 0,pal 1)
  | false => actualClause q i

lemma clause_yes {m h l k : ℕ} (hk : k<2^h) (q : CI m h) (i : Fin 15) (e : ruleOK hk q.1 q.2) :
    (chosenClause hk q i : EdgeEnd (Node m h l)) = (pal 0,pal 1) := by
  unfold chosenClause
  rw [tag_yes hk q e]

lemma clause_no {m h l k : ℕ} (hk : k<2^h) (q : CI m h) (i : Fin 15) (e : ¬ ruleOK hk q.1 q.2) :
    (chosenClause hk q i : EdgeEnd (Node m h l)) = actualClause q i := by
  unfold chosenClause
  rw [tag_no hk q e]

def endp {m h l k : ℕ} (hk : k<2^h) : EdgeId m h l → EdgeEnd (Node m h l)
  | .inl a => (![ (pal 0,pal 1),(pal 1,pal 2),(pal 2,pal 0) ] : Fin 3→_) a
  | .inr (.inl (s,i)) => logicEnd s i
  | .inr (.inr (.inl (s,i))) => rightEnd s i
  | .inr (.inr (.inr (q,i))) => chosenClause hk q i

def assignment {m h l : ℕ} (c : Node m h l→Fin 3) : Sig m h→Bool := fun s => readB (c (posV s))

lemma logic_read {m h l k : ℕ} {hk : k<2^h} {c : Node m h l→Fin 3}
    (p : ∀ a, c (pal a)=a) (f : ∀ q, respects c (endp hk q))
    (s : Sig m h) :
    c (posV s)=colB (assignment c s) ∧ c (negV s)=colB (!(assignment c s)) := by
  have v₀ : c (posV s)≠1 := by
    have H := f (.inr (.inl (s,0)))
    change c (posV s)≠c (pal 1) at H
    rwa [p] at H
  have v₁ : c (negV s)≠1 := by
    have H := f (.inr (.inl (s,1)))
    change c (negV s)≠c (pal 1) at H
    rwa [p] at H
  have E : c (posV s)≠c (negV s) := f (.inr (.inl (s,2)))
  let a := assignment c s
  let b := readB (c (negV s))
  have ep : colB a=c (posV s) := invB _ v₀
  have en : colB b=c (negV s) := invB _ v₁
  have e := (oppB a b).mp (by rw [ep,en]; exact E)
  exact ⟨ep.symm, en.symm.trans (congrArg colB e)⟩

lemma right_read {m h l k : ℕ} {hk : k<2^h} {c : Node m h l→Fin 3}
    (p : ∀ a, c (pal a)=a) (f : ∀ q, respects c (endp hk q))
    (s : Slot m l) : c (rightV s)=colR (assignment c (.inl s.1)) := by
  have v₀ : c (rightV s)≠0 := by
    have H := f (.inr (.inr (.inl (s,0))))
    change c (rightV s)≠c (pal 0) at H
    rwa [p] at H
  have v₁ : c (negR s)≠0 := by
    have H := f (.inr (.inr (.inl (s,1))))
    change c (negR s)≠c (pal 0) at H
    rwa [p] at H
  have E : c (rightV s)≠c (negR s) := f (.inr (.inr (.inl (s,2))))
  let b := readB (c (rightV s))
  let a := assignment c (.inl s.1)
  let d := readB (c (negR s))
  have er : colR b=c (rightV s) := invR _ v₀
  have ed : colR d=c (negR s) := invR _ v₁
  have ee : d=(!b) := (oppR _ _).mp (by rw [er,ed]; exact E)
  have H1 : c (negV (Sum.inl s.1))≠c (rightV s) := f (.inr (.inr (.inl (s,3))))
  have H2 : c (leftV s.1)≠c (negR s) := f (.inr (.inr (.inl (s,4))))
  rw [(logic_read p f (Sum.inl s.1)).2,←er] at H1
  change c (posV (Sum.inl s.1))≠c (negR s) at H2
  rw [(logic_read p f (Sum.inl s.1)).1,←ed,ee] at H2
  have eq : a=b := (joinBits _ _).mp ⟨H1,H2⟩
  exact er.symm.trans (congrArg colR eq.symm)

lemma lit_read {m h l k : ℕ} {hk : k<2^h} {c : Node m h l→Fin 3}
    (p : ∀ a, c (pal a)=a) (f : ∀ q, respects c (endp hk q)) (s : Sig m h) (b : Bool) :
    c (lit s b) = colB (litTruth (assignment c s) b) := by
  cases b
  · exact (logic_read p f s).1
  · exact (logic_read p f s).2

lemma check_read {m h l k : ℕ} {hk : k<2^h} {c : Node m h l→Fin 3}
    (p : ∀ a, c (pal a)=a) (f : ∀ q, respects c (endp hk q)) :
    ∀ q : Rule m h, ruleOK hk q (value (assignment c) q) := by
  intro q
  let w := wires q
  let a := value (assignment c) q
  by_contra h
  have tr (i : Fin 15) : respects c
      (clauseEnd (loc (q,a)) (pal 1) (pal 0)
        (lit w.1 a.1) (lit w.2.1 a.2.1) (lit w.2.2 a.2.2) i) := by
    have H := f (.inr (.inr (.inr ((q,a),i))))
    simpa only [endp,clause_no hk (q,a) i h,actualClause] using H
  have eq : ∃ d : Fin 8→Fin 3, ∀ i, respects id
      (clauseEnd d 1 0 (colB (litTruth a.1 a.1)) (colB (litTruth a.2.1 a.2.1))
        (colB (litTruth a.2.2 a.2.2)) i) := by
    refine ⟨c ∘ loc (q,a),fun i => ?_⟩
    have e := tr i
    rw [respects_clause_map,p,p,lit_read p f,lit_read p f,lit_read p f] at e
    exact e
  exact ((pattern_mismatch a a).mp ((clause_color _ _ _).mp eq)) rfl

lemma build_color {m h l k : ℕ} (hk : k<2^h) (a : Sig m h→Bool)
    (ha : ∀ q, ruleOK hk q (value a q)) :
    ∃ c : Node m h l→Fin 3,
      (∀ j, c (pal j)=j) ∧ (∀ q, respects c (endp hk q)) ∧
      (∀ i, c (leftV i)=colB (a (.inl i))) ∧ ∀ s, c (rightV s)=colR (a (.inl s.1)) := by
  have obtain_clause (q : CI m h) : ∃ d : Fin 8→Fin 3, ¬ruleOK hk q.1 q.2 →
      ∀ i, respects id (clauseEnd d 1 0
        (colB (litTruth (a (wires q.1).1) q.2.1))
        (colB (litTruth (a (wires q.1).2.1) q.2.2.1))
        (colB (litTruth (a (wires q.1).2.2) q.2.2.2)) i) := by
    by_cases h : ruleOK hk q.1 q.2
    · exact ⟨fun _ => 0,fun e => (e h).elim⟩
    · have e : value a q.1≠q.2 := fun eq => h (eq ▸ ha q.1)
      obtain ⟨d,hd⟩ := (clause_color _ _ _).mpr ((pattern_mismatch _ _).mpr e)
      exact ⟨d,fun _ => hd⟩
  choose D hD using obtain_clause
  let col : Node m h l→Fin 3
    | .inl (.inl i) => colB (a (.inl i))
    | .inl (.inr s) => colR (a (.inl s.1))
    | .inr (.inl p) => p
    | .inr (.inr (.inl q)) => colB (a (.inr q))
    | .inr (.inr (.inr (.inl q))) => colB (!(a q))
    | .inr (.inr (.inr (.inr (.inl s)))) => colR (!(a (.inl s.1)))
    | .inr (.inr (.inr (.inr (.inr (q,i))))) => D q i
  have pos (s : Sig m h) : col (posV s)=colB (a s) := by cases s <;> rfl
  have litOK (s : Sig m h) (b : Bool) : col (lit s b)=colB (litTruth (a s) b) := by
    cases b
    · exact pos s
    · rfl
  refine ⟨col,fun _ => rfl,?_,fun _ => rfl,fun _ => rfl⟩
  intro q
  rcases q with j | (⟨s,j⟩ | (⟨s,j⟩ | ⟨q,j⟩))
  · fin_cases j <;> simp [endp,respects,col,pal] <;> decide
  · refine Fin.cases (show col (posV s)≠1 from (pos s).symm ▸ colB_ne_one _) (fun j => ?_) j
    fin_cases j
    · exact colB_ne_one _
    · change col (posV s)≠colB (!(a s))
      rw [pos]
      exact (oppB _ _).mpr rfl
  · refine Fin.cases (colR_ne_zero _) (fun j => ?_) j
    fin_cases j
    · exact colR_ne_zero _
    · exact (oppR _ _).mpr rfl
    · exact ((joinBits _ _).mpr rfl).1
    · exact ((joinBits _ _).mpr rfl).2
  · by_cases e : ruleOK hk q.1 q.2
    · simp only [endp]
      rw [clause_yes hk q j e]
      exact (by decide : (0:Fin 3)≠1)
    · simp only [endp]
      rw [clause_no hk q j e,actualClause]
      rw [respects_clause_map,litOK,litOK,litOK]
      exact hD q e j

lemma mem_count {m : ℕ} (s : Fin m→Bool) (S : Finset (Fin m)) (h : ∀ i,s i=true ↔ i∈S) :
    countBefore s m=S.card := by
  unfold countBefore
  congr 1
  ext i
  simp [i.isLt,h]

def absSite {m h l : ℕ} (b : K m→Fin l) (z : K m) : EdgeEnd (Node m h l) :=
  (leftV z.val.1,rightV (z.val.2,b z))

lemma abs_correct {m h l k : ℕ} (hm : m<2^h) (hk : k<2^h) (b : K m→Fin l)
    (X : Finset (K m)) (S : Finset (Fin m)) :
    (∃ c : Node m h l→Fin 3,
      (∀ a, c (pal a)=a) ∧ (∀ q, respects c (endp hk q)) ∧
      (∀ z, z∉X → respects c (absSite b z)) ∧ (∀ i, c (leftV i)=2 ↔ i∈S)) ↔
      S.card=k ∧ ∀ z : K m,z.val.1∈S → z.val.2∈S → z∈X := by
  constructor
  · rintro ⟨c,p,f,rel,h⟩
    let a := assignment c
    let s := a ∘ Sum.inl
    have hh (i : Fin m) : s i=true ↔ i∈S := by
      change decide (c (leftV i)=2)=true ↔ i∈S
      exact decide_eq_true_iff.trans (h i)
    have hc : countBefore s m=k := (check_count hm hk s).mp
      ⟨_,_,(rules_iff hk a).mp (check_read p f)⟩
    rw [mem_count s S hh] at hc
    refine ⟨hc,fun z ha hb => ?_⟩
    by_contra hn
    have e := rel z hn
    change c (posV (Sum.inl z.val.1))≠c (rightV (z.val.2,b z)) at e
    rw [(logic_read p f (Sum.inl z.val.1)).1,right_read p f] at e
    exact ((apart _ _).mp e) ⟨(hh _).mpr ha,(hh _).mpr hb⟩
  · rintro ⟨hS,clique⟩
    let s (i : Fin m) := decide (i∈S)
    have hp : countBefore s m=k := (mem_count s S (by simp [s])).trans hS
    obtain ⟨w,c,hc⟩ := (check_count hm hk s).mpr hp
    let a : Sig m h→Bool := Sum.elim s (Sum.elim (fun z => w z.1 z.2) (fun z => c z.1 z.2))
    have ha : ∀ q, ruleOK hk q (value a q) := (rules_iff hk a).mpr hc
    obtain ⟨col,hpal,hf,hL,hR⟩ := build_color hk a ha
    refine ⟨col,hpal,hf,?_,?_⟩
    · intro z hn
      change col (leftV z.val.1)≠col (rightV (z.val.2,b z))
      rw [hL,hR,apart]
      rintro ⟨ha,hb⟩
      exact hn (clique z (of_decide_eq_true ha) (of_decide_eq_true hb))
    · intro i
      rw [hL]
      change colB (decide (i∈S))=2 ↔ i∈S
      by_cases e : i∈S <;> simp [e,colB]

def shore {m h l : ℕ} : Node m h l → ℕ
  | .inl (.inl _) => 1
  | .inl (.inr _) => 2
  | .inr _ => 0

lemma no_release_fixed {m h l k : ℕ} (hk : k<2^h) (q : EdgeId m h l) :
    ¬ (shore (endp hk q).1=1 ∧ shore (endp hk q).2=2) ∧
    ¬ (shore (endp hk q).1=2 ∧ shore (endp hk q).2=1) := by
  rcases q with a | (⟨q,a⟩ | (⟨q,a⟩ | ⟨q,a⟩))
  · fin_cases a <;> simp [endp,shore,pal]
  · fin_cases a <;> cases q <;> simp [endp,logicEnd,shore,posV,negV,leftV,pal]
  · fin_cases a <;> simp [endp,rightEnd,shore,rightV,negR,negV,leftV,pal]
  · by_cases e : ruleOK hk q.1 q.2
    · simp only [endp]
      rw [clause_yes hk q a e]
      simp [shore,pal]
    · simp only [endp]
      rw [clause_no hk q a e,actualClause]
      fin_cases a <;> simp [clauseEnd,shore,loc,pal]

lemma edge_eq {V : Type} [DecidableEq V] {a b c d : V} (hn : a≠b)
    (h : eg a b=eg c d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have ha : a∈eg c d := h ▸ (by simp [eg] : a∈eg a b)
  have hb : b∈eg c d := h ▸ (by simp [eg] : b∈eg a b)
  simp only [eg,mem_insert,mem_singleton] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hn (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (hn (ha.trans hb.symm)).elim

lemma distinct_bounds (m t h : ℕ) (hm : 0 < m) (ht : 0 < t) (hh : 0 < h) :
    Fintype.card (Node m h (16*t*h)) ≤ 4096*(4*t*h*m+1) ∧
    Fintype.card (EdgeId m h (16*t*h)) ≤ 4096*(4*t*h*m+1) := by
  have ht₁ : 1 ≤ t := ht
  have hm₁ : 1 ≤ m := hm
  have hh₁ : 1 ≤ h := hh
  have a := Nat.mul_le_mul_right (m*h) ht₁
  have b := Nat.mul_le_mul_right m hh₁
  have c := Nat.mul_le_mul_right h hm₁
  norm_num [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  constructor <;> nlinarith only [a,b,c]

def joinEmb {A B V : Type} (f : A ↪ V) (g : B ↪ V) (disj : ∀ a b, f a≠g b) : A⊕B ↪ V :=
  ⟨Sum.elim f g,by
    rintro (a | b) (a' | b') e
    · exact congrArg Sum.inl (f.injective e)
    · exact (disj _ _ e).elim
    · exact (disj _ _ e.symm).elim
    · exact congrArg Sum.inr (g.injective e)⟩

def stretch {V W : Type} (f : V ↪ W) (c : V→Fin 3) (w : W) : Fin 3 :=
  if h : ∃ a, f a=w then c (Classical.choose h) else 0

lemma stretch_at {V W : Type} (f : V ↪ W) (c : V→Fin 3) (a : V) :
    stretch f c (f a)=c a := by
  unfold stretch
  have E : ∃ v, f v=f a := ⟨a,rfl⟩
  rw [dif_pos E]
  apply congrArg c
  apply f.injective
  exact Classical.choose_spec E

def edgeOf {V W : Type} [DecidableEq W] (f : V ↪ W) (x : EdgeEnd V) :=
  eg (f x.1) (f x.2)

lemma local_pal {m h l k : ℕ} (hk : k<2^h) {a b : Fin 3} (hn : a≠b) :
    ∃ q : EdgeId m h l,
      (endp hk q = (pal a,pal b)) ∨ (endp hk q=(pal b,pal a)) := by
  fin_cases a <;> fin_cases b <;> try contradiction
  · exact ⟨.inl 0,Or.inl rfl⟩
  · exact ⟨.inl 2,Or.inr rfl⟩
  · exact ⟨.inl 0,Or.inr rfl⟩
  · exact ⟨.inl 1,Or.inl rfl⟩
  · exact ⟨.inl 2,Or.inl rfl⟩
  · exact ⟨.inl 1,Or.inr rfl⟩

lemma physical {v m t h : ℕ} (hm : 2 ≤ m) (ht : 0 < t) (hh : m<2^h)
    (hv : 4096*(4*t*h*m+1)≤v) (A : Finset (Finset (Fin v)))
    (ha : A⊆pairs v) (hd : (pairs v).card≤t*A.card) :
    ∃ (site : K m ↪ Finset (Fin v)) (member : Fin m ↪ Fin v) (palette : Fin 3 ↪ Fin v),
      (∀ z, site z ∈ A) ∧
      ∀ k : ℕ, k ≤ m →
        ∃ F : Finset (Finset (Fin v)), F ⊆ pairs v ∧ F.card ≤ 4096*(4*t*h*m+1) ∧
          (∀ z, site z ∉ F) ∧ (∀ a b, a ≠ b → eg (palette a) (palette b) ∈ F) ∧
          ∀ (X : Finset (K m)) (S : Finset (Fin m)),
            let G := F ∪ ((univ \ X).image (fun z => site z))
            ((∃ col : Fin v → Fin 3, (∀ a, col (palette a) = a) ∧
              (∀ u w : Fin v, eg u w ∈ G → col u ≠ col w) ∧
              (∀ i, col (member i) = 2 ↔ i ∈ S)) ↔
              S.card = k ∧ ∀ z : K m, z.val.1 ∈ S → z.val.2 ∈ S → z ∈ X) := by
  classical
  let l := 16*t*h
  obtain ⟨r,f,disj,bind⟩ := dense_banks hm ht hh hv A ha hd
  let base : Base m l ↪ Fin v := joinEmb r f (fun i p => Ne.symm (disj p i))
  have hpos : 0<h := by
    by_contra! hn
    have : h=0 := by omega
    subst h
    simp at hh
    omega
  obtain ⟨nl,el⟩ := distinct_bounds m t h (by omega) ht hpos
  have hc : Fintype.card (Spare m h l) ≤ Fintype.card (complementType base) := by
    rw [compl_card,Fintype.card_fin]
    have e := nl.trans hv
    change Fintype.card (Node m h l) ≤ v at e
    rw [Fintype.card_sum] at e
    omega
  obtain ⟨spare⟩ := Function.Embedding.nonempty_of_card_le hc
  let zmap : Node m h l ↪ Fin v :=
    joinEmb base (spare.trans (Function.Embedding.subtype _)) (fun a b eq => (spare b).prop ⟨a,eq⟩)
  have L (i : Fin m) : zmap (leftV i)=r i := rfl
  have R (p : Slot m l) : zmap (rightV p)=f p := rfl
  let member : Fin m ↪ Fin v := ⟨fun i => zmap (leftV i),fun i j e => by
    exact Sum.inl.inj (Sum.inl.inj (zmap.injective e))⟩
  let palette : Fin 3 ↪ Fin v := ⟨fun i => zmap (pal i),fun i j e => by
    exact Sum.inl.inj (Sum.inr.inj (zmap.injective e))⟩
  have poss (z : K m) : ∃ b : Fin l,eg (r z.val.1) (f (z.val.2,b))∈A := bind _ _
  choose b hb using poss
  let func (z : K m) := edgeOf zmap (absSite b z)
  have inj : Function.Injective func := by
    intro i j he
    have d : zmap (leftV i.val.1) ≠ zmap (rightV (i.val.2,b i)) := (disj _ _).symm
    change eg (zmap (leftV i.val.1)) (zmap (rightV (i.val.2,b i))) =
        eg (zmap (leftV j.val.1)) (zmap (rightV (j.val.2,b j))) at he
    rcases edge_eq d he with ⟨hh₁,hh₂⟩ | ⟨hh₁,hh₂⟩
    · have e₁ : i.val.1=j.val.1 := Sum.inl.inj (Sum.inl.inj (zmap.injective hh₁))
      have e₂ : i.val.2=j.val.2 := by
        exact congrArg (fun p : Slot m l => p.1) (Sum.inr.inj (Sum.inl.inj (zmap.injective hh₂)))
      exact Subtype.ext (Prod.ext e₁ e₂)
    · exact (disj _ _ hh₁.symm).elim
  let site : K m ↪ Finset (Fin v) := ⟨func,inj⟩
  refine ⟨site,member,palette,(fun z => hb z),fun k hk => ?_⟩
  have hk' := hk.trans_lt hh
  let F := (univ : Finset (EdgeId m h l)).image (fun q => edgeOf zmap (endp hk' q))
  have fvalid (q : EdgeId m h l) : (endp hk' q).1 ≠ (endp hk' q).2 := by
    let S : Finset (Fin m) := (univ : Finset (Fin k)).map (Fin.castLEEmb hk)
    have hS : S.card=k := by simp [S]
    obtain ⟨col,_,proper,_,_⟩ := (abs_correct hh hk' b univ S).mpr ⟨hS,fun _ _ _ => mem_univ _⟩
    intro he
    exact proper q (congrArg col he)
  have Fsub : F⊆pairs v := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,eg_card (fun e => fvalid q (zmap.injective e))⟩
  have sizeF : F.card≤4096*(4*t*h*m+1) := (card_image_le.trans (by simpa using el))
  have free (z : K m) : site z∉F := by
    intro he
    obtain ⟨q,_,eq⟩ := mem_image.mp he
    have d : zmap (leftV z.val.1) ≠ zmap (rightV (z.val.2,b z)) := (disj _ _).symm
    have ep : eg (zmap (leftV z.val.1)) (zmap (rightV (z.val.2,b z))) =
        eg (zmap (endp hk' q).1) (zmap (endp hk' q).2) := eq.symm
    rcases edge_eq d ep with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
    · apply (no_release_fixed hk' q).1
      rw [←zmap.injective e₁,←zmap.injective e₂]
      exact ⟨rfl,rfl⟩
    · apply (no_release_fixed hk' q).2
      rw [←zmap.injective e₁,←zmap.injective e₂]
      exact ⟨rfl,rfl⟩
  have palette_edges (i j : Fin 3) (hij : i≠j) : eg (palette i) (palette j)∈F := by
    obtain ⟨q,e | e⟩ := local_pal (m:=m) (l:=l) hk' hij
    · exact mem_image.mpr ⟨q,mem_univ _,by rw [e]; rfl⟩
    · refine mem_image.mpr ⟨q,mem_univ _,?_⟩
      rw [e]
      exact eg_swap _ _
  refine ⟨F,Fsub,sizeF,free,palette_edges,fun X S => ?_⟩
  let G := F∪((univ\X).image (fun z => site z))
  have rel_mem (q : K m) (h : q∉X) : edgeOf zmap (absSite b q) ∈ G :=
    mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,h⟩))
  have fix_mem (q : EdgeId m h l) : edgeOf zmap (endp hk' q) ∈ G :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  constructor
  · rintro ⟨col,p,legal,marks⟩
    apply (abs_correct hh hk' b X S).mp
    exact ⟨col ∘ zmap,p,fun q => legal _ _ (fix_mem q),fun z h => legal _ _ (rel_mem z h),marks⟩
  · intro he
    obtain ⟨col,p,legal,mark,hmem⟩ := (abs_correct hh hk' b X S).mpr he
    let c := stretch zmap col
    have read (x : Node m h l) : c (zmap x)=col x := stretch_at zmap col x
    have protect (x : EdgeEnd (Node m h l)) {u w : Fin v} (e : edgeOf zmap x=eg u w)
        (hneq : respects col x) : c u≠c w := by
      have d : zmap x.1≠zmap x.2 := fun e => hneq (congrArg col (zmap.injective e))
      rcases edge_eq d e with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
      · rw [←e₁,←e₂,read,read]
        exact hneq
      · rw [←e₁,←e₂,read,read]
        exact Ne.symm hneq
    refine ⟨c,(fun a => (read (pal a)).trans (p a)),?_,fun i => ?_⟩
    · intro u w he
      rcases mem_union.mp he with he | he
      · obtain ⟨q,_,e⟩ := mem_image.mp he
        exact protect _ e (legal q)
      · obtain ⟨q,hq,e⟩ := mem_image.mp he
        exact protect _ e (mark q (mem_sdiff.mp hq).2)
    · change c (zmap (leftV i))=2 ↔ _
      rw [read]
      exact hmem i

end

end PEqualNP.Outside.L_lib_2841_aux

namespace PEqualNP.Outside.L_lib_2841_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open scoped Classical

noncomputable section Transfer

def constant (b : Bool) : Gate := ⟨if b then .and else .or, []⟩

def source (n d : ℕ) (port : Fin d → ℕ) (i : ℕ) : ℕ :=
  if h : i < d then port ⟨i,h⟩ else n+2+(i-d)

def flips {α : Type} (C : Circuit) (input : α → List Bool) (ok : α → Prop)
    (base : α) (d j : ℕ) : Prop :=
  ∃ u, ok u ∧ (C.wires (input u)).getD (d+j) false ≠
    (C.wires (input base)).getD (d+j) false

def nts (C : Circuit) : Finset ℕ :=
  (Finset.range C.size).filter (fun j => (gateAt C j).op = .not)

def varying {α : Type} (C : Circuit) (input : α → List Bool) (ok : α → Prop)
    (base : α) (d : ℕ) : Finset ℕ :=
  (nts C).filter (flips C input ok base d)

def transGate {α : Type} (C : Circuit) (input : α → List Bool) (ok : α → Prop)
    (base : α) (n d : ℕ) (port : Fin d → ℕ) (j : Fin C.size) : Gate :=
  let g := gateAt C j
  if g.op = .not ∧ ¬ flips C input ok base d j then
    constant ((C.wires (input base)).getD (d+j) false)
  else
    ⟨g.op, g.inputs.map (source n d port)⟩

def transCircuit {α : Type} (C : Circuit) (input : α → List Bool) (ok : α → Prop)
    (base : α) (n d : ℕ) (port : Fin d → ℕ) : Circuit :=
  ⟨[constant false, constant true] ++ List.ofFn (transGate C input ok base n d port),
    source n d port C.output⟩

lemma source_base {n d : ℕ} {port : Fin d → ℕ} (hp : ∀ j, port j < n+2) :
    ∀ i b : ℕ, i < d+b → source n d port i < n+2+b := by
  intro i b hi
  by_cases h : i < d
  · rw [source, dif_pos h]
    exact lt_of_lt_of_le (hp _) (Nat.le_add_right ..)
  · rw [source, dif_neg h]
    omega

lemma trans_size {α : Type} (C : Circuit) (input : α → List Bool) (ok : α → Prop)
    (base : α) (n d : ℕ) (port : Fin d → ℕ) :
    (transCircuit C input ok base n d port).size = C.size+2 := by
  change ([constant false,constant true] ++ List.ofFn (transGate C input ok base n d port)).length =
    C.size + 2
  simp only [List.length_append, List.length_cons,
    List.length_nil, List.length_ofFn]
  omega

lemma gateAt_get (C : Circuit) (j : Fin C.size) :
    gateAt C j = C.gates[j.val]'j.isLt := by
  rw [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt]
  rfl

lemma trans_index {α : Type} (C : Circuit) (input : α → List Bool) (ok : α → Prop)
    (base : α) (n d : ℕ) (port : Fin d → ℕ) (j : Fin C.size) :
    gateAt (transCircuit C input ok base n d port) (2+j.val) =
      transGate C input ok base n d port j := by
  change ([constant false,constant true] ++ List.ofFn (transGate C input ok base n d port)).getD
    (2+j.val) _ = _
  rw [List.getD_append_right _ _ _ _ (by simp)]
  have e : 2+j.val-[constant false,constant true].length = j.val := by simp
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos j.isLt]
  rfl

lemma trans_zero {α : Type} (C : Circuit) (input : α → List Bool) (ok : α → Prop)
    (base : α) (n d : ℕ) (port : Fin d → ℕ) :
    gateAt (transCircuit C input ok base n d port) 0 = constant false := rfl

lemma trans_one {α : Type} (C : Circuit) (input : α → List Bool) (ok : α → Prop)
    (base : α) (n d : ℕ) (port : Fin d → ℕ) :
    gateAt (transCircuit C input ok base n d port) 1 = constant true := rfl

lemma constant_eval (b : Bool) : (constant b).op.eval [] = b := by
  cases b <;> rfl

lemma constant_spec (b : Bool) :
    (constant b).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (constant b).inputs.length ≤ 2 := by
  cases b <;> simp [constant]

lemma constant_not (b : Bool) : (constant b).op ≠ .not := by
  cases b <;> simp [constant]

lemma transGate_not {α : Type} (C : Circuit) (input : α → List Bool) (ok : α → Prop)
    (base : α) (n d : ℕ) (port : Fin d → ℕ) (j : Fin C.size) :
    (transGate C input ok base n d port j).op = .not ↔
      (gateAt C j).op = .not ∧ flips C input ok base d j := by
  by_cases h : (gateAt C j).op = .not ∧ ¬ flips C input ok base d j
  · simp [transGate, h, constant_not, h.2]
  · simp only [transGate, if_neg h]
    tauto

lemma trans_nts {α : Type} (C : Circuit) (input : α → List Bool) (ok : α → Prop)
    (base : α) (n d : ℕ) (port : Fin d → ℕ) :
    nts (transCircuit C input ok base n d port) =
      (varying C input ok base d).map ⟨fun j => 2+j, by
        intro i j h
        dsimp at h
        omega⟩ := by
  ext j
  simp only [nts, varying, Finset.mem_filter, Finset.mem_range, Finset.mem_map,
    Function.Embedding.coeFn_mk, trans_size]
  constructor
  · rintro ⟨hj,hop⟩
    have htwo : 2 ≤ j := by
      by_contra! h
      interval_cases j <;> simp_all [trans_zero, trans_one, constant_not]
    let a : Fin C.size := ⟨j-2, by omega⟩
    have he : 2+a.val = j := by dsimp [a]; omega
    rw [← he, trans_index] at hop
    have ht := (transGate_not C input ok base n d port a).mp hop
    exact ⟨a.val, ⟨⟨a.isLt,ht.1⟩,ht.2⟩, he⟩
  · rintro ⟨a,⟨⟨ha,hop⟩,hf⟩,rfl⟩
    change 2+a < C.size+2 ∧ (gateAt (transCircuit C input ok base n d port) (2+a)).op = .not
    refine ⟨by omega, ?_⟩
    rw [show 2+a = 2+(⟨a,ha⟩ : Fin C.size).val from rfl, trans_index,
      transGate_not]
    exact ⟨hop,hf⟩

lemma trans_fanin {α : Type} (C : Circuit) (input : α → List Bool) (ok : α → Prop)
    (base : α) (n d : ℕ) (port : Fin d → ℕ) (hf : FanInTwo C) :
    FanInTwo (transCircuit C input ok base n d port) := by
  intro g hg
  have hh := List.mem_append.mp hg
  rcases hh with h | h
  · rcases (by simpa using h : g = constant false ∨ g = constant true) with rfl | rfl
    all_goals exact constant_spec _
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    by_cases h : (gateAt C j).op = .not ∧ ¬ flips C input ok base d j
    · rw [transGate, if_pos h]
      exact constant_spec _
    · rw [transGate, if_neg h]
      have hj := hf (gateAt C j) (by rw [gateAt_get]; exact List.getElem_mem j.isLt)
      simpa using hj

lemma trans_back {α : Type} (C : Circuit) (input : α → List Bool) (ok : α → Prop)
    (base : α) (n d : ℕ) (port : Fin d → ℕ) (hp : ∀ j, port j < n+2)
    (hb : ReadsBack d C) : ReadsBack n (transCircuit C input ok base n d port) := by
  intro j hj i hi
  change j < (transCircuit C input ok base n d port).size at hj
  rw [trans_size] at hj
  by_cases h : 2 ≤ j
  · let a : Fin C.size := ⟨j-2,by omega⟩
    have he : j = 2+a.val := by dsimp [a]; omega
    rw [he, trans_index, transGate] at hi
    split at hi
    · simp [constant] at hi
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
      have ht := source_base hp k a (hb a a.isLt k hk)
      omega
  · interval_cases j <;> simp [trans_zero, trans_one, constant] at hi

def tick (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) := gs.foldl tick w

lemma run_read (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (tick w g)).getD i false = w.getD i false
    rw [ih _ (by simp [tick]; omega), tick, List.getD_append _ _ _ _ hi]

lemma run_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    let g := gs[j]'hj
    (run gs w).getD (w.length+j) false =
      g.op.eval (g.inputs.map fun i => (run gs w).getD i false) ∨
      ∃ i ∈ g.inputs, w.length+j ≤ i := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    change (run gs (tick w g)).getD (w.length+j) false = _ ∨ _
    cases j with
    | zero =>
      change (run gs (tick w g)).getD (w.length+0) false =
        g.op.eval (g.inputs.map (fun i => (run gs (tick w g)).getD i false)) ∨
        ∃ i ∈ g.inputs, w.length+0 ≤ i
      by_cases h : ∃ i ∈ g.inputs, w.length ≤ i
      · exact Or.inr h
      · left
        simp only [Nat.add_zero]
        have er : ∀ i < w.length, (run gs (tick w g)).getD i false = w.getD i false := by
          intro i hi
          rw [run_read _ _ _ (by simp [tick]; omega), tick, List.getD_append _ _ _ _ hi]
        have hmap : g.inputs.map (fun i => (run gs (tick w g)).getD i false) =
            g.inputs.map (fun i => w.getD i false) :=
          List.map_congr_left fun i hi => er i (by
            by_contra! hle
            exact h ⟨i,hi,hle⟩)
        rw [hmap, run_read _ _ _ (by simp [tick]), tick,
          List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
        rfl
    | succ j =>
      change j+1 < gs.length+1 at hj
      have he : (tick w g).length+j = w.length+(j+1) := by simp [tick]; omega
      simpa only [he, List.getElem_cons_succ, run, List.foldl_cons] using
        ih (tick w g) j (by omega)

lemma wires_gate (C : Circuit) (d : ℕ) (x : List Bool) (hx : x.length = d)
    (h : ReadsBack d C) (j : ℕ) (hj : j < C.size) :
    (C.wires x).getD (d+j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires x).getD i false) := by
  have eg : gateAt C j = C.gates[j]'hj := gateAt_get C ⟨j,hj⟩
  have e := run_gate C.gates x j hj
  change (run C.gates x).getD (d+j) false = _
  rw [hx, ← eg] at e
  exact e.resolve_right fun ⟨i,hi,hn⟩ => (Nat.not_lt.mpr hn) (h j hj i hi)

lemma trans_eval {α : Type} (C : Circuit) (input : α → List Bool) (ok : α → Prop)
    (base : α) (n d : ℕ) (port : Fin d → ℕ) (hp : ∀ j, port j < n+2)
    (hb : ReadsBack d C) (ho : C.output < d+C.size) (u : α) (hu : ok u)
    (x : List Bool) (hx : x.length = n) (hy : (input u).length = d)
    (hi : ∀ j : Fin d, (x++[false,true]).getD (port j) false = (input u).getD j false) :
    (transCircuit C input ok base n d port).eval x = C.eval (input u) := by
  let D := transCircuit C input ok base n d port
  have hD := trans_back C input ok base n d port hp hb
  have hs : D.size = C.size+2 := trans_size C input ok base n d port
  have hprefix : ∀ k < n+2, (D.wires x).getD k false = (x++[false,true]).getD k false := by
    intro k hk
    change (run ([constant false, constant true] ++ _) x).getD k false = _
    have hc : run [constant false, constant true] x = x++[false,true] := by
      simp [run, tick, constant, GateOp.eval]
    rw [run, List.foldl_append]
    change (run _ (run [constant false, constant true] x)).getD k false = _
    rw [hc]
    exact run_read _ _ _ (by simpa [hx] using hk)
  have key : ∀ i < d+C.size,
      (D.wires x).getD (source n d port i) false = (C.wires (input u)).getD i false := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hib
      by_cases h : i < d
      · rw [source, dif_pos h, hprefix _ (hp _), hi]
        exact (run_read C.gates (input u) i (hy ▸ h)).symm
      · let a : Fin C.size := ⟨i-d,by omega⟩
        have ha : i = d+a.val := by dsimp [a]; omega
        have hd : 2+a.val < D.size := by have := a.isLt; omega
        have hw : source n d port i = n+(2+a.val) := by
          rw [source, dif_neg h]
          dsimp [a]
          omega
        rw [hw, wires_gate D n x hx hD _ hd, trans_index]
        by_cases hf : (gateAt C a).op = .not ∧ ¬ flips C input ok base d a
        · rw [transGate, if_pos hf]
          change (constant _).op.eval [] = _
          rw [constant_eval, ha]
          by_contra hneq
          exact hf.2 ⟨u,hu,Ne.symm hneq⟩
        · rw [transGate, if_neg hf, ha, wires_gate C d (input u) hy hb _ a.isLt]
          simp only [List.map_map, Function.comp_apply]
          congr 1
          apply List.map_congr_left
          intro k hk
          have hki := hb a a.isLt k hk
          exact ih k (by omega) (by omega)
  exact key C.output ho

lemma transfer {α : Type} (C : Circuit) (input : α → List Bool) (ok : α → Prop)
    (base : α) (n d : ℕ) (port : Fin d → ℕ) (hp : ∀ j, port j < n+2)
    (hf : FanInTwo C) (hb : ReadsBack d C) (ho : C.output < d+C.size) :
    ∃ D : Circuit, FanInTwo D ∧ ReadsBack n D ∧ D.output < n+D.size ∧
      D.size ≤ C.size+2 ∧ (nts D).card ≤ (varying C input ok base d).card ∧
      ((varying C input ok base d).card = 0 → Monotone2 D) ∧
      ∀ u, ok u → ∀ x : List Bool, x.length = n → (input u).length = d →
        (∀ j : Fin d, (x++[false,true]).getD (port j) false = (input u).getD j false) →
        D.eval x = C.eval (input u) := by
  let D := transCircuit C input ok base n d port
  have hs : D.size = C.size+2 := trans_size C input ok base n d port
  have hfan := trans_fanin C input ok base n d port hf
  have hcount : (nts D).card = (varying C input ok base d).card := by
    change (nts (transCircuit C input ok base n d port)).card = _
    rw [trans_nts, Finset.card_map]
  refine ⟨D,hfan,trans_back C input ok base n d port hp hb,?_,hs.le,hcount.le,?_,?_⟩
  · change source n d port C.output < n+D.size
    have hh := source_base hp C.output C.size ho
    omega
  · intro hz g hg
    obtain ⟨hops,hlen⟩ := hfan g hg
    refine ⟨?_,hlen⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hops ⊢
    rcases hops with ha|ho|hn
    · exact Or.inl ha
    · exact Or.inr ho
    · obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hg
      have hm : j ∈ nts D := by
        simp only [nts, Finset.mem_filter, Finset.mem_range]
        exact ⟨hj, (congrArg Gate.op ((gateAt_get D ⟨j,hj⟩).trans he)).trans hn⟩
      rw [Finset.card_eq_zero.mp (hcount.trans hz)] at hm
      exact (Finset.notMem_empty _ hm).elim
  · exact trans_eval C input ok base n d port hp hb ho

end Transfer

end PEqualNP.Outside.L_lib_2841_aux

namespace PEqualNP.Outside.L_lib_2841_aux

open Finset
open scoped Classical

noncomputable section Release

def pairEmb (m : ℕ) : K m ↪ Finset (Fin m) where
  toFun z := eg z.val.1 z.val.2
  inj' := by
    intro a b he
    rcases edge_eq a.property.ne he with he | he
    · exact Subtype.ext (Prod.ext he.1 he.2)
    · exact False.elim (b.property.not_gt (by simpa only [← he.1, ← he.2] using a.property))

lemma card_K (m : ℕ) : Fintype.card (K m) = m.choose 2 := by
  have e : (univ : Finset (K m)).map (pairEmb m) = univ.powersetCard 2 := by
    ext z
    simp only [mem_map, mem_univ, true_and, mem_powersetCard, subset_univ, pairEmb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨a,rfl⟩
      exact eg_card a.property.ne
    · intro hz
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hz
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨⟨(a,b),h⟩,rfl⟩
      · exact ⟨⟨(b,a),h⟩,eg_swap _ _⟩
  simpa only [card_map, card_univ, card_powersetCard, Fintype.card_fin] using congrArg card e

lemma get_ofFn {n : ℕ} (f : Fin n → Bool) (j : Fin n) :
    (List.ofFn f).getD j false = f j := by simp [List.getD_eq_getElem?_getD]

def matrixInput {m : ℕ} (x : Fin m → Fin m → Bool) : List Bool :=
  (List.finRange m).flatMap (fun i => List.ofFn (x i))

lemma matrix_ofFn {m : ℕ} (x : Fin m → Fin m → Bool) :
    matrixInput x = List.ofFn (fun a : Fin (m*m) => x (finProdFinEquiv.symm a).1
      (finProdFinEquiv.symm a).2) := by
  rw [List.ofFn_mul]
  unfold matrixInput
  change (List.ofFn (fun i : Fin m => i)).flatMap (fun i => List.ofFn (x i)) = _
  change ((List.ofFn (fun i : Fin m => i)).map (fun i => List.ofFn (x i))).flatten = _
  rw [List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have ev : i.val*m+j.val = (finProdFinEquiv (i,j)).val := by
    change i.val*m+j.val = j.val+m*i.val
    ac_rfl
  have hb : i.val*m+j.val < m*m := ev ▸ (finProdFinEquiv (i,j)).isLt
  have ea : (⟨i.val*m+j.val, hb⟩ : Fin (m*m)) = finProdFinEquiv (i,j) := Fin.ext ev
  rw [ea, Equiv.symm_apply_apply]

lemma matrix_length {m : ℕ} (x : Fin m → Fin m → Bool) :
    (matrixInput x).length = m*m := by simp [matrix_ofFn]

lemma matrix_get {m : ℕ} (x : Fin m → Fin m → Bool) (p : Fin m × Fin m) :
    (matrixInput x).getD (finProdFinEquiv p).val false = x p.1 p.2 := by
  rw [matrix_ofFn, get_ofFn, Equiv.symm_apply_apply]

def available {v m : ℕ} (site : K m ↪ Finset (Fin v)) : Finset (Finset (Fin v)) :=
  univ.map site

def release {v m : ℕ} (site : K m ↪ Finset (Fin v)) (x : Fin m → Fin m → Bool) :
    Finset (Finset (Fin v)) := (univ.filter (fun z : K m => x z.val.1 z.val.2 = false)).map site

lemma release_sub {v m : ℕ} (site : K m ↪ Finset (Fin v)) (x : Fin m → Fin m → Bool) :
    release site x ⊆ available site := by
  intro e he
  obtain ⟨p,_,rfl⟩ := mem_map.mp he
  exact mem_map.mpr ⟨p,mem_univ _,rfl⟩

lemma release_mem {v m : ℕ} (site : K m ↪ Finset (Fin v)) (x : Fin m → Fin m → Bool)
    (z : K m) : site z ∈ release site x ↔ x z.val.1 z.val.2 = false := by
  rw [release, mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    rw [site.injective he] at ha
    exact (mem_filter.mp ha).2
  · intro h
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

def positives {m : ℕ} (x : Fin m → Fin m → Bool) : Finset (K m) :=
  univ.filter (fun z : K m => x z.val.1 z.val.2 = true)

lemma release_eq {v m : ℕ} (site : K m ↪ Finset (Fin v)) (x : Fin m → Fin m → Bool) :
    release site x = (univ \ positives x).image (fun z => site z) := by
  ext a
  simp only [release, positives, mem_map, mem_image, mem_filter,
    mem_sdiff, mem_univ, true_and]
  simp only [Bool.not_eq_true]

lemma release_color {v m k : ℕ} {F : Finset (Finset (Fin v))}
    (site : K m ↪ Finset (Fin v)) (member : Fin m ↪ Fin v) (palette : Fin 3 ↪ Fin v)
    (hp : ∀ a b, a ≠ b → eg (palette a) (palette b) ∈ F)
    (hc : ∀ (X : Finset (K m)) (S : Finset (Fin m)),
      let G := F ∪ ((univ \ X).image (fun z => site z))
      ((∃ col : Fin v → Fin 3, (∀ a, col (palette a) = a) ∧
        (∀ u w : Fin v, eg u w ∈ G → col u ≠ col w) ∧
        (∀ i, col (member i) = 2 ↔ i ∈ S)) ↔
        S.card = k ∧ ∀ z : K m, z.val.1 ∈ S → z.val.2 ∈ S → z ∈ X))
    (x : Fin m → Fin m → Bool) :
    (∃ col : Fin v → Fin 3, ∀ u w : Fin v, eg u w ∈ F ∪ release site x → col u ≠ col w) ↔
      ∃ S : Finset (Fin m), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → x i j = true := by
  rw [release_eq]
  constructor
  · rintro ⟨col,hcol⟩
    have hi : Function.Injective (col ∘ palette) := by
      intro a b h
      by_contra hab
      exact hcol _ _ (mem_union_left _ (hp _ _ hab)) h
    let e := Equiv.ofBijective (col ∘ palette) ⟨hi, Finite.surjective_of_injective hi⟩
    let c := e.symm ∘ col
    let S := (univ : Finset (Fin m)).filter (fun i => c (member i) = 2)
    have hpal a : c (palette a) = a := e.symm_apply_apply a
    have hgood : ∀ u w : Fin v,
        eg u w ∈ F ∪ ((univ \ positives x).image (fun z => site z)) → c u ≠ c w :=
      fun u w h he => hcol u w h (e.symm.injective he)
    obtain ⟨sz,hh⟩ := (hc (positives x) S).mp
      ⟨c,hpal,hgood,fun i => by simp [S]⟩
    refine ⟨S,sz,fun i hi j hj hij => ?_⟩
    exact (mem_filter.mp (hh ⟨(i,j),hij⟩ hi hj)).2
  · rintro ⟨S,hs,hS⟩
    have hh (a : K m) (h₁ : a.val.1 ∈ S) (h₂ : a.val.2 ∈ S) : a ∈ positives x :=
      mem_filter.mpr ⟨mem_univ _,hS _ h₁ _ h₂ a.property⟩
    obtain ⟨c,_,h,_⟩ := (hc (positives x) S).mpr ⟨hs,hh⟩
    exact ⟨c,h⟩

def portEdge {v m : ℕ} (site : K m ↪ Finset (Fin v)) (F : Finset (Finset (Fin v)))
    (e : Finset (Fin v)) : ℕ :=
  if e ∈ F then m*m
  else if h : ∃ z, site z = e then (finProdFinEquiv (Classical.choose h).val).val
  else m*m+1

def portWire {v m d : ℕ} (site : K m ↪ Finset (Fin v)) (F : Finset (Finset (Fin v)))
    (tag : Fin d → Option (Finset (Fin v))) (base : Fin d → Bool) (j : Fin d) : ℕ :=
  (tag j).elim (m*m+(base j).toNat) (portEdge site F)

lemma port_bound {v m d : ℕ} (site : K m ↪ Finset (Fin v)) (F : Finset (Finset (Fin v)))
    (tag : Fin d → Option (Finset (Fin v))) (base : Fin d → Bool) (j : Fin d) :
    portWire site F tag base j < m*m+2 := by
  unfold portWire
  cases he : tag j with
  | none => simp only [Option.elim_none]; cases base j <;> simp
  | some e =>
    simp only [Option.elim_some]
    unfold portEdge
    split
    · omega
    · split
      · exact (finProdFinEquiv _).isLt.trans (by omega)
      · omega

lemma const_read {m : ℕ} (x : Fin m → Fin m → Bool) (b : Bool) :
    (matrixInput x ++ [false,true]).getD (m*m+b.toNat) false = b := by
  rw [List.getD_append_right _ _ _ _ (by rw [matrix_length]; omega), matrix_length,
    Nat.add_sub_cancel_left]
  cases b <;> rfl

lemma same_decide {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hp : P
  · rw [decide_eq_true hp, decide_eq_true (h.mp hp)]
  · rw [decide_eq_false hp, decide_eq_false (hp ∘ h.mpr)]

lemma port_read {v m d : ℕ} (site : K m ↪ Finset (Fin v)) (F : Finset (Finset (Fin v)))
    (tag : Fin d → Option (Finset (Fin v))) (base : Fin d → Bool) (j : Fin d)
    (x : Fin m → Fin m → Bool) :
    (matrixInput x ++ [false,true]).getD (portWire site F tag base j) false =
      (tag j).elim (base j) (fun e => decide (e ∉ F ∪ release site x)) := by
  unfold portWire
  cases he : tag j with
  | none => exact const_read x _
  | some e =>
    simp only [Option.elim_some]
    unfold portEdge
    by_cases hf : e ∈ F
    · rw [if_pos hf, show m*m = m*m+false.toNat from (Nat.add_zero _).symm, const_read]
      exact (decide_eq_false (fun hb => hb (mem_union_left (release site x) hf))).symm
    · rw [if_neg hf]
      by_cases hh : ∃ z, site z = e
      · rw [dif_pos hh, List.getD_append _ _ _ _
          (by rw [matrix_length]; exact (finProdFinEquiv _).isLt), matrix_get]
        have hr : e ∈ release site x ↔
            x (Classical.choose hh).val.1 (Classical.choose hh).val.2 = false := by
          simpa only [Classical.choose_spec hh] using release_mem site x (Classical.choose hh)
        by_cases hb : x (Classical.choose hh).val.1 (Classical.choose hh).val.2 = false
        · rw [hb]
          exact (decide_eq_false (fun h => h (mem_union_right _ (hr.mpr hb)))).symm
        · have htrue : x (Classical.choose hh).val.1 (Classical.choose hh).val.2 = true := by
            simpa only [Bool.not_eq_false] using hb
          rw [htrue]
          refine (decide_eq_true ?_).symm
          intro h
          exact (mem_union.mp h).elim hf (fun he => hb (hr.mp he))
      · rw [dif_neg hh]
        change (matrixInput x ++ [false,true]).getD (m*m+true.toNat) false = _
        rw [const_read]
        apply Eq.symm
        apply decide_eq_true
        intro hm
        rcases mem_union.mp hm with hf' | hr
        · exact hf hf'
        · obtain ⟨z,_,he⟩ := mem_map.mp hr
          exact hh ⟨z,he⟩

end Release

end PEqualNP.Outside.L_lib_2841_aux

theorem PEqualNP.Outside.L_lib_2841 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ c : ℕ, 0 < c ∧ ∀ v m t h k : ℕ, 2 ≤ m → 0 < t → m < 2^h → k ≤ m →
  c*(4*t*h*m+1) ≤ v →
  let V := Fin v
  let pairs := (Finset.univ : Finset (Finset V)).filter (fun e => e.card = 2)
  ∀ A : Finset (Finset V), A ⊆ pairs → pairs.card ≤ t*A.card →
    ∃ F B : Finset (Finset V), F ⊆ pairs ∧ B ⊆ A ∧ Disjoint F B ∧
      F.card ≤ c*(4*t*h*m+1) ∧ B.card = m.choose 2 ∧
      ∀ (d : ℕ) (tag : Fin d → Option (Finset V)) (base : Fin d → Bool)
        (C : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.FanInTwo C →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack d C → C.output < d+C.size →
        let input := fun (U : Finset (Finset V)) => List.ofFn (fun j : Fin d =>
          (tag j).elim (base j) (fun e => decide (e ∉ F ∪ U)))
        (∀ U ⊆ B, (C.eval (input U) = true ↔
          ∃ col : V → Fin 3, ∀ u w : V, {u,w} ∈ F ∪ U → col u ≠ col w)) →
        let inv := fun (D : PEqualNP.CircuitLowerBounds.Circuit) =>
          (Finset.range D.size).filter (fun j =>
            (PEqualNP.MetaComplexity.NestedCover.gateAt D j).op =
              PEqualNP.CircuitLowerBounds.GateOp.not)
        let moving := (inv C).filter (fun j => ∃ U ⊆ B,
          (C.wires (input U)).getD (d+j) false ≠ (C.wires (input ∅)).getD (d+j) false)
        ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.FanInTwo D ∧
          PEqualNP.MetaComplexity.NestedCover.ReadsBack (m*m) D ∧
          D.output < m*m+D.size ∧ D.size ≤ C.size+2 ∧ (inv D).card ≤ moving.card ∧
          (moving.card = 0 → PEqualNP.MetaComplexity.Monotone2 D) ∧
          ∀ x : Fin m → Fin m → Bool,
            (D.eval ((List.finRange m).flatMap (fun i => List.ofFn (x i))) = true ↔
              ∃ S : Finset (Fin m), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → x i j = true) := by
  classical
  refine ⟨4096,by decide,?_⟩
  intro v m t h k hm ht hh hk hv V pairs A hA hd
  have ep : pairs = L_lib_2841_aux.pairs v := by
    ext e
    simp [pairs,L_lib_2841_aux.pairs]
  rw [ep] at hA hd ⊢
  obtain ⟨site,member,palette,ha,hs⟩ := L_lib_2841_aux.physical hm ht hh hv A hA hd
  obtain ⟨F,hF,hsize,hfree,hpal,hc⟩ := hs k hk
  let B := L_lib_2841_aux.available site
  refine ⟨F,B,hF,?_,?_,hsize,?_,?_⟩
  · intro z hz
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hz
    exact ha p
  · refine Finset.disjoint_left.mpr fun z hz hf => ?_
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hf
    exact hfree p hz
  · simp [B,L_lib_2841_aux.available,L_lib_2841_aux.card_K]
  · intro d tag base C hf hb ho input hdet inv moving
    let wire := L_lib_2841_aux.portWire site F tag base
    obtain ⟨D,dF,dB,dO,dS,dI,dM,deval⟩ :=
      L_lib_2841_aux.transfer C input (fun U => U ⊆ B) ∅ (m*m) d wire
        (L_lib_2841_aux.port_bound site F tag base) hf hb ho
    have ei : ∀ D, inv D = L_lib_2841_aux.nts D := by
      intro D
      ext j
      simp [inv,L_lib_2841_aux.nts]
    have em : moving = L_lib_2841_aux.varying C input (fun U => U ⊆ B) ∅ d := by
      ext j
      simp [moving,ei,L_lib_2841_aux.varying,L_lib_2841_aux.flips]
    refine ⟨D,dF,dB,dO,dS,by simpa only [ei,em] using dI,by simpa only [em] using dM,?_⟩
    intro x
    let U := L_lib_2841_aux.release site x
    have hsub : U ⊆ B := L_lib_2841_aux.release_sub site x
    have hlen : (input U).length = d := by simp [input]
    have hlook (j : Fin d) :
        (L_lib_2841_aux.matrixInput x ++ [false,true]).getD (wire j) false =
          (input U).getD j false := by
      unfold input
      rw [L_lib_2841_aux.get_ofFn]
      have hh := L_lib_2841_aux.port_read site F tag base j x
      cases hj : tag j with
      | none => simpa only [hj,Option.elim_none] using hh
      | some e =>
        simp only [hj,Option.elim_some, U, Finset.mem_union] at hh ⊢
        by_cases he : e ∈ F ∨ e ∈ L_lib_2841_aux.release site x <;> simpa [he] using hh
    change (D.eval (L_lib_2841_aux.matrixInput x) = true ↔ _)
    rw [deval U hsub _ (L_lib_2841_aux.matrix_length x) hlen hlook, hdet U hsub]
    refine Iff.trans ?_ (L_lib_2841_aux.release_color site member palette hpal hc x)
    constructor <;> rintro ⟨col,hcol⟩ <;> refine ⟨col,fun u w hm => hcol u w ?_⟩
    all_goals
      simp only [Finset.mem_union,U,L_lib_2841_aux.eg] at hm ⊢
      convert hm using 2 <;> ext a <;> simp
