import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2275_aux

open Relation

variable {α : Type} [DecidableEq α]

def adj (E : Finset (α × α)) (x y : α) : Prop := (x,y) ∈ E ∨ (y,x) ∈ E

def edgeIn (E : Finset (α × α)) (D : Finset α) (x y : α) : Prop :=
  x ∈ D ∧ y ∈ D ∧ adj E x y

abbrev path (E : Finset (α × α)) (D : Finset α) := ReflTransGen (edgeIn E D)

def conn (E : Finset (α × α)) (D : Finset α) : Prop :=
  D.Nonempty ∧ ∀ x ∈ D, ∀ y ∈ D, path E D x y

def forest (E : Finset (α × α)) : Prop :=
  ∀ T ⊆ E, T.Nonempty → ∃ x : α, (T.filter (fun e => e.1 = x ∨ e.2 = x)).card = 1

def separated (F : Finset (Finset α)) : Prop :=
  ∀ D ∈ F, ∀ K ∈ F, D ≠ K → Disjoint D K

def trim (E : Finset (α × α)) (x : α) :=
  E.filter (fun e => e.1 ≠ x ∧ e.2 ≠ x)

lemma adj_symm {E : Finset (α × α)} {x y : α} : adj E x y → adj E y x := Or.symm

lemma path_symm {E : Finset (α × α)} {D : Finset α} {x y : α} (h : path E D x y) :
    path E D y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.head ⟨e.2.1, e.1, adj_symm e.2.2⟩

lemma adj_trim {E : Finset (α × α)} {x p q : α} (hp : p ≠ x) (hq : q ≠ x)
    (h : adj E p q) : adj (trim E x) p q := by
  simpa [adj, trim, hp, hq] using h

lemma leaf_of_forest {E : Finset (α × α)} (hE : forest E)
    (loopless : ∀ e ∈ E, e.1 ≠ e.2) (hne : E.Nonempty) :
    ∃ x y : α, x ≠ y ∧ adj E x y ∧ ∀ z, adj E x z → z = y := by
  obtain ⟨x,hx⟩ := hE E Finset.Subset.rfl hne
  obtain ⟨⟨a,b⟩,he⟩ := Finset.card_eq_one.mp hx
  have ha : (a,b) ∈ E ∧ (a=x ∨ b=x) := Finset.mem_filter.mp
    (he ▸ Finset.mem_singleton_self (a,b))
  have nab : a ≠ b := loopless _ ha.1
  have one (p q : α) (hq : (p,q) ∈ E) (hi : p=x ∨ q=x) : (p,q)=(a,b) := by
    have hm : (p,q) ∈ E.filter (fun e => e.1=x ∨ e.2=x) :=
      Finset.mem_filter.mpr ⟨hq,hi⟩
    simpa only [he, Finset.mem_singleton] using hm
  rcases ha.2 with h | h
  · refine ⟨x, b, h ▸ nab, Or.inl (h ▸ ha.1), ?_⟩
    intro z hz
    rcases hz with hz | hz
    · exact congrArg Prod.snd (one x z hz (Or.inl rfl))
    · have eq := one z x hz (Or.inr rfl)
      exact (nab (h.trans (congrArg Prod.snd eq))).elim
  · refine ⟨x, a, h ▸ nab.symm, Or.inr (h ▸ ha.1), ?_⟩
    intro z hz
    rcases hz with hz | hz
    · have eq := one x z hz (Or.inl rfl)
      exact (nab ((congrArg Prod.fst eq).symm.trans h.symm)).elim
    · exact congrArg Prod.fst (one z x hz (Or.inr rfl))

lemma trim_ssubset {E : Finset (α × α)} {x y : α} (h : adj E x y) : trim E x ⊂ E := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro hh
  rcases h with h | h
  · have hp : (x,y) ∈ trim E x := by rw [hh]; exact h
    simpa [trim] using hp
  · have hp : (y,x) ∈ trim E x := by rw [hh]; exact h
    simpa [trim] using hp

lemma conn_trim {E : Finset (α × α)} {D : Finset α} {x y : α}
    (hxy : x ≠ y) (huniq : ∀ z, adj E x z → z=y)
    (hD : conn E D) (hne : (D.erase x).Nonempty) :
    conn (trim E x) (D.erase x) := by
  let f (v : α) := if v=x then y else v
  have hf (p q : α) (h : edgeIn E D p q) :
      path (trim E x) (D.erase x) (f p) (f q) := by
    by_cases hp : p=x
    · subst p
      have eq : q=y := huniq q h.2.2
      subst q
      simpa [f, hxy.symm] using (ReflTransGen.refl :
        path (trim E x) (D.erase x) y y)
    by_cases hq : q=x
    · subst q
      have eq : p=y := huniq p (adj_symm h.2.2)
      subst p
      simpa [f, hxy.symm] using (ReflTransGen.refl :
        path (trim E x) (D.erase x) y y)
    have he : edgeIn (trim E x) (D.erase x) p q :=
      ⟨Finset.mem_erase.mpr ⟨hp,h.1⟩, Finset.mem_erase.mpr ⟨hq,h.2.1⟩,
        adj_trim hp hq h.2.2⟩
    simpa [f,hp,hq] using ReflTransGen.single he
  refine ⟨hne, ?_⟩
  intro p hp q hq
  have pp := Finset.mem_erase.mp hp
  have qq := Finset.mem_erase.mp hq
  have H := (hD.2 p pp.2 q qq.2).lift' f hf
  simpa [Function.onFun,f,pp.1,qq.1] using H

lemma erase_nonempty {D : Finset α} {x : α} (hD : D.Nonempty) (hne : D ≠ {x}) :
    (D.erase x).Nonempty := by
  by_contra h
  have hsub : D ⊆ {x} := by
    intro y hy
    by_contra hny
    exact h ⟨y, Finset.mem_erase.mpr ⟨by simpa using hny, hy⟩⟩
  obtain ⟨y,hy⟩ := hD
  have hyx : y=x := by simpa using hsub hy
  subst y
  exact hne (Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hy))

lemma neighbor_in {E : Finset (α × α)} {D : Finset α} {x y : α}
    (huniq : ∀ z, adj E x z → z=y) (hD : conn E D) (hx : x∈D) (hne : D ≠ {x}) :
    y ∈ D := by
  obtain ⟨z,hz⟩ := erase_nonempty hD.1 hne
  have zz := Finset.mem_erase.mp hz
  rcases (hD.2 x hx z zz.2).cases_head with eq | ⟨q,hq,_⟩
  · exact (zz.1 eq.symm).elim
  · simpa [huniq q hq.2.2] using hq.2.1

set_option maxHeartbeats 1500000 in
lemma pack {E : Finset (α × α)} (hF : forest E) (hLoop : ∀ e ∈ E, e.1 ≠ e.2)
    {F : Finset (Finset α)} {U : Finset α}
    (hC : ∀ D ∈ F, conn E D) (hU : ∀ D ∈ F, D ⊆ U) :
    ∃ H P, H ⊆ F ∧ P ⊆ U ∧ P.card = H.card ∧ separated H ∧
      ∀ D ∈ F, ∃ v ∈ P, v ∈ D := by
  classical
  induction E using Finset.strongInductionOn generalizing F U with
  | _ E ih =>
    by_cases he : E.Nonempty
    · obtain ⟨x,y,hxy,hxyE,uniq⟩ := leaf_of_forest hF hLoop he
      let E' := trim E x
      have hs : E' ⊂ E := trim_ssubset hxyE
      have hs' : E' ⊆ E := hs.subset
      have hf' : forest E' := fun S hS => hF S (hS.trans hs')
      have hl' : ∀ e ∈ E', e.1 ≠ e.2 := fun e he' => hLoop e (hs' he')
      by_cases hx : {x} ∈ F
      · let F' := F.filter (fun D => x ∉ D)
        have hc' (D : Finset α) (hD : D ∈ F') : conn E' D := by
          have hh := Finset.mem_filter.mp hD
          have hsame : D.erase x = D := Finset.erase_eq_of_notMem hh.2
          have hne : (D.erase x).Nonempty := by rw [hsame]; exact (hC D hh.1).1
          simpa only [hsame] using conn_trim hxy uniq (hC D hh.1) hne
        have hu' (D : Finset α) (hD : D ∈ F') : D ⊆ U.erase x := by
          have hh := Finset.mem_filter.mp hD
          intro v hv
          exact Finset.mem_erase.mpr ⟨fun eq => hh.2 (eq ▸ hv), hU D hh.1 hv⟩
        obtain ⟨H,P,hH,hP,hEq,hSep,hHit⟩ := ih E' hs hf' hl' hc' hu'
        have hno (D : Finset α) (hD : D ∈ H) : x ∉ D := (Finset.mem_filter.mp (hH hD)).2
        have hnx : x ∉ P := fun h => (Finset.notMem_erase x U) (hP h)
        have hns : {x} ∉ H := fun h => hno _ h (Finset.mem_singleton_self _)
        refine ⟨insert {x} H, insert x P, ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.insert_subset hx (fun D hD => (Finset.mem_filter.mp (hH hD)).1)
        · exact Finset.insert_subset (hU _ hx (Finset.mem_singleton_self _))
            (hP.trans (Finset.erase_subset _ _))
        · rw [Finset.card_insert_of_notMem hnx, Finset.card_insert_of_notMem hns, hEq]
        · intro D hD K hK hn
          rcases Finset.mem_insert.mp hD with rfl | hd
          · rcases Finset.mem_insert.mp hK with rfl | hk
            · exact (hn rfl).elim
            · exact Finset.disjoint_singleton_left.mpr (hno _ hk)
          · rcases Finset.mem_insert.mp hK with rfl | hk
            · exact Finset.disjoint_singleton_right.mpr (hno _ hd)
            · exact hSep _ hd _ hk hn
        · intro D hD
          by_cases hh : x∈D
          · exact ⟨x, Finset.mem_insert_self _ _, hh⟩
          · obtain ⟨v,hv,hvD⟩ := hHit D (Finset.mem_filter.mpr ⟨hD,hh⟩)
            exact ⟨v,Finset.mem_insert_of_mem hv,hvD⟩
      · let F' := F.image (fun D => D.erase x)
        have hc' : ∀ D ∈ F', conn E' D := by
          intro D hD
          obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hD
          have hKx : K ≠ {x} := fun e => hx (e ▸ hK)
          exact conn_trim hxy uniq (hC K hK) (erase_nonempty (hC K hK).1 hKx)
        have hu' : ∀ D ∈ F', D ⊆ U.erase x := by
          intro D hD
          obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hD
          intro v hv
          have hv' := Finset.mem_erase.mp hv
          exact Finset.mem_erase.mpr ⟨hv'.1,hU K hK hv'.2⟩
        obtain ⟨H,P,hH,hP,hEq,hSep,hHit⟩ := ih E' hs hf' hl' hc' hu'
        let pre (B : Finset α) : Finset α :=
          if h : ∃ D ∈ F, D.erase x = B then Classical.choose h else ∅
        have pre_ok (B : Finset α) (hB : B ∈ H) : pre B ∈ F ∧ (pre B).erase x = B := by
          have hh := Finset.mem_image.mp (hH hB)
          dsimp only [pre]
          rw [dif_pos hh]
          exact Classical.choose_spec hh
        refine ⟨H.image pre, P, ?_, hP.trans (Finset.erase_subset _ _), ?_, ?_, ?_⟩
        · intro D hD
          obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hD
          exact (pre_ok B hB).1
        · rw [Finset.card_image_of_injOn, hEq]
          intro A hA B hB eq
          rw [← (pre_ok A hA).2, ← (pre_ok B hB).2, eq]
        · intro D hD K hK hn
          obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hD
          obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hK
          have hab : A ≠ B := fun eq => hn (congrArg pre eq)
          have hdis := Finset.disjoint_left.mp (hSep A hA B hB hab)
          apply Finset.disjoint_left.mpr
          intro v hAv hBv
          have eA := pre_ok A hA
          have eB := pre_ok B hB
          have impossible (q : α) (hq : q ≠ x) (ha : q ∈ pre A) (hb : q ∈ pre B) : False :=
            hdis (eA.2 ▸ Finset.mem_erase.mpr ⟨hq,ha⟩)
              (eB.2 ▸ Finset.mem_erase.mpr ⟨hq,hb⟩)
          by_cases hv : v=x
          · subst v
            exact impossible y hxy.symm
              (neighbor_in uniq (hC _ eA.1) hAv (fun eq => hx (eq ▸ eA.1)))
              (neighbor_in uniq (hC _ eB.1) hBv (fun eq => hx (eq ▸ eB.1)))
          · exact impossible v hv hAv hBv
        · intro D hD
          obtain ⟨v,hv,hvD⟩ := hHit (D.erase x) (Finset.mem_image.mpr ⟨D,hD,rfl⟩)
          exact ⟨v,hv, (Finset.mem_erase.mp hvD).2⟩
    · have h0 : E=∅ := Finset.not_nonempty_iff_eq_empty.mp he
      subst E
      have one (D : Finset α) (hD : D∈F) : ∃ z, D={z} := by
        obtain ⟨z,hz⟩ := (hC D hD).1
        refine ⟨z, ?_⟩
        ext q
        rw [Finset.mem_singleton]
        refine ⟨fun hq => ?_, fun eq => eq ▸ hz⟩
        rcases ((hC D hD).2 q hq z hz).cases_head with h | ⟨t,ht,_⟩
        · exact h
        · simp [edgeIn,adj] at ht
      have hSep : separated F := by
        intro D hD K hK hn
        obtain ⟨x,rfl⟩ := one D hD
        obtain ⟨y,rfl⟩ := one K hK
        apply Finset.disjoint_singleton_left.mpr
        simp only [Finset.mem_singleton]
        exact fun eq => hn (congrArg (fun z : α => ({z} : Finset α)) eq)
      refine ⟨F,F.biUnion id,Finset.Subset.rfl,?_,?_,hSep,?_⟩
      · intro v hv
        obtain ⟨D,hD,hvD⟩ := Finset.mem_biUnion.mp hv
        exact hU D hD hvD
      · have hdis : (F : Set (Finset α)).PairwiseDisjoint id :=
          fun D hD K hK hn => hSep D hD K hK hn
        rw [Finset.card_biUnion hdis]
        have hc1 (D : Finset α) (hD : D∈F) : (id D).card = 1 := by
          obtain ⟨z,rfl⟩ := one D hD
          simp
        rw [Finset.sum_congr rfl hc1]
        simp
      · intro D hD
        obtain ⟨v,hv⟩ := (hC D hD).1
        exact ⟨v,Finset.mem_biUnion.mpr ⟨D,hD,hv⟩,hv⟩

def strict (le : α → α → Prop) (a b : α) := le a b ∧ a ≠ b

def cover (le : α → α → Prop) (a b : α) :=
  strict le a b ∧ ¬ ∃ z, strict le a z ∧ strict le z b

lemma path_of_interval [Fintype α] (le : α → α → Prop)
    (hr : ∀ a, le a a) (ht : ∀ a b c, le a b → le b c → le a c)
    (ha : ∀ a b, le a b → le b a → a=b)
    (D : Finset α) (E : Finset (α × α))
    (hE : ∀ a ∈ D, ∀ b ∈ D, cover le a b → adj E a b)
    {a b : α} (hab : le a b) (hD : ∀ z, le a z → le z b → z ∈ D) :
    path E D a b := by
  letI : PartialOrder α :=
    { le := le
      lt := strict le
      le_refl := hr
      le_trans := ht
      lt_iff_le_not_ge := fun x y => ⟨
        fun h => ⟨h.1, fun hyx => h.2 (ha x y h.1 hyx)⟩,
        fun h => ⟨h.1, fun eq => h.2 (eq ▸ hr x)⟩⟩
      le_antisymm := ha }
  letI : LocallyFiniteOrder α := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  have hh : ReflTransGen (fun x y : α => x ⋖ y) a b := le_iff_reflTransGen_covBy.mp hab
  clear hab
  revert hD
  induction hh with
  | refl => exact fun _ => .refl
  | @tail u v hab huv ih =>
    intro hD
    have hAU : le a u := le_iff_reflTransGen_covBy.mpr hab
    have hUV : le u v := huv.le
    have hU := hD u hAU hUV
    have hV := hD v (ht a u v hAU hUV) (hr v)
    have hcov : cover le u v := ⟨huv.1, fun ⟨_,h₁,h₂⟩ => huv.2 h₁ h₂⟩
    exact (ih (fun z h₁ h₂ => hD z h₁ (ht z u v h₂ hUV))).tail ⟨hU,hV,hE u hU v hV hcov⟩

def ideal (le : α → α → Prop) (I : Finset α) : Prop :=
  ∀ x y, le x y → y ∈ I → x ∈ I

def score [Fintype α] (c : α → Bool → ℕ) (I : Finset α) : ℕ :=
  ∑ x, c x (decide (x ∈ I))

def ok [Fintype α] (le : α → α → Prop) (c : α → Bool → ℕ) (t : ℕ)
    (I : Finset α) : Prop := ideal le I ∧ score c I ≤ t

def diff (I K : Finset α) := (I \ K) ∪ (K \ I)

def agrees (I K Z : Finset α) : Prop := ∀ x ∈ Z, x ∈ I ↔ x ∈ K

def witnessed (good : Finset α → Prop) (Z D : Finset α) : Prop :=
  ∃ I K, good I ∧ good K ∧ I ⊂ K ∧ D = K \ I ∧ Disjoint D Z

lemma score_compare [Fintype α] (c : α → Bool → ℕ) (J I D : Finset α)
    (hs : ∀ x ∉ D, x ∈ J ↔ x ∈ I)
    (hD : (∑ x ∈ D, c x (decide (x ∈ J))) ≤ ∑ x ∈ D, c x (decide (x ∈ I))) :
    score c J ≤ score c I := by
  have hdis : Disjoint D (Finset.univ \ D) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 hx
  have hu : D ∪ (Finset.univ \ D) = Finset.univ := by
    ext x
    simp
  have hscore (K : Finset α) :
      score c K = (∑ x ∈ D, c x (decide (x ∈ K))) +
        ∑ x ∈ Finset.univ \ D, c x (decide (x ∈ K)) := by
    unfold score
    rw [← Finset.sum_union hdis, hu]
  rw [hscore J, hscore I]
  apply add_le_add hD
  refine le_of_eq (Finset.sum_congr rfl ?_)
  intro x hx
  have e := hs x (Finset.mem_sdiff.mp hx).2
  simp only [e]

lemma component [Fintype α] (E : Finset (α × α)) (S : Finset α) {x : α} (hx : x ∈ S) :
    ∃ D, x ∈ D ∧ D ⊆ S ∧ conn E D ∧
      ∀ y ∈ D, ∀ z ∈ S, path E S y z → z∈D := by
  classical
  let D := S.filter (fun y => path E S x y)
  have key (y : α) : y∈D ↔ y∈S ∧ path E S x y := Finset.mem_filter
  have xd : x∈D := (key x).2 ⟨hx,.refl⟩
  have close {y z : α} (hy : y∈D) (hz : z∈S) (hp : path E S y z) : z∈D :=
    (key z).2 ⟨hz, ((key y).1 hy).2.trans hp⟩
  have restrict {y : α} (h : path E S x y) : y∈D ∧ path E D x y := by
    induction h with
    | refl => exact ⟨xd,.refl⟩
    | tail _ e ih =>
      have hz := close ih.1 e.2.1 (.single e)
      exact ⟨hz, ih.2.tail ⟨ih.1,hz,e.2.2⟩⟩
  refine ⟨D,xd,Finset.filter_subset _ _,⟨⟨x,xd⟩,?_⟩,fun y hy z hz hp => close hy hz hp⟩
  intro y hy z hz
  exact (path_symm (restrict ((key y).1 hy).2).2).trans (restrict ((key z).1 hz).2).2

set_option maxHeartbeats 1000000 in
lemma interpolates [Fintype α] (le : α → α → Prop) (c : α → Bool → ℕ) (t : ℕ)
    (Z : Finset α) (E : Finset (α × α))
    (hr : ∀ a, le a a) (ht : ∀ a b c, le a b → le b c → le a c)
    (ha : ∀ a b, le a b → le b a → a=b)
    {I K : Finset α} (hi : ok le c t I) (hk : ok le c t K) (hz : agrees I K Z)
    (hedge : ∀ a ∈ I \ K, ∀ b ∈ I \ K, cover le a b → adj E a b)
    (hne : (I \ K).Nonempty) :
    ∃ D ⊆ I \ K, conn E D ∧ witnessed (ok le c t) Z D := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨D,hxD,hsub,hconn,hclose⟩ := component E (I \ K) hx
  have inI {y : α} (hy : y∈D) : y∈I := (Finset.mem_sdiff.mp (hsub hy)).1
  have notK {y : α} (hy : y∈D) : y∉K := (Finset.mem_sdiff.mp (hsub hy)).2
  have dZ : Disjoint D Z := by
    apply Finset.disjoint_left.mpr
    intro y hy hZ
    exact notK hy ((hz y hZ).mp (inI hy))
  have reaches {a b : α} (aS : a∈I \ K) (bS : b∈I \ K) (h : le a b) :
      path E (I \ K) a b := by
    refine path_of_interval le hr ht ha _ _ hedge h ?_
    intro z haz hzb
    exact Finset.mem_sdiff.mpr
      ⟨hi.1 z b hzb (Finset.mem_sdiff.mp bS).1,
        fun hz => (Finset.mem_sdiff.mp aS).2 (hk.1 a z haz hz)⟩
  have hadd : ideal le (K ∪ D) := by
    intro a b hab hb
    rcases Finset.mem_union.mp hb with hbk | hbd
    · exact Finset.mem_union_left _ (hk.1 a b hab hbk)
    by_cases hak : a∈K
    · exact Finset.mem_union_left _ hak
    have haS := Finset.mem_sdiff.mpr ⟨hi.1 a b hab (inI hbd),hak⟩
    have hpath := path_symm (reaches haS (hsub hbd) hab)
    exact Finset.mem_union_right _ (hclose b hbd a haS hpath)
  have hdel : ideal le (I \ D) := by
    intro a b hab hb
    have hbb := Finset.mem_sdiff.mp hb
    refine Finset.mem_sdiff.mpr ⟨hi.1 a b hab hbb.1,?_⟩
    intro had
    have hbS := Finset.mem_sdiff.mpr ⟨hbb.1, fun hbk => notK had (hk.1 a b hab hbk)⟩
    exact hbb.2 (hclose a had b hbS (reaches (hsub had) hbS hab))
  have ht_add (y : α) (hy : y∈D) : decide (y∈K ∪ D) = true :=
    decide_eq_true (Finset.mem_union_right _ hy)
  have hf_add (y : α) (hy : y∈D) : decide (y∈K) = false :=
    decide_eq_false (notK hy)
  have ht_del (y : α) (hy : y∈D) : decide (y∈I) = true := decide_eq_true (inI hy)
  have hf_del (y : α) (hy : y∈D) : decide (y∈I \ D) = false :=
    decide_eq_false (fun h => (Finset.mem_sdiff.mp h).2 hy)
  refine ⟨D,hsub,hconn,?_⟩
  rcases le_total (∑ y ∈ D, c y true) (∑ y ∈ D, c y false) with he | he
  · have hd : score c (K ∪ D) ≤ score c K :=
      score_compare c (K ∪ D) K D (by intro y hy; simp [hy])
        (by simpa only [Finset.sum_congr rfl (fun y hy => congrArg (c y) (ht_add y hy)),
          Finset.sum_congr rfl (fun y hy => congrArg (c y) (hf_add y hy))] using he)
    have hne : K ≠ K ∪ D := by
      intro eq
      exact notK hxD (eq.symm ▸ Finset.mem_union_right _ hxD)
    refine ⟨K,K ∪ D,hk,⟨hadd,hd.trans hk.2⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, hne⟩,?_ ,dZ⟩
    ext y
    constructor
    · exact fun h => Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h,notK h⟩
    · intro h
      have he' := Finset.mem_sdiff.mp h
      exact (Finset.mem_union.mp he'.1).resolve_left he'.2
  · have hd : score c (I \ D) ≤ score c I :=
      score_compare c (I \ D) I D (by intro y hy; simp [hy])
        (by simpa only [Finset.sum_congr rfl (fun y hy => congrArg (c y) (hf_del y hy)),
          Finset.sum_congr rfl (fun y hy => congrArg (c y) (ht_del y hy))] using he)
    have hne : I \ D ≠ I := by
      intro eq
      exact (Finset.mem_sdiff.mp (eq.symm ▸ inI hxD)).2 hxD
    refine ⟨I \ D,I,⟨hdel,hd.trans hi.2⟩,hi,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,hne⟩,?_ ,dZ⟩
    ext y
    constructor
    · exact fun h => Finset.mem_sdiff.mpr ⟨inI h, fun hh => (Finset.mem_sdiff.mp hh).2 h⟩
    · intro h
      have he' := Finset.mem_sdiff.mp h
      by_contra hy
      exact he'.2 (Finset.mem_sdiff.mpr ⟨he'.1,hy⟩)

def varies (good : Finset α → Prop) (x : α) : Prop :=
  ∃ I K, good I ∧ good K ∧ x ∈ I ∧ x ∉ K

noncomputable def edges [Fintype α] (le : α → α → Prop)
    (good : Finset α → Prop) (Z : Finset α) : Finset (α × α) := by
  classical
  exact Finset.univ.filter (fun e =>
    varies good e.1 ∧ varies good e.2 ∧ e.1 ∉ Z ∧ e.2 ∉ Z ∧ cover le e.1 e.2)

lemma edges_mem [Fintype α] {le : α → α → Prop} {good : Finset α → Prop} {Z : Finset α}
    {x y : α} :
    (x,y) ∈ edges le good Z ↔
      varies good x ∧ varies good y ∧ x ∉ Z ∧ y ∉ Z ∧ cover le x y := by
  simp [edges]

lemma weight_floor [Fintype α] (H : Finset (Finset α)) (Z : Finset α)
    (hD : ∀ D ∈ H, Disjoint D Z) (hS : separated H)
    (r : ℕ) (w : α → ℚ) (hn : ∀ x, 0 ≤ w x) (hz : ∀ x ∈ Z, (r : ℚ) ≤ w x)
    (hw : ∀ D ∈ H, (r : ℚ) ≤ ∑ x ∈ D, w x) :
    ((r * (Z.card + H.card) : Nat) : ℚ) ≤ ∑ x, w x := by
  let A := H.biUnion id
  have hZA : Disjoint Z A := by
    apply Finset.disjoint_left.mpr
    intro x hx hxA
    obtain ⟨D,hd,hxD⟩ := Finset.mem_biUnion.mp hxA
    exact Finset.disjoint_left.mp (hD D hd) hxD hx
  have hs : (H : Set (Finset α)).PairwiseDisjoint id := fun D hD K hK hne => hS D hD K hK hne
  have hu : (∑ x ∈ Z ∪ A, w x) ≤ ∑ x, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hn x)
  rw [Finset.sum_union hZA, show (∑ x ∈ A, w x) = _ from Finset.sum_biUnion hs] at hu
  calc
    _ = (∑ x ∈ Z, (r:ℚ)) + ∑ D ∈ H, (r:ℚ) := by
      simp only [Nat.cast_mul, Nat.cast_add, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ (∑ x ∈ Z, w x) + ∑ D ∈ H, ∑ x ∈ D, w x := by
      exact add_le_add (Finset.sum_le_sum hz) (Finset.sum_le_sum hw)
    _ ≤ _ := hu

set_option maxHeartbeats 1000000 in
lemma solve [Fintype α] (le : α → α → Prop) (c : α → Bool → ℕ) (t : ℕ) (Z : Finset α)
    (hr : ∀ a, le a a) (ht : ∀ a b c, le a b → le b c → le a c)
    (ha : ∀ a b, le a b → le b a → a=b)
    (hf : forest (edges le (ok le c t) Z)) :
    ∃ H P, Disjoint P Z ∧ P.card = H.card ∧
      (∀ D ∈ H, witnessed (ok le c t) Z D) ∧ separated H ∧
      (∀ I K, ok le c t I → ok le c t K → I ≠ K →
        ∃ x ∈ P ∪ Z, x ∈ diff I K) ∧
      ∀ (r : Nat) (w : α → ℚ), 0 < r → (∀ x, 0 ≤ w x) →
        (∀ x ∈ Z, (r : ℚ) ≤ w x) →
        (∀ I K, ok le c t I → ok le c t K → I ≠ K →
          (r : ℚ) ≤ ∑ x ∈ diff I K, w x) →
        ((r * (Z.card + H.card) : Nat) : ℚ) ≤ ∑ x, w x := by
  classical
  let G := ok le c t
  let E := edges le G Z
  let U : Finset α := Finset.univ \ Z
  let F := (Finset.univ : Finset (Finset α)).filter (fun D => conn E D ∧ witnessed G Z D)
  have hF (D : Finset α) : D ∈ F ↔ conn E D ∧ witnessed G Z D := by simp [F]
  have disZ {D : Finset α} (hD : D∈F) : Disjoint D Z := by
    obtain ⟨_,_,_,_,_,_,h⟩ := ((hF D).1 hD).2
    exact h
  have hul (D : Finset α) (hD : D∈F) : D ⊆ U := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hZ => Finset.disjoint_left.mp (disZ hD) hx hZ⟩
  have loop (e : α × α) (he : e∈E) : e.1 ≠ e.2 := by
    obtain ⟨a,b⟩ := e
    exact (edges_mem.mp he).2.2.2.2.1.2
  obtain ⟨H,P,hH,hP,hcard,hsep,hhit⟩ :=
    pack hf loop (fun D hD => ((hF D).1 hD).1) hul
  have hdis : Disjoint P Z := by
    apply Finset.disjoint_left.mpr
    intro x hx hz
    exact (Finset.mem_sdiff.mp (hP hx)).2 hz
  have hmember (D : Finset α) (hD : D∈H) : witnessed G Z D := ((hF D).1 (hH hD)).2
  refine ⟨H,P,hdis,hcard,hmember,hsep,?_,?_⟩
  · intro I K hi hk hne
    by_cases zHit : ∃ x ∈ Z, x ∈ diff I K
    · obtain ⟨x,hxz,hxd⟩ := zHit
      exact ⟨x,Finset.mem_union_right _ hxz,hxd⟩
    have hagree : agrees I K Z := by
      intro x hx
      constructor
      · intro hxI
        by_contra hxK
        exact zHit ⟨x,hx,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxI,hxK⟩)⟩
      · intro hxK
        by_contra hxI
        exact zHit ⟨x,hx,Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxK,hxI⟩)⟩
    have key (J K : Finset α) (hj : G J) (hk : G K) (haz : agrees J K Z) (hjK : (J \ K).Nonempty) :
        ∃ x ∈ P, x∈J \ K := by
      have hend (a : α) (ha : a∈J \ K) : varies G a ∧ a∉Z := by
        obtain ⟨haJ,haK⟩ := Finset.mem_sdiff.mp ha
        exact ⟨⟨J,K,hj,hk,haJ,haK⟩, fun hZ => haK ((haz a hZ).mp haJ)⟩
      have he (a : α) (ha : a∈J \ K) (b : α) (hb : b∈J \ K) (hCov : cover le a b) :
          adj E a b :=
        Or.inl (edges_mem.mpr ⟨(hend a ha).1,(hend b hb).1,(hend a ha).2,(hend b hb).2,hCov⟩)
      obtain ⟨D,hsub,hC,hW⟩ := interpolates le c t Z E hr ht ha hj hk haz he hjK
      obtain ⟨x,hx,hxD⟩ := hhit D ((hF D).2 ⟨hC,hW⟩)
      exact ⟨x,hx,hsub hxD⟩
    by_cases hIK : (I \ K).Nonempty
    · obtain ⟨x,hx,hd⟩ := key I K hi hk hagree hIK
      exact ⟨x,Finset.mem_union_left _ hx,Finset.mem_union_left _ hd⟩
    have hKI : (K \ I).Nonempty := by
      by_contra hh
      have a : I ⊆ K := Finset.sdiff_eq_empty_iff_subset.1
        (Finset.not_nonempty_iff_eq_empty.1 hIK)
      have b : K ⊆ I := Finset.sdiff_eq_empty_iff_subset.1
        (Finset.not_nonempty_iff_eq_empty.1 hh)
      exact hne (a.antisymm b)
    obtain ⟨x,hx,hd⟩ := key K I hk hi (fun v hv => (hagree v hv).symm) hKI
    exact ⟨x,Finset.mem_union_left _ hx,Finset.mem_union_right _ hd⟩
  · intro r w _ hn hz hw
    refine weight_floor H Z (fun D hD => disZ (hH hD)) hsep r w hn hz ?_
    intro D hD
    obtain ⟨I,K,hi,hk,hlt,rfl,_⟩ := hmember D hD
    have heq : diff I K = K \ I := by
      simp [diff, Finset.sdiff_eq_empty_iff_subset.mpr hlt.subset]
    simpa [heq] using hw I K hi hk (ne_of_lt hlt)

end PEqualNP.Outside.L_lib_2275_aux

theorem PEqualNP.Outside.L_lib_2275 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (le : Fin n → Fin n → Prop),
  (∀ x, le x x) → (∀ x y z, le x y → le y z → le x z) →
  (∀ x y, le x y → le y x → x = y) →
  let U := Finset (Fin n)
  ∀ (c : Fin n → Bool → Nat) (t : Nat) (Z : U),
    let ok := fun (I : U) => (∀ x y, le x y → y ∈ I → x ∈ I) ∧
      (∑ x : Fin n, c x (decide (x ∈ I))) ≤ t
    let varies := fun (x : Fin n) => ∃ I K : U, ok I ∧ ok K ∧ x ∈ I ∧ x ∉ K
    let lt := fun (x y : Fin n) => le x y ∧ x ≠ y
    let edges := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e =>
      varies e.1 ∧ varies e.2 ∧ e.1 ∉ Z ∧ e.2 ∉ Z ∧ lt e.1 e.2 ∧
      ¬ ∃ z, lt e.1 z ∧ lt z e.2)
    (∀ T ⊆ edges, T.Nonempty → ∃ x : Fin n,
      (T.filter (fun e => e.1 = x ∨ e.2 = x)).card = 1) →
    let diff := fun (I K : U) => (I \ K) ∪ (K \ I)
    ∃ (H : Finset U) (P : U), Disjoint P Z ∧ P.card = H.card ∧
      (∀ D ∈ H, ∃ I K : U, ok I ∧ ok K ∧ I ⊂ K ∧ D = K \ I ∧ Disjoint D Z) ∧
      (∀ D ∈ H, ∀ E ∈ H, D ≠ E → Disjoint D E) ∧
      (∀ I K : U, ok I → ok K → I ≠ K → ∃ x ∈ P ∪ Z, x ∈ diff I K) ∧
      ∀ (r : Nat) (w : Fin n → ℚ), 0 < r → (∀ x, 0 ≤ w x) →
        (∀ x ∈ Z, (r : ℚ) ≤ w x) →
        (∀ I K : U, ok I → ok K → I ≠ K → (r : ℚ) ≤ ∑ x ∈ diff I K, w x) →
        ((r * (Z.card + H.card) : Nat) : ℚ) ≤ ∑ x, w x := by
  classical
  dsimp only
  intro n le hr ht ha c t Z hf
  letI : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a=b)
  have hcost (I : Finset (Fin n)) : PEqualNP.Outside.L_lib_2275_aux.score c I =
      ∑ x : Fin n, c x (@decide (x ∈ I) (Classical.propDecidable (x ∈ I))) := by
    unfold PEqualNP.Outside.L_lib_2275_aux.score
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x∈I <;> simp [hx]
  have hF : PEqualNP.Outside.L_lib_2275_aux.forest
      (PEqualNP.Outside.L_lib_2275_aux.edges le (PEqualNP.Outside.L_lib_2275_aux.ok le c t) Z) := by
    intro T hT hne
    have hsub := hf T (by
      rintro ⟨x,y⟩ he
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      have hxy := PEqualNP.Outside.L_lib_2275_aux.edges_mem.mp (hT he)
      simpa only [PEqualNP.Outside.L_lib_2275_aux.cover, PEqualNP.Outside.L_lib_2275_aux.strict,
        PEqualNP.Outside.L_lib_2275_aux.varies, PEqualNP.Outside.L_lib_2275_aux.ok,
        PEqualNP.Outside.L_lib_2275_aux.ideal, hcost] using hxy) hne
    obtain ⟨x,hx⟩ := hsub
    refine ⟨x,?_⟩
    let cond : Fin n × Fin n → Prop := fun e => e.1=x ∨ e.2=x
    have hx' : (@Finset.filter _ cond (fun e => Classical.propDecidable (cond e)) T).card = 1 := hx
    have same (d : DecidablePred cond) : (@Finset.filter _ cond d T).card =
        (@Finset.filter _ cond (fun e => Classical.propDecidable (cond e)) T).card :=
      congrArg (fun d => (@Finset.filter _ cond d T).card) (Subsingleton.elim _ _)
    exact (same _).trans hx'
  simpa only [PEqualNP.Outside.L_lib_2275_aux.witnessed,
    PEqualNP.Outside.L_lib_2275_aux.separated, PEqualNP.Outside.L_lib_2275_aux.diff,
    PEqualNP.Outside.L_lib_2275_aux.ok, PEqualNP.Outside.L_lib_2275_aux.ideal,
    hcost] using PEqualNP.Outside.L_lib_2275_aux.solve le c t Z hr ht ha hF
