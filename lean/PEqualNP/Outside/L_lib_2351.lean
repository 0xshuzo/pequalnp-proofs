import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2351_aux

open Equiv

variable {V : Type} [Fintype V] [DecidableEq V]

def valid (E X : Finset (V × V)) (p : Perm V) : Prop := ∀ i, (i,p i) ∈ E ∪ X

noncomputable def matchings (E X : Finset (V × V)) : Finset (Perm V) := by
  classical
  exact Finset.univ.filter (valid E X)

lemma mem_matches {E X : Finset (V × V)} {p : Perm V} : p∈matchings E X ↔ valid E X p := by
  classical
  simp [matchings]

lemma matches_mono (E : Finset (V × V)) {A B : Finset (V × V)} (h : A ⊆ B) :
    matchings E A ⊆ matchings E B := by
  intro p hp
  exact mem_matches.mpr fun i => Finset.union_subset_union Finset.Subset.rfl h (mem_matches.mp hp i)

def baseline (E T : Finset (V × V)) (f s : V × V) (b : ℕ) : Prop :=
  ∀ X ⊆ T, (matchings E X).card =
    b + (if f∈X then 1 else 0) + (if s∈X then 1 else 0) + (if X=T then 1 else 0)

lemma used_all (E T : Finset (V × V)) (f s e : V × V) (b : ℕ)
    (hDis : Disjoint E T) (he : e∈T) (hef : e≠f) (hes : e≠s) (hf : f∈T) (hs : s∈T)
    (h : baseline E T f s b) :
    ∃ q : Perm V, valid E T q ∧ (∀ a∈T, q a.1=a.2) ∧
      ∀ p, valid E T p → p e.1=e.2 → p=q := by
  classical
  let A := matchings E T
  let B := matchings E (T.erase e)
  have hsub : B ⊆ A := matches_mono E (Finset.erase_subset _ _)
  have eqne : T.erase e ≠ T := fun eq => (Finset.notMem_erase e T) (eq.symm ▸ he)
  have hA : A.card=b+3 := by
    have hh := h T Finset.Subset.rfl
    simpa [A,hf,hs,Nat.add_assoc] using hh
  have hB : B.card=b+2 := by
    have hh := h (T.erase e) (Finset.erase_subset _ _)
    simpa [B,hf,hs,Ne.symm hef,Ne.symm hes,eqne,Nat.add_assoc] using hh
  have card : (A \ B).card=1 := by rw [Finset.card_sdiff_of_subset hsub,hA,hB]; omega
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp card
  have mem (p : Perm V) : p∈A \ B ↔ valid E T p ∧ p e.1=e.2 := by
    simp only [Finset.mem_sdiff,A,B,mem_matches]
    constructor
    · rintro ⟨hp,hn⟩
      refine ⟨hp,?_⟩
      by_contra hn'
      apply hn
      intro i
      rcases Finset.mem_union.mp (hp i) with hi|hi
      · exact Finset.mem_union_left _ hi
      · apply Finset.mem_union_right
        apply Finset.mem_erase.mpr
        refine ⟨fun eq => hn' ?_,hi⟩
        have a := congrArg Prod.fst eq
        have c := congrArg Prod.snd eq
        change i=e.1 at a
        change p i=e.2 at c
        simpa [a] using c
    · rintro ⟨hp,heq⟩
      refine ⟨hp,fun hh => ?_⟩
      have hh' : e ∈ E ∪ T.erase e := by
        have hh' := hh e.1
        rw [heq] at hh'
        exact hh'
      rcases Finset.mem_union.mp hh' with hE|hT
      · exact Finset.disjoint_left.mp hDis hE he
      · exact (Finset.notMem_erase e T) hT
  have hQ := (mem q).mp (hq.symm ▸ Finset.mem_singleton_self q)
  refine ⟨q,hQ.1,?_,fun p hp hh => ?_⟩
  · let X := T.filter (fun a => q a.1=a.2)
    have hX : X ⊆ T := Finset.filter_subset _ _
    have ve : e∈X := Finset.mem_filter.mpr ⟨he,hQ.2⟩
    have vq : valid E X q := by
      intro i
      rcases Finset.mem_union.mp (hQ.1 i) with h|h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,rfl⟩)
    have all : X=T := by
      by_contra hn
      have hn' : X.erase e ≠ T := by
        intro eq
        exact hn (Finset.Subset.antisymm hX (eq ▸ Finset.erase_subset e X))
      have val (w : V × V) (hw : w≠e) : (w∈X.erase e) ↔ w∈X := by simp [hw]
      have eq : (matchings E X).card=(matchings E (X.erase e)).card := by
        rw [h X hX,h _ ((Finset.erase_subset e X).trans hX),if_neg hn,if_neg hn']
        simp only [val f (Ne.symm hef),val s (Ne.symm hes)]
      have sets := Finset.eq_of_subset_of_card_le (matches_mono E (Finset.erase_subset e X)) eq.le
      have v' : valid E (X.erase e) q := mem_matches.mp (sets.symm ▸ mem_matches.mpr vq)
      have forbidden := v' e.1
      rw [hQ.2] at forbidden
      rcases Finset.mem_union.mp forbidden with hh|hh
      · exact Finset.disjoint_left.mp hDis hh he
      · exact (Finset.notMem_erase e X) hh
    intro a ha
    exact (Finset.mem_filter.mp (all.symm ▸ ha : a∈X)).2
  · have hm := (mem p).mpr ⟨hp,hh⟩
    simpa only [hq,Finset.mem_singleton] using hm

lemma rank_inc {m : ℕ} (l : Fin m → ℕ) (hl : ∀ i j, i < j → l i < l j)
    (i : Fin m) : i.val ≤ l i := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i hi =>
      have h := hl i.castSucc i.succ (by simp [Fin.lt_def])
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      omega

lemma fixedRootCycle {F : V → V → Prop} (hr : ∀ i, F i i) {u : V}
    (honly : ∀ q : Perm V, (∀ i, F i (q i)) → q u=u → q=1)
    {p : Perm V} (hp : ∀ i, F i (p i)) (hm : u∈p.support) :
    p.cycleOf u=p := by
  classical
  ext i
  by_cases hi : p.SameCycle u i
  · exact hi.cycleOf_apply
  · rw [Perm.cycleOf_apply_of_not_sameCycle hi]
    have hvalid (j : V) : F j (p.cycleOf i j) := by
      rw [Perm.cycleOf_apply]
      split
      · exact hp j
      · exact hr j
    have hid := honly (p.cycleOf i) hvalid (Perm.cycleOf_apply_of_not_sameCycle
      (fun h => hi h.symm))
    have h := congrArg (fun z : Perm V => z i) hid
    rw [Perm.cycleOf_apply_self,Perm.one_apply] at h
    exact h.symm

-- A backward chord not ending at the root would give a cycle that leaves the root fixed.
lemma chord_forbidden (F : V → V → Prop) (hr : ∀ v, F v v) (u : V)
    (honly : ∀ p : Perm V, (∀ i, F i (p i)) → p u=u → p=1)
    (l : List V) (hN : l.Nodup) (hHead : ∀ h : 0 < l.length, l[0]=u)
    (hPath : ∀ i (h : i+1 < l.length), F l[i] l[i+1])
    (a b : ℕ) (ha : a < l.length) (hb0 : 0 < b) (hba : b < a) :
    ¬ F l[a] l[b] := by
  intro hc
  let k := a+1-b
  let s := (l.drop b).take k
  have hlen : s.length=k := by
    simp [s,k,min_eq_left]
    omega
  have incl (j : ℕ) (hj : j < s.length) : j+b < l.length := by rw [hlen] at hj; dsimp [k] at hj; omega
  have idx (j : ℕ) (hj : j < s.length) : s[j]=l[j+b]'(incl j hj) := by
    simp [s,List.getElem_take,List.getElem_drop,Nat.add_comm]
  have hns : s.Nodup := (hN.drop (i := b)).take
  have root : u∉s := by
    intro hm
    obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp hm
    have he := hHead (by omega)
    have eq := hN.getElem_inj_iff.mp ((idx j hj).symm.trans (h.trans he.symm))
    omega
  let p := s.formPerm
  have valid (x : V) : F x (p x) := by
    by_cases h : x∈s
    · obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
      have hmod : (j+1)%s.length < s.length := Nat.mod_lt _ (by omega)
      have hp := List.formPerm_apply_getElem s hns j hj
      change F s[j] (s.formPerm s[j])
      rw [hp,idx j hj,idx _ hmod]
      by_cases he : j+1 < s.length
      · have hh : j+1+b < l.length := incl _ he
        simpa [Nat.mod_eq_of_lt he,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hPath (j+b) (by omega)
      · have hLast : j+b=a := by rw [hlen] at he hj; dsimp [k] at he hj; omega
        have hrem : (j+1)%s.length=0 := by
          rw [show j+1=s.length by omega,Nat.mod_self]
        simpa only [hLast,hrem,Nat.zero_add] using hc
    · rw [show p x=x from List.formPerm_apply_of_notMem h]
      exact hr x
  have he := honly p valid (List.formPerm_apply_of_notMem root)
  have hk : 1 < s.length := by rw [hlen]; dsimp [k]; omega
  have hmove := List.formPerm_apply_getElem_zero s hns hk
  change p s[0] = _ at hmove
  rw [he,Perm.one_apply] at hmove
  have eq := hns.getElem_inj_iff.mp hmove
  omega

lemma force_successors {m : ℕ} (f : Fin m ≃ Fin m)
    (h : ∀ i, f i=⟨0,by have := i.isLt; omega⟩ ∨ i < f i) (i : Fin m) :
    (f i).val=(i.val+1)%m := by
  have pre (j : ℕ) (hj : j+1 < m) : (f ⟨j,by omega⟩).val=j+1 := by
    induction j using Nat.strong_induction_on with
    | ind k ih =>
      let x : Fin m := ⟨k+1,hj⟩
      let z := f.symm x
      have hz : f z=x := f.apply_symm_apply _
      have hlt : z.val < k+1 := by
        rcases h z with hh|hh
        · have eq := congrArg Fin.val (hz.symm.trans hh)
          change k+1=0 at eq
          omega
        · rw [hz] at hh
          exact hh
      have hzx : z.val=k := by
        by_contra he
        have hle : z.val < k := by omega
        have hp := ih z.val hle (by omega)
        change (f z).val=z.val+1 at hp
        rw [hz] at hp
        change k+1=z.val+1 at hp
        omega
      simpa only [show (⟨k,by omega⟩ : Fin m)=z by exact Fin.ext hzx.symm] using congrArg Fin.val hz
  by_cases he : i.val+1 < m
  · rw [Nat.mod_eq_of_lt he]
    exact pre i.val he
  · have hdem : i.val+1=m := by have := i.isLt; omega
    rw [hdem,Nat.mod_self]
    rcases h i with hi|hi
    · exact congrArg Fin.val hi
    · have h' := (f i).isLt
      have h'' : i.val < (f i).val := hi
      omega

set_option maxHeartbeats 1700000 in
lemma support_rigid (F : V → V → Prop) (hr : ∀ i, F i i) (u : V)
    (honly : ∀ p : Perm V, (∀ i, F i (p i)) → p u=u → p=1)
    (p q : Perm V) (hp : ∀ i, F i (p i)) (hq : ∀ i, F i (q i))
    (hm : u∈p.support) (hs : p.support=q.support) : p=q := by
  classical
  let l := p.toList u
  have he : l.formPerm=p := (Perm.formPerm_toList p u).trans (fixedRootCycle hr honly hp hm)
  have hn : l.Nodup := Perm.nodup_toList p u
  have hset : l.toFinset=p.support := by
    rw [← he, List.support_formPerm_of_nodup _ hn (Perm.toList_ne_singleton p u)]
  have head (h : 0 < l.length) : l[0]=u := by simp [l,Perm.getElem_toList]
  have hPath (i : ℕ) (hi : i+1 < l.length) : F l[i] l[i+1] := by
    rw [← List.formPerm_apply_lt_getElem l hn i hi,he]
    exact hp _
  let vl (j : Fin l.length) : ↥q.support :=
    ⟨l[j.val], by rw [← hs,← hset]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hVl : Function.Bijective vl := by
    constructor
    · intro i j h
      exact Fin.ext (hn.getElem_inj_iff.mp (congrArg Subtype.val h))
    · rintro ⟨x,hx⟩
      have hm : x∈l := by rw [← hs,← hset,List.mem_toFinset] at hx; exact hx
      obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp hm
      exact ⟨⟨j,hj⟩,Subtype.ext h⟩
  let v : Fin l.length ≃ ↥q.support := Equiv.ofBijective vl hVl
  let Q : Perm ↥(q.support) :=
    { toFun := fun i => ⟨q i,Perm.apply_mem_support.mpr i.property⟩
      invFun := fun i => ⟨q.symm i,Perm.apply_mem_support.mp (by simpa using i.property)⟩
      left_inv := fun i => Subtype.ext (q.symm_apply_apply i)
      right_inv := fun i => Subtype.ext (q.apply_symm_apply i) }
  let S := (v.trans Q).trans v.symm
  have eval (i : Fin l.length) : l[(S i).val]=q l[i.val] := by
    have hh := v.apply_symm_apply (Q (v i))
    exact congrArg Subtype.val hh
  have hcon (i : Fin l.length) :
      S i=⟨0,by have := i.isLt; omega⟩ ∨ i < S i := by
    rcases lt_trichotomy i (S i) with f|f|f
    · exact Or.inr f
    · have hv : q l[i.val]=l[i.val] := by
        simpa only [← f] using (eval i).symm
      exact (Perm.mem_support.mp (v i).property hv).elim
    · by_cases f0 : (S i).val=0
      · exact Or.inl (Fin.ext f0)
      · have n := chord_forbidden F hr u honly l hn head hPath i.val (S i).val i.isLt
          (Nat.pos_of_ne_zero f0) f
        have hq' := hq l[i.val]
        rw [← eval i] at hq'
        exact (n hq').elim
  ext x
  by_cases h : x∈p.support
  · have hmem : x∈l := by rwa [← hset,List.mem_toFinset] at h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hmem
    rw [← he,List.formPerm_apply_getElem l hn i hi,← eval ⟨i,hi⟩]
    have e : (⟨(i+1)%l.length,Nat.mod_lt _ (by omega)⟩ : Fin l.length) = S ⟨i,hi⟩ :=
      Fin.ext (force_successors S hcon ⟨i,hi⟩).symm
    exact congrArg (fun j : Fin l.length => l[j.val]) e
  · rw [Perm.notMem_support.mp h,Perm.notMem_support.mp (hs ▸ h)]

set_option maxHeartbeats 1800000 in
lemma upper (E T : Finset (V × V)) (f s : V × V) (d b : ℕ) (hd : 0 < d)
    (hD : Disjoint E T) (hT : T.card=d+2) (hf : f∈T) (hs : s∈T) (hfs : f≠s)
    (h : baseline E T f s b) :
    d+2 ≤ Fintype.card V ∧ b ≤ 2^(Fintype.card V-(d+2)) := by
  classical
  have pick : ∃ e∈T, e≠f ∧ e≠s := by
    by_contra! hh
    have hs : T ⊆ {f,s} := by
      intro e he
      by_cases h : e=f
      · simp [h]
      · simp [hh e he h]
    have card := Finset.card_le_card hs
    rw [hT,Finset.card_insert_of_notMem (by simpa using hfs), Finset.card_singleton] at card
    omega
  obtain ⟨e,he,hef,hes⟩ := pick
  obtain ⟨q,hfull,hq,huniq⟩ := used_all E T f s e b hD he hef hes hf hs h
  let A := T.image Prod.fst
  have cardA : A.card=d+2 := by
    rw [Finset.card_image_of_injOn,hT]
    intro a ha z hz eq
    exact Prod.ext eq ((hq a ha).symm.trans (eq ▸ hq z hz))
  have boundA : d+2 ≤ Fintype.card V := by rw [← cardA]; simpa using Finset.card_le_card (Finset.subset_univ A)
  let u := e.1
  let F (i j : V) := (i,q j)∈E ∪ T
  let normalize (p : Perm V) : Perm V := p.trans q.symm
  have diag (x : V) : F x x := hfull x
  have only (p : Perm V) (hp : ∀ i, F i (p i)) (hr : p u=u) : p=1 := by
    have hp' : valid E T (p.trans q) := hp
    have hu : (p.trans q) e.1=e.2 := by
      change q (p u)=e.2
      rw [hr]
      exact hq e he
    have eq := huniq _ hp' hu
    ext x
    have heq := congrArg (fun z : Perm V => z x) eq
    exact q.injective heq
  let G := matchings E ∅
  have hg : G.card=b := by
    have hn : (∅ : Finset (V × V)) ≠ T := fun eq => by simpa [← eq] using he
    simpa [G,hn] using h ∅ (Finset.empty_subset _)
  have val (p : Perm V) (hp : p∈G) (i : V) : (i,p i)∈E := by simpa using mem_matches.mp hp i
  have normalized (p : Perm V) (hp : p∈G) (i : V) : F i (normalize p i) := by
    change (i,q (q.symm (p i)))∈E ∪ T
    rw [q.apply_symm_apply]
    exact Finset.mem_union_left _ (val p hp i)
  have inc (p : Perm V) (hp : p∈G) : A ⊆ (normalize p).support := by
    intro a ha
    obtain ⟨z,hz,hza⟩ := Finset.mem_image.mp ha
    subst a
    apply Perm.mem_support.mpr
    intro ee
    have hq' : p z.1=z.2 := (q.apply_symm_apply _).symm.trans
      ((congrArg q ee).trans (hq z hz))
    have zz := val p hp z.1
    rw [hq'] at zz
    exact Finset.disjoint_left.mp hD zz hz
  let key (p : Perm V) := (normalize p).support \ A
  have injective : Set.InjOn key (G : Set (Perm V)) := by
    intro p hp z hz eq
    have hSup : (normalize p).support=(normalize z).support := by
      rw [← Finset.sdiff_union_of_subset (inc p hp),← Finset.sdiff_union_of_subset (inc z hz)]
      change key p ∪ A = key z ∪ A
      rw [eq]
    have hu : u∈(normalize p).support := inc p hp (Finset.mem_image.mpr ⟨e,he,rfl⟩)
    have eq' := support_rigid F diag u only _ _ (normalized p hp) (normalized z hz) hu hSup
    ext x
    exact q.symm.injective (congrArg (fun z : Perm V => z x) eq')
  have hincl : G.image key ⊆ (Finset.univ \ A).powerset := by
    intro K hk
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl)
  have bc := Finset.card_le_card hincl
  rw [Finset.card_image_of_injOn injective,hg,Finset.card_powerset,
    Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,cardA] at bc
  exact ⟨boundA,bc⟩


def minAllowed {A : Type} [LinearOrder A] (S : Finset A) (z : Bool) (B : Finset A) : Prop :=
  (B=∅ ∧ z=true) ∨ ∃ a∈B, a∈S ∧ ∀ x∈B, a ≤ x

noncomputable def chosenSubsets {A : Type} [LinearOrder A]
    (W S : Finset A) (z : Bool) : Finset (Finset A) := by
  classical
  exact W.powerset.filter (minAllowed S z)

lemma mem_chosen {A : Type} [LinearOrder A] {W S B : Finset A} {z : Bool} :
    B∈chosenSubsets W S z ↔ B⊆W ∧ minAllowed S z B := by
  simp [chosenSubsets]

set_option maxHeartbeats 1400000 in
lemma realize_min {A : Type} [LinearOrder A] (W : Finset A) (b : ℕ) (hb : b ≤ 2^W.card) :
    ∃ (S : Finset A) (z : Bool), S ⊆ W ∧ (chosenSubsets W S z).card=b := by
  classical
  induction W using Finset.strongInductionOn generalizing b with
  | _ W ih =>
    by_cases hW : W.Nonempty
    · let x := W.min' hW
      let R := W.erase x
      have hx : x∈W := Finset.min'_mem _ _
      have hRx : x∉R := Finset.notMem_erase _ _
      have hRW : R ⊂ W := Finset.erase_ssubset hx
      have hc : W.card=R.card+1 := by rw [Finset.card_erase_of_mem hx]; have := Finset.card_pos.mpr hW; omega
      have lt (v : A) (hv : v∈R) : x < v :=
        lt_of_le_of_ne (Finset.min'_le W v (Finset.mem_erase.mp hv).2) (Ne.symm (Finset.mem_erase.mp hv).1)
      rw [hc,pow_succ] at hb
      let k := 2^R.card
      let enabled := k < b
      let rest := if enabled then b-k else b
      have hr : rest ≤ k := by
        by_cases he : enabled
        · have he' : k < b := he
          change b ≤ k*2 at hb
          simp only [rest,if_pos he]
          omega
        · have he' : ¬k < b := he
          simp only [rest,if_neg he]
          omega
      obtain ⟨S,z,hS,hz⟩ := ih R hRW rest hr
      have hnot : x∉S := fun h => hRx (hS h)
      let P := if enabled then insert x S else S
      let L := chosenSubsets R S z
      let M := if enabled then R.powerset.image (insert x) else (∅ : Finset (Finset A))
      have hP : P⊆W := by
        by_cases he : enabled
        · simp only [P,if_pos he]
          exact Finset.insert_subset hx (hS.trans hRW.subset)
        · simp only [P,if_neg he]
          exact hS.trans hRW.subset
      have memP (v : A) (hv : v≠x) : v∈P ↔ v∈S := by
        by_cases he : enabled <;> simp [P,he,hv]
      have memRoot : x∈P ↔ enabled := by
        by_cases he : enabled <;> simp [P,he,hnot]
      have simple (B : Finset A) (hBx : x∉B) : minAllowed P z B ↔ minAllowed S z B := by
        unfold minAllowed
        refine or_congr Iff.rfl ⟨?_,?_⟩
        · rintro ⟨a,ha,hap,hmin⟩
          exact ⟨a,ha,(memP a (fun he => hBx (he ▸ ha))).mp hap,hmin⟩
        · rintro ⟨a,ha,has,hmin⟩
          exact ⟨a,ha,(memP a (fun he => hBx (he ▸ ha))).mpr has,hmin⟩
      have plus (B : Finset A) (hBx : x∈B)
          (hBW : B⊆W) : minAllowed P z B ↔ enabled := by
        constructor
        · rintro (⟨eq,_⟩|⟨a,ha,hap,hmin⟩)
          · simp [eq] at hBx
          · have eq : a=x := le_antisymm (hmin _ hBx) (Finset.min'_le W _ (hBW ha))
            exact memRoot.mp (eq ▸ hap)
        · intro hh
          exact Or.inr ⟨x,hBx,memRoot.mpr hh,fun v hv => Finset.min'_le W _ (hBW hv)⟩
      have same : chosenSubsets W P z = L ∪ M := by
        ext B
        constructor
        · intro hB
          obtain ⟨hBW,hmin⟩ := mem_chosen.mp hB
          by_cases he : x∈B
          · have hn := (plus B he hBW).1 hmin
            apply Finset.mem_union_right L
            simp only [M,if_pos hn]
            refine Finset.mem_image.mpr ⟨B.erase x,Finset.mem_powerset.mpr ?_,Finset.insert_erase he⟩
            intro a ha
            obtain ⟨hx,hab⟩ := Finset.mem_erase.mp ha
            exact Finset.mem_erase.mpr ⟨hx,hBW hab⟩
          · apply Finset.mem_union_left M
            exact mem_chosen.mpr ⟨fun a ha => Finset.mem_erase.mpr
              ⟨fun eq => he (eq ▸ ha),hBW ha⟩,(simple B he).1 hmin⟩
        · intro hB
          rcases Finset.mem_union.mp hB with hh | hh
          · obtain ⟨hBR,hmin⟩ := mem_chosen.mp hh
            exact mem_chosen.mpr ⟨hBR.trans hRW.subset,(simple B (fun h => hRx (hBR h))).2 hmin⟩
          · by_cases he : enabled
            · simp only [M,if_pos he] at hh
              obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hh
              have hsub := Finset.insert_subset hx ((Finset.mem_powerset.mp hD).trans hRW.subset)
              exact mem_chosen.mpr ⟨hsub,(plus _ (Finset.mem_insert_self _ _) hsub).2 he⟩
            · simp [M,he] at hh
      have hdis : Disjoint L M := Finset.disjoint_left.mpr fun B hb hb' => by
        have hnot' : x∉B := fun h => hRx ((mem_chosen.mp hb).1 h)
        by_cases he : enabled
        · simp only [M,if_pos he] at hb'
          obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hb'
          exact hnot' (Finset.mem_insert_self _ _)
        · simp [M,he] at hb'
      have cm : (R.powerset.image (insert x)).card=k := by
        rw [Finset.card_image_of_injOn,Finset.card_powerset]
        intro D hD B hB eq
        have he := congrArg (fun U : Finset A => U.erase x) eq
        simpa only [Finset.erase_insert (fun h => hRx (Finset.mem_powerset.mp hD h)),
          Finset.erase_insert (fun h => hRx (Finset.mem_powerset.mp hB h))] using he
      refine ⟨P,z,hP,?_⟩
      rw [same,Finset.card_union_of_disjoint hdis,show L.card=rest from hz]
      by_cases he : enabled
      · have hlt : k < b := he
        simp only [rest,M,if_pos he,cm]
        omega
      · simp [rest,M,he]
    · have e : W=∅ := Finset.not_nonempty_iff_eq_empty.mp hW
      subst W
      refine ⟨∅,decide (b=1),Finset.Subset.rfl,?_⟩
      have he : b ≤ 1 := by simpa using hb
      interval_cases b
      · simp [chosenSubsets,minAllowed]
      · change ((Finset.powerset (∅ : Finset A)).filter (minAllowed ∅ true)).card=1
        rw [Finset.powerset_empty, Finset.filter_eq_self.mpr]
        · simp
        · intro B hB
          have he : B=∅ := Finset.mem_singleton.mp hB
          exact Or.inl ⟨he,rfl⟩

noncomputable def sortedOrder {A : Type} [LinearOrder A] (S : Finset A) := S.sort (· ≤ ·)

noncomputable def sweep {A : Type} [LinearOrder A] (S : Finset A) : Perm A :=
  (sortedOrder S).formPerm

lemma sweep_support {A : Type} [LinearOrder A] [Fintype A] (S : Finset A) (h : 2 ≤ S.card) :
    (sweep S).support=S := by
  have hn : (sortedOrder S).Nodup := Finset.sort_nodup _ _
  rw [sweep,List.support_formPerm_of_nodup _ hn]
  · simp [sortedOrder]
  · intro x hh
    have hl : (sortedOrder S).length=S.card := by simp [sortedOrder]
    rw [hh] at hl
    simp at hl
    omega

set_option maxHeartbeats 1200000 in
lemma sweep_order {A : Type} [LinearOrder A] (S : Finset A)
    {i : A} (hi : i∈S) :
    (∃ j∈S, i < j) →
      i < sweep S i ∧ ∀ j∈S, i < j → sweep S i ≤ j := by
  intro hex
  let l := sortedOrder S
  have hN : l.Nodup := Finset.sort_nodup _ _
  have hP : l.Pairwise (· < ·) := by
    have h := Finset.pairwise_sort S (· ≤ ·)
    exact h.imp₂ (fun _ _ h₁ h₂ => lt_of_le_of_ne h₁ h₂) (List.nodup_iff_pairwise_ne.mp hN)
  have getLT (a b : ℕ) (ha : a < l.length) (hb : b < l.length) (hab : a < b) :
      l[a] < l[b] := List.pairwise_iff_getElem.mp hP _ _ ha hb hab
  have mem (x : A) : x∈l ↔ x∈S := by simp [l,sortedOrder]
  have first (x : A) (hx : x∈S) : ∃ (j : ℕ) (hj : j < l.length), l[j]=x :=
    List.mem_iff_getElem.mp ((mem _).2 hx)
  have funEq (a : ℕ) (ha : a < l.length) (ha' : a+1 < l.length) : sweep S l[a]=l[a+1] :=
    List.formPerm_apply_lt_getElem l hN a ha'
  obtain ⟨a,ha,rfl⟩ := first i hi
  have after (v : A) (hv : v ∈ S) (hlt : l[a] < v) :
      ∃ (b : ℕ) (hb : b < l.length), l[b]=v ∧ a < b := by
    obtain ⟨b,hb,rfl⟩ := first v hv
    refine ⟨b,hb,rfl,?_⟩
    rcases lt_trichotomy a b with h | h | h
    · exact h
    · subst b
      exact (lt_irrefl _ hlt).elim
    · exact ((not_lt_of_gt hlt) (getLT _ _ hb ha h)).elim
  obtain ⟨j,hj,hjj⟩ := hex
  obtain ⟨b,hb,_,hab⟩ := after j hj hjj
  have ha' : a+1 < l.length := by omega
  rw [funEq a ha ha']
  refine ⟨getLT _ _ ha ha' (by omega),?_⟩
  intro v hv hv'
  obtain ⟨c,hc,rfl,hac⟩ := after v hv hv'
  rcases Nat.eq_or_lt_of_le (show a+1 ≤ c by omega) with he | hlt
  · exact le_of_eq (by subst c; rfl)
  · exact (getLT _ _ ha' hc hlt).le

lemma sweep_mem {A : Type} [LinearOrder A] {S : Finset A} {i : A} (hi : i∈S) :
    sweep S i∈S := by
  have h : i∈sortedOrder S := by simpa [sortedOrder] using hi
  exact (Finset.mem_sort (· ≤ ·)).1 (List.formPerm_apply_mem_of_mem h)

lemma sweep_fix {A : Type} [LinearOrder A] {S : Finset A} {i : A} (hi : i∉S) :
    sweep S i=i := by
  exact List.formPerm_apply_of_notMem (by simpa [sortedOrder] using hi)

lemma sweep_next {A : Type} [LinearOrder A] (S : Finset A) {i j : A}
    (hi : i∈S) (hj : j∈S) (hij : i < j) (hmin : ∀ x∈S, i < x → j ≤ x) :
    sweep S i=j := by
  have h := sweep_order S hi ⟨j,hj,hij⟩
  exact le_antisymm (h.2 j hj hij) (hmin _ (sweep_mem hi) h.1)

lemma sweep_last {A : Type} [LinearOrder A] (S : Finset A) {i root : A}
    (hi : i∈S) (hr : root∈S) (hit : ∀ j∈S, j ≤ i) (hrt : ∀ j∈S, root ≤ j) :
    sweep S i=root := by
  let l := sortedOrder S
  have hn : l.Nodup := Finset.sort_nodup _ _
  have hp : l.Pairwise (· < ·) :=
    (Finset.pairwise_sort S (· ≤ ·)).imp₂ (fun _ _ h₁ h₂ => lt_of_le_of_ne h₁ h₂)
      (List.nodup_iff_pairwise_ne.mp hn)
  have hm (x : A) : x∈l ↔ x∈S := by simp [l,sortedOrder]
  obtain ⟨a,ha,hr0⟩ := List.mem_iff_getElem.mp ((hm _).2 hr)
  obtain ⟨b,hb,hi0⟩ := List.mem_iff_getElem.mp ((hm _).2 hi)
  have hN : 0 < l.length := by omega
  have az : a=0 := by
    by_contra h
    have hc := List.pairwise_iff_getElem.mp hp 0 a hN ha (by omega)
    rw [hr0] at hc
    exact (not_lt_of_ge (hrt _ ((hm _).1 (List.getElem_mem hN)))) hc
  have bl : b+1=l.length := by
    by_contra h
    have hbl : b+1 < l.length := by omega
    have hc := List.pairwise_iff_getElem.mp hp b (b+1) hb hbl (by omega)
    rw [hi0] at hc
    exact (not_lt_of_ge (hit _ ((hm _).1 (List.getElem_mem hbl)))) hc
  change l.formPerm i=root
  rw [← hi0, List.formPerm_apply_getElem _ hn]
  simpa [bl,az] using hr0

lemma forwardRootOnly {n : ℕ} (F : Fin n → Fin n → Prop) (root : Fin n)
    (hf : ∀ i j, F i j → i=j ∨ j=root ∨ i < j) :
    ∀ p : Perm (Fin n), (∀ i, F i (p i)) → p root=root → p=1 := by
  intro p hp hFix
  by_contra hneq
  have hn : p.support.Nonempty := by
    by_contra h
    exact hneq (Perm.support_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp h))
  let v := p.support.max' hn
  have hv : v∈p.support := Finset.max'_mem _ _
  have hMax : p v ≤ v := Finset.le_max' _ _ (Perm.apply_mem_support.mpr hv)
  rcases hf _ _ (hp v) with he|he|he
  · exact Perm.mem_support.mp hv he.symm
  · exact Perm.mem_support.mp hv (by have h := p.injective (he.trans hFix.symm); simpa [h] using hFix)
  · exact not_lt_of_ge hMax he


def arch {n : ℕ} (d : ℕ) (S : Finset (Fin n)) (z : Bool) (i j : Fin n) : Prop :=
  (i=j ∧ d < i.val ∧ i.val < n-1) ∨
  (i.val+1 < d ∧ j.val=i.val+1) ∨
  (i.val+1=d ∧ (j.val=d ∨ j.val=n-1)) ∨
  ((i.val=d ∨ i.val=n-1) ∧ j.val=0) ∨
  (i.val=d ∧ d < j.val ∧ ((j.val < n-1 ∧ j∈S) ∨ (j.val=n-1 ∧ z=true))) ∨
  (d < i.val ∧ i.val < n-1 ∧ i < j)

def iDiag {V : Type} : V ↪ (V × V) := ⟨fun v => (v,v), fun _ _ h => congrArg Prod.fst h⟩

lemma mem_diag {V : Type} (A : Finset V) (x y : V) :
    (x,y) ∈ A.map iDiag ↔ x=y ∧ x∈A := by
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨rfl,ha⟩
  · rintro ⟨rfl,h⟩
    exact Finset.mem_map.mpr ⟨_,h,rfl⟩

lemma arch_order {n d : ℕ} {S : Finset (Fin n)} {z : Bool} {i j : Fin n}
    (hn : d+2 ≤ n) (h : arch d S z i j) : i=j ∨ j.val=0 ∨ i < j := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl h.1
  · right; right; change i.val < j.val; omega
  · right; right
    rcases h.2 with q|q
    · change i.val < j.val; omega
    · change i.val < j.val; have := j.isLt; omega
  · exact Or.inr (Or.inl h.2)
  · exact Or.inr (Or.inr (show i.val < j.val by omega))
  · exact Or.inr (Or.inr h.2.2)

lemma arch_diagonal {n d : ℕ} (hd : 0 < d) (hn : d+2 ≤ n) (S : Finset (Fin n)) (z : Bool) (i : Fin n) :
    arch d S z i i ↔ d < i.val ∧ i.val < n-1 := by
  constructor
  · rintro (h|h|h|h|h|h)
    · exact h.2
    · omega
    · rcases h.2 with q|q <;> omega
    · rcases h.1 with q|q <;> omega
    · omega
    · exact ((lt_irrefl _) h.2.2).elim
  · exact fun h => Or.inl ⟨rfl,h⟩

lemma arch_end {n d : ℕ} {S : Finset (Fin n)} {z : Bool} {i j : Fin n}
    (hn : d+2 ≤ n) (hi : i.val=n-1) (h : arch d S z i j) : j.val=0 := by
  rcases h with h | h | h | h | h | h <;> omega

lemma arch_pre {n d : ℕ} {S : Finset (Fin n)} {z : Bool} {i j : Fin n}
    (hn : d+2 ≤ n) (hj : d < j.val ∧ j.val < n-1) (he : i≠j) (h : arch d S z i j) :
    i.val=d ∨ (d < i.val ∧ i < j) := by
  rcases h with h|h|h|h|h|h
  · exact (he h.1).elim
  · omega
  · rcases h.2 with q|q <;> omega
  · omega
  · exact Or.inl h.1
  · exact Or.inr ⟨h.1,h.2.2⟩

lemma arch_mid {n d : ℕ} {S : Finset (Fin n)} {z : Bool} {i j : Fin n}
    (hi : d < i.val ∧ i.val < n-1) (he : i≠j) (h : arch d S z i j) : i < j := by
  rcases h with h|h|h|h|h|h
  · exact (he h.1).elim
  · omega
  · omega
  · rcases h.1 with q|q <;> omega
  · omega
  · exact h.2.2

lemma arch_first {n d : ℕ} {S : Finset (Fin n)} {z : Bool} {i j : Fin n}
    (hn : d+2 ≤ n) (hi : i.val=d) (hz : j.val≠0) (h : arch d S z i j) :
    (d < j.val ∧ j.val < n-1 ∧ j∈S) ∨ (j.val=n-1 ∧ z=true) := by
  rcases h with h|h|h|h|h|h
  · omega
  · omega
  · omega
  · exact (hz h.2).elim
  · exact h.2.2.elim (fun q => Or.inl ⟨h.2.1,q⟩) Or.inr
  · omega

lemma arch_chain {n d : ℕ} {S : Finset (Fin n)} {z : Bool} {i j : Fin n}
    (hn : d+2 ≤ n) (hi : i.val < d) (h : arch d S z i j) :
    (i.val+1 < d ∧ j.val=i.val+1) ∨
      (i.val+1=d ∧ (j.val=d ∨ j.val=n-1)) := by
  rcases h with h|h|h|h|h|h
  · omega
  · exact Or.inl h
  · exact Or.inr h
  · rcases h.1 with q|q <;> omega
  · omega
  · omega

def movedLine {n : ℕ} (i j r : Fin n) : Prop := i=j ∨ j=r ∨ i < j

lemma sweep_forward {n : ℕ} (Q : Finset (Fin n)) (r : Fin n)
    (hr : r.val=0) (hq : r∈Q) :
    ∀ i, movedLine i (sweep Q i) r := by
  intro i
  by_cases hi : i∈Q
  · by_cases h : ∃ j∈Q, i < j
    · exact Or.inr (Or.inr (sweep_order Q hi h).1)
    · right; left
      apply sweep_last Q hi hq
      · intro j hj
        by_contra hn
        exact h ⟨j,hj,lt_of_not_ge hn⟩
      · intro j hj
        change r.val ≤ j.val
        omega
  · exact Or.inl (sweep_fix hi).symm

lemma sweep_is_unique {n : ℕ} (Q : Finset (Fin n)) (r : Fin n) (hr : r.val=0)
    (hq : r∈Q) (hcard : 2 ≤ Q.card) (p : Perm (Fin n)) (hP : p.support=Q)
    (hFor : ∀ i, movedLine i (p i) r) : p=sweep Q := by
  apply support_rigid (fun i j => movedLine i j r) (fun _ => Or.inl rfl) r
    (forwardRootOnly _ r (fun _ _ h => h)) p _ hFor (sweep_forward Q r hr hq)
  · exact hP.symm ▸ hq
  · rw [hP,sweep_support Q hcard]

lemma range_class {n d : ℕ} (hn : d+2 ≤ n) {r f s : Fin n}
    (hr : r.val=0) (hf : f.val=d) (hs : s.val=n-1) (v : Fin n) :
    v < f ∨ v=f ∨ v∈Finset.Ioo f s ∨ v=s := by
  by_cases he : v.val < d
  · exact Or.inl (by change v.val < f.val; omega)
  by_cases hj : v.val=d
  · exact Or.inr (Or.inl (Fin.ext (hj.trans hf.symm)))
  by_cases hlast : v.val=n-1
  · exact Or.inr (Or.inr (Or.inr (Fin.ext (hlast.trans hs.symm))))
  have hv := v.isLt
  exact Or.inr (Or.inr (Or.inl (Finset.mem_Ioo.mpr
    ⟨show f.val < v.val by omega,show v.val < s.val by omega⟩)))

set_option maxHeartbeats 1800000 in
lemma construct_cycle {n d : ℕ} (hd : 0 < d) (hn : d+2 ≤ n) {r f s : Fin n}
    (hr : r.val=0) (hf : f.val=d) (hs : s.val=n-1)
    (S U : Finset (Fin n)) (z : Bool)
    (hU : U⊆Finset.Ioo f s) (chooseF chooseS : Prop) [Decidable chooseF] [Decidable chooseS]
    (hm : chooseF ∨ chooseS)
    (hBoth : chooseF → chooseS → minAllowed S z U)
    (hExt : U.Nonempty → chooseF ∧ chooseS) :
    let J := (Finset.Iio f ∪ (if chooseF then {f} else ∅)) ∪
      ((if chooseS then {s} else ∅) ∪ U)
    ∀ i∈J, arch d S z i (sweep J i) := by
  dsimp only
  let J := (Finset.Iio f ∪ (if chooseF then {f} else ∅)) ∪
    ((if chooseS then {s} else ∅) ∪ U)
  have fs : f < s := by change f.val < s.val; omega
  have rJ : r∈J := by
    have rF : r < f := by change r.val < f.val; omega
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Iio.mpr rF))
  have minr (x : Fin n) (_ : x∈J) : r ≤ x := by change r.val ≤ x.val; omega
  have fJ : f∈J ↔ chooseF := by
    have fnU : f∉U := fun h => (lt_irrefl _) (Finset.mem_Ioo.mp (hU h)).1
    by_cases chF : chooseF <;> by_cases chS : chooseS <;>
      simp [J,chF,chS,ne_of_lt fs,fnU]
  have sJ : s∈J ↔ chooseS := by
    have snU : s∉U := fun h => (lt_irrefl _) (Finset.mem_Ioo.mp (hU h)).2
    by_cases chF : chooseF <;> by_cases chS : chooseS <;>
      simp [J,chF,chS,ne_of_gt fs,not_lt_of_ge fs.le,snU]
  have uJ (x : Fin n) (hx : x∈U) : x∈J :=
    Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have cls (x : Fin n) (hx : x∈J) : x < f ∨ x=f ∨ x=s ∨ x∈U := by
    rcases Finset.mem_union.mp hx with h|h
    · rcases Finset.mem_union.mp h with hi|hf
      · exact Or.inl (Finset.mem_Iio.mp hi)
      · right; left
        by_cases h : chooseF <;> simpa [h] using hf
    · rcases Finset.mem_union.mp h with hi|hU
      · right; right; left
        by_cases h : chooseS <;> simpa [h] using hi
      · exact Or.inr (Or.inr (Or.inr hU))
  have pre (v : Fin n) (h : v < f) : v∈J :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Iio.mpr h))
  intro i hi
  change arch d S z i (sweep J i)
  rcases cls i hi with h|eq|eq|h
  · have hlt : i.val < d := by simpa [Fin.lt_def,hf] using h
    by_cases hh : i.val+1 < d
    · let j : Fin n := ⟨i.val+1,by omega⟩
      have hj : j < f := show i.val+1 < f.val by omega
      have e : sweep J i=j := sweep_next J hi (pre j hj) (show i.val < i.val+1 by omega)
        (fun x hx h => show j.val ≤ x.val from (show i.val < x.val from h))
      rw [e]
      exact Or.inr (Or.inl ⟨hh,rfl⟩)
    · have hek : i.val+1=d := by omega
      by_cases yes : chooseF
      · have e : sweep J i=f := sweep_next J hi (fJ.mpr yes) h
          (fun x hx hx' => show f.val ≤ x.val from (by have : i.val < x.val := hx'; omega))
        rw [e]
        exact Or.inr (Or.inr (Or.inl ⟨hek,Or.inl hf⟩))
      · have ys : chooseS := hm.resolve_left yes
        have noU : U=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h => yes (hExt h).1)
        have e : sweep J i=s := sweep_next J hi (sJ.mpr ys) (h.trans fs) (by
          intro x hx hx'
          rcases cls x hx with hlt|rfl|rfl|hh
          · have h' : i.val < x.val := hx'
            change x.val < f.val at hlt
            omega
          · exact (yes (fJ.mp hx)).elim
          · rfl
          · simp [noU] at hh)
        rw [e]
        exact Or.inr (Or.inr (Or.inl ⟨hek,Or.inr hs⟩))
  · subst i
    have yes : chooseF := fJ.mp hi
    by_cases ys : chooseS
    · rcases hBoth yes ys with hnil|⟨v,hv,hvS,hmin⟩
      · have e : sweep J f=s := sweep_next J hi (sJ.mpr ys) fs (by
          intro x hx hx'
          rcases cls x hx with h|rfl|rfl|h
          · exact (not_lt_of_ge h.le hx').elim
          · exact (lt_irrefl _ hx').elim
          · rfl
          · simp [hnil.1] at h)
        rw [e]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf,
          show d < s.val by omega,Or.inr ⟨hs,hnil.2⟩⟩))))
      · have hvs := Finset.mem_Ioo.mp (hU hv)
        have e : sweep J f=v := sweep_next J hi (uJ v hv) hvs.1 (by
          intro x hx hx'
          rcases cls x hx with hlt|rfl|rfl|hU'
          · exact (not_lt_of_ge hlt.le hx').elim
          · exact (lt_irrefl _ hx').elim
          · exact hvs.2.le
          · exact hmin x hU')
        rw [e]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf,by simpa [Fin.lt_def,hf] using hvs.1,
          Or.inl ⟨by simpa [Fin.lt_def,hs] using hvs.2,hvS⟩⟩))))
    · have noU : U=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h => ys (hExt h).2)
      have e : sweep J f=r := sweep_last J hi rJ (by
        intro x hx
        rcases cls x hx with hlt|rfl|rfl|hh
        · exact hlt.le
        · rfl
        · exact (ys (sJ.mp hx)).elim
        · simp [noU] at hh) minr
      rw [e]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl hf,hr⟩)))
  · subst i
    have e : sweep J s=r := sweep_last J hi rJ (by
      intro x hx
      have := x.isLt
      change x.val ≤ s.val
      omega) minr
    rw [e]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr hs,hr⟩)))
  · have io := Finset.mem_Ioo.mp (hU h)
    have more : ∃ v∈J, i < v := ⟨s,sJ.mpr (hExt ⟨i,h⟩).2,io.2⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by simpa [Fin.lt_def,hf] using io.1, by simpa [Fin.lt_def,hs] using io.2,
        (sweep_order J hi more).1⟩))))

set_option maxHeartbeats 1600000 in
lemma lower (n d b : ℕ) (hd : 0 < d) (hn : d+2 ≤ n) (hb : b ≤ 2^(n-(d+2))) :
    ∃ E T : Finset (Fin n × Fin n), ∃ f s : Fin n × Fin n,
      Disjoint E T ∧ T.card=d+2 ∧ f∈T ∧ s∈T ∧ f≠s ∧ baseline E T f s b := by
  classical
  let r : Fin n := ⟨0,by omega⟩
  let f : Fin n := ⟨d,by omega⟩
  let s : Fin n := ⟨n-1,by omega⟩
  let Q : Finset (Fin n) := Finset.Iio f
  let W : Finset (Fin n) := Finset.Ioo f s
  let A := insert f (insert s Q)
  let T := A.map iDiag
  have fs : f < s := show d < n-1 by omega
  have rc : r∈Q := Finset.mem_Iio.mpr (show (0:ℕ) < d from hd)
  have fA : f∈A := by simp [A]
  have sA : s∈A := by simp [A]
  have Qc : Q.card=d := Fin.card_Iio f
  have Aopen (x : Fin n) : x∈A ↔ x=f ∨ x=s ∨ x∈Q := by simp [A]
  have QA : Q ⊆ A := fun x hx => (Aopen x).2 (Or.inr (Or.inr hx))
  have rA : r∈A := QA rc
  have Ac : A.card=d+2 := by
    have fs' : f∉insert s Q := by simp [Q,ne_of_lt fs]
    have sq : s∉Q := by simp [Q,not_lt_of_ge fs.le]
    dsimp only [A]
    rw [Finset.card_insert_of_notMem fs',Finset.card_insert_of_notMem sq,Qc]
  have ltW (v : Fin n) : v∈W ↔ d < v.val ∧ v.val < n-1 := Finset.mem_Ioo
  have WC : W.card=n-(d+2) := by
    change (Finset.Ioo f s).card=_
    rw [Fin.card_Ioo]
    change n-1-d-1=n-(d+2)
    omega
  have Wcompl (v : Fin n) : v∈W ↔ v∉A := by
    rw [Aopen,ltW]
    simp only [Q,Finset.mem_Iio,Fin.lt_def,Fin.ext_iff]
    have h := v.isLt
    change d < v.val ∧ v.val < n-1 ↔ ¬(v.val=d ∨ v.val=n-1 ∨ v.val < d)
    omega
  rw [← WC] at hb
  obtain ⟨S,z,hSW,hb⟩ := realize_min W b hb
  let E := Finset.univ.filter (fun e : Fin n × Fin n => arch d S z e.1 e.2)
  have Eopen (i j : Fin n) : (i,j)∈E ↔ arch d S z i j := by simp [E]
  have Dis : Disjoint E T := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ hE hT
    obtain ⟨rfl,ha⟩ := (mem_diag A i j).mp hT
    exact (Wcompl i).mp ((ltW i).mpr ((arch_diagonal hd hn S z i).mp ((Eopen i i).mp hE))) ha
  refine ⟨E,T,(f,f),(s,s),Dis,by simpa [T] using Ac, (mem_diag A f f).2 ⟨rfl,fA⟩,
    (mem_diag A s s).2 ⟨rfl,sA⟩,fun eq => (ne_of_lt fs) (congrArg Prod.fst eq),?_⟩
  intro X hX
  have idOK : valid E X 1 ↔ X=T := by
    constructor
    · intro h
      apply hX.antisymm
      intro e he
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp he
      have ht : (v,v)∈T := (mem_diag A v v).2 ⟨rfl,hv⟩
      exact (Finset.mem_union.mp (h v)).resolve_left
        (fun hh => Finset.disjoint_left.mp Dis hh ht)
    · intro h v
      by_cases hv : v∈A
      · exact Finset.mem_union_right _ (h.symm ▸ (mem_diag A v v).2 ⟨rfl,hv⟩)
      · exact Finset.mem_union_left _ ((Eopen v v).2 (Or.inl ⟨rfl, (ltW v).mp ((Wcompl v).2 hv)⟩))
  let F := (chosenSubsets W S z).image (fun U => sweep (A ∪ U))
  let justF := sweep (insert f Q)
  let justS := sweep (insert s Q)
  let B := if (f,f)∈X then {justS} else (∅ : Finset (Perm (Fin n)))
  let C := if (s,s)∈X then {justF} else (∅ : Finset (Perm (Fin n)))
  let D := if X=T then {1} else (∅ : Finset (Perm (Fin n)))
  have full_card (U : Finset (Fin n)) : 2 ≤ (A ∪ U).card :=
    le_trans (by rw [Ac]; omega) (Finset.card_le_card Finset.subset_union_left)
  have fQ : f∉Q := by simp [Q]
  have sQ : s∉Q := by simp [Q,not_lt_of_ge fs.le]
  have fc : 2 ≤ (insert f Q).card := by rw [Finset.card_insert_of_notMem fQ,Qc]; omega
  have sc : 2 ≤ (insert s Q).card := by rw [Finset.card_insert_of_notMem sQ,Qc]; omega
  have suppF : justF.support=insert f Q := sweep_support _ fc
  have suppS : justS.support=insert s Q := sweep_support _ sc
  have nonneg (i : Fin n) (_ : i∈(Finset.univ : Finset (Fin n))) : r ≤ i :=
    show (0:ℕ) ≤ i.val from Nat.zero_le _
  have inF {p : Perm (Fin n)} (hp : p∈F) : f∈p.support ∧ s∈p.support := by
    obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hp
    rw [sweep_support _ (full_card U)]
    exact ⟨Finset.mem_union_left _ fA,Finset.mem_union_left _ sA⟩
  have fcnt : F.card=b := by
    rw [Finset.card_image_of_injOn,hb]
    intro U hU V hV eq
    have he := congrArg Perm.support eq
    rw [sweep_support _ (full_card U),sweep_support _ (full_card V)] at he
    ext a
    by_cases hv : a∈A
    · have hu : a∉U := fun h => (Wcompl a).mp ((mem_chosen.mp hU).1 h) hv
      have hv' : a∉V := fun h => (Wcompl a).mp ((mem_chosen.mp hV).1 h) hv
      simp [hu,hv']
    · have hh := Finset.ext_iff.mp he a
      simpa [hv] using hh
  have fixedOK (J : Finset (Fin n)) (hJ : ∀ i∈A, i∉J → (i,i)∈X)
      (hw : ∀ i∈J, arch d S z i (sweep J i)) : valid E X (sweep J) := by
    intro i
    by_cases hi : i∈J
    · exact Finset.mem_union_left _ ((Eopen i _).mpr (hw i hi))
    · rw [sweep_fix hi]
      by_cases ha : i∈A
      · exact Finset.mem_union_right _ (hJ i ha hi)
      · exact Finset.mem_union_left _ ((Eopen i i).mpr (Or.inl ⟨rfl,(ltW i).mp ((Wcompl i).mpr ha)⟩))
  have fullOK (U : Finset (Fin n)) (hu : U∈chosenSubsets W S z) : valid E X (sweep (A ∪ U)) := by
    obtain ⟨hu,hc⟩ := mem_chosen.mp hu
    apply fixedOK
    · intro i ha hj
      exact (hj (Finset.mem_union_left _ ha)).elim
    · have c := construct_cycle hd hn (r := r) (f := f) (s := s) rfl rfl rfl S U z hu True True
        (Or.inl trivial) (fun _ _ => hc) (fun _ => ⟨trivial,trivial⟩)
      have eq : (Q ∪ {f}) ∪ ({s} ∪ U)=A ∪ U := by
        ext i
        simp only [Aopen,Finset.mem_union,Finset.mem_singleton,or_assoc,or_left_comm,or_comm]
      have c' : ∀ i∈((Q ∪ {f}) ∪ ({s} ∪ U)), arch d S z i (sweep ((Q ∪ {f}) ∪ ({s} ∪ U)) i) := c
      rwa [eq] at c'
  have fOK (hf : (s,s)∈X) : valid E X justF := by
    change valid E X (sweep (insert f Q))
    apply fixedOK
    · intro i hi hni
      rcases (Aopen i).mp hi with rfl|rfl|hi
      · exact (hni (Finset.mem_insert_self _ _)).elim
      · exact hf
      · exact (hni (Finset.mem_insert_of_mem hi)).elim
    · have c := construct_cycle hd hn (r := r) (f := f) (s := s) rfl rfl rfl S ∅ z
        (Finset.empty_subset _) True False (Or.inl trivial) (fun _ h => h.elim)
          (fun h => (Finset.not_nonempty_empty h).elim)
      have eq : Q ∪ {f} = insert f Q := by ext i; simp [or_comm]
      have c' : ∀ i∈(Q ∪ {f}), arch d S z i (sweep (Q ∪ {f}) i) := by
        simpa only [if_pos trivial,if_neg not_false,Finset.empty_union,Finset.union_empty] using c
      rwa [eq] at c'
  have sOK (hs : (f,f)∈X) : valid E X justS := by
    change valid E X (sweep (insert s Q))
    apply fixedOK
    · intro i hi hni
      rcases (Aopen i).mp hi with rfl|rfl|hi
      · exact hs
      · exact (hni (Finset.mem_insert_self _ _)).elim
      · exact (hni (Finset.mem_insert_of_mem hi)).elim
    · have c := construct_cycle hd hn (r := r) (f := f) (s := s) rfl rfl rfl S ∅ z
        (Finset.empty_subset _) False True (Or.inr trivial) (fun h _ => h.elim)
          (fun h => (Finset.not_nonempty_empty h).elim)
      have eq : Q ∪ {s} = insert s Q := by ext i; simp [or_comm]
      have c' : ∀ i∈(Q ∪ {s}), arch d S z i (sweep (Q ∪ {s}) i) := by
        simpa only [if_pos trivial,if_neg not_false,Finset.empty_union,Finset.union_empty] using c
      rwa [eq] at c'
  have moved (p : Perm (Fin n)) (hp : valid E X p) {i : Fin n} (hi : i∈p.support) :
      arch d S z i (p i) := by
    rcases Finset.mem_union.mp (hp i) with h|h
    · exact (Eopen i _).mp h
    · have h' := (mem_diag A i (p i)).mp (hX h)
      exact (Perm.mem_support.mp hi h'.1.symm).elim
  have fixedMark (p : Perm (Fin n)) (hp : valid E X p) {i : Fin n} (hi : i∈A)
      (hf : i∉p.support) : (i,i)∈X := by
    have he := Perm.notMem_support.mp hf
    have hh := hp i
    rw [he] at hh
    exact (Finset.mem_union.mp hh).resolve_left
      (fun h => Finset.disjoint_left.mp Dis h ((mem_diag A i i).mpr ⟨rfl,hi⟩))
  have classify (p : Perm (Fin n)) (hp : valid E X p) (hne : p≠1) :
      p∈F ∨ ((f,f)∈X ∧ p=justS) ∨ ((s,s)∈X ∧ p=justF) := by
    have hLine (i : Fin n) : movedLine i (p i) r := by
      by_cases hi : i∈p.support
      · rcases arch_order hn (moved p hp hi) with h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr h)
      · exact Or.inl (Perm.notMem_support.mp hi).symm
    have hr : r∈p.support := Perm.mem_support.mpr (fun hr =>
      hne (forwardRootOnly _ r (fun _ _ h => h) p hLine hr))
    have hcard : 2 ≤ p.support.card := by
      have hne' : p r≠r := Perm.mem_support.mp hr
      have hs : ({p r,r} : Finset (Fin n)) ⊆ p.support :=
        Finset.insert_subset (Perm.apply_mem_support.mpr hr) (Finset.singleton_subset_iff.mpr hr)
      simpa [hne'] using Finset.card_le_card hs
    have eqSweep : p=sweep p.support := sweep_is_unique p.support r rfl hr hcard p rfl hLine
    have white (k : ℕ) (hk : k < d) : (⟨k,by omega⟩ : Fin n)∈p.support := by
      induction k with
      | zero => exact hr
      | succ k ih =>
        let i : Fin n := ⟨k,by omega⟩
        have h₁ : i∈p.support := ih (by omega)
        have h := arch_chain hn (show i.val < d from by dsimp [i]; omega) (moved p hp h₁)
        rcases h with h|h
        · exact (Fin.ext h.2 : p i = ⟨k+1,by omega⟩) ▸ Perm.apply_mem_support.mpr h₁
        · dsimp [i] at h
          omega
    have hQ : Q⊆p.support := by
      intro i hi
      have hv : i < f := Finset.mem_Iio.mp hi
      exact white i.val hv
    let u : Fin n := ⟨d-1,by omega⟩
    have hu : u∈p.support := white (d-1) (by omega)
    have uedge : (p u)=f ∨ (p u)=s := by
      rcases arch_chain hn (show u.val < d by dsimp [u]; omega) (moved p hp hu) with h|h
      · dsimp [u] at h
        omega
      · exact h.2.elim (fun e => Or.inl (Fin.ext e)) (fun e => Or.inr (Fin.ext e))
    have someMark : f∈p.support ∨ s∈p.support := by
      have h := Perm.apply_mem_support.mpr hu
      rcases uedge with e|e
      · exact Or.inl (e ▸ h)
      · exact Or.inr (e ▸ h)
    let U := p.support ∩ W
    have UW : U ⊆ W := Finset.inter_subset_right
    have both (h : U.Nonempty) : f∈p.support ∧ s∈p.support := by
      constructor
      · by_contra hf
        let a := U.min' h
        have ha := Finset.min'_mem U h
        have hW := Finset.mem_Ioo.mp (UW ha)
        have has : a∈p.support := (Finset.mem_inter.mp ha).1
        have ua : u < a := by
          have h' : d < a.val := hW.1
          change d-1 < a.val
          omega
        have eq : p u=a := by
          rw [eqSweep]
          apply sweep_next _ hu has ua
          intro v hv hv'
          rcases range_class hn (r := r) (f := f) (s := s) rfl rfl rfl v with h|rfl|h|rfl
          · change (d-1) < v.val at hv'
            change v.val < d at h
            omega
          · exact (hf hv).elim
          · exact Finset.min'_le _ _ (Finset.mem_inter.mpr ⟨hv,h⟩)
          · exact hW.2.le
        rw [eq] at uedge
        exact uedge.elim (fun e => (ne_of_gt hW.1) e) (fun e => (ne_of_lt hW.2) e)
      · by_contra hs
        let a := U.max' h
        have ha := Finset.max'_mem U h
        have hW := Finset.mem_Ioo.mp (UW ha)
        have has : a∈p.support := (Finset.mem_inter.mp ha).1
        have eq : p a=r := by
          rw [eqSweep]
          refine sweep_last _ has hr ?_ (fun v _ => nonneg v (Finset.mem_univ _))
          intro v hv
          rcases range_class hn (r := r) (f := f) (s := s) rfl rfl rfl v with h|rfl|h|rfl
          · exact (h.trans hW.1).le
          · exact hW.1.le
          · exact Finset.le_max' _ _ (Finset.mem_inter.mpr ⟨hv,h⟩)
          · exact (hs hv).elim
        have he := moved p hp has
        have hne' : a≠p a := Ne.symm (Perm.mem_support.mp has)
        have l := arch_mid ((ltW a).mp (UW ha)) hne' he
        rw [eq] at l
        have ll : a.val < 0 := l
        omega
    have exactSupport (v : Fin n) :
        v∈p.support ↔ v∈Q ∨ (v=f ∧ f∈p.support) ∨ (v=s ∧ s∈p.support) ∨ v∈U := by
      constructor
      · intro h
        rcases range_class hn (r := r) (f := f) (s := s) rfl rfl rfl v with h|rfl|h|rfl
        · exact Or.inl (Finset.mem_Iio.mpr h)
        · exact Or.inr (Or.inl ⟨rfl,‹f∈p.support›⟩)
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_inter.mpr ⟨‹v∈p.support›,h⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl,‹s∈p.support›⟩))
      · rintro (hq|⟨rfl,hf⟩|⟨rfl,hs⟩|hu)
        · exact hQ hq
        · exact hf
        · exact hs
        · exact (Finset.mem_inter.mp hu).1
    by_cases hf : f∈p.support
    · by_cases hs : s∈p.support
      · have sp : p.support=A ∪ U := by
          ext i
          simp only [exactSupport i,Aopen,Finset.mem_union,hf,hs,and_true]
          simp only [or_assoc,or_left_comm,or_comm]
        have hnxt : f < p f ∧ ∀ j∈p.support, f < j → p f ≤ j := by
          have h := sweep_order p.support hf ⟨s,hs,fs⟩
          rwa [← eqSweep] at h
        have hp' : (p f).val≠0 := by have h : d < (p f).val := hnxt.1; omega
        have ha := arch_first hn (i := f) rfl hp' (moved p hp hf)
        have hc : minAllowed S z U := by
          rcases ha with h|h
          · have hU : p f∈U := Finset.mem_inter.mpr ⟨Perm.apply_mem_support.mpr hf,
              (ltW _).2 ⟨h.1,h.2.1⟩⟩
            exact Or.inr ⟨p f,hU,h.2.2,fun v hv =>
              hnxt.2 _ (Finset.mem_inter.mp hv).1 (Finset.mem_Ioo.mp (UW hv)).1⟩
          · refine Or.inl ⟨Finset.eq_empty_iff_forall_notMem.mpr ?_,h.2⟩
            intro v hv
            have hV := Finset.mem_Ioo.mp (UW hv)
            have he : (p f).val ≤ v.val := hnxt.2 _ (Finset.mem_inter.mp hv).1 hV.1
            have hv' : v.val < n-1 := hV.2
            omega
        left
        exact Finset.mem_image.mpr ⟨U,mem_chosen.mpr ⟨UW,hc⟩,by rw [← sp,← eqSweep]⟩
      · have eU : U=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h => hs (both h).2)
        have ep : p.support=insert f Q := by
          ext i
          simp only [exactSupport i,hf,hs,eU,Finset.notMem_empty,Finset.mem_insert,and_true,and_false,or_false]
          exact or_comm
        exact Or.inr (Or.inr ⟨fixedMark p hp sA hs,eqSweep.trans (congrArg sweep ep)⟩)
    · have hs := someMark.resolve_left hf
      have eU : U=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h => hf (both h).1)
      have ep : p.support=insert s Q := by
        ext i
        simp only [exactSupport i,hf,hs,eU,Finset.notMem_empty,Finset.mem_insert,and_true,and_false,or_false,false_or]
        exact or_comm
      exact Or.inr (Or.inl ⟨fixedMark p hp fA hf,eqSweep.trans (congrArg sweep ep)⟩)
  have hSet : matchings E X = ((F ∪ B) ∪ C) ∪ D := by
    ext p
    rw [mem_matches]
    have hB : p∈B ↔ (f,f)∈X ∧ p=justS := by by_cases e : (f,f)∈X <;> simp [B,e]
    have hC : p∈C ↔ (s,s)∈X ∧ p=justF := by by_cases e : (s,s)∈X <;> simp [C,e]
    have hD : p∈D ↔ X=T ∧ p=1 := by by_cases e : X=T <;> simp [D,e]
    simp only [Finset.mem_union,hB,hC,hD]
    constructor
    · intro h
      by_cases he : p=1
      · exact Or.inr ⟨idOK.mp (he ▸ h),he⟩
      · have hc := classify p h he
        rcases hc with h|h|h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
    · rintro (((hf|⟨hs,rfl⟩)|⟨hs,rfl⟩)|⟨ht,rfl⟩)
      · obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp hf
        exact fullOK U hu
      · exact sOK hs
      · exact fOK hs
      · exact idOK.mpr ht
  have disB : Disjoint F B := by
    apply Finset.disjoint_left.mpr
    intro p hp hB
    by_cases h : (f,f)∈X
    · have e : p=justS := by simpa [B,h] using hB
      have ex := (inF hp).1
      rw [e,suppS] at ex
      simpa [fQ,ne_of_lt fs] using ex
    · simp [B,h] at hB
  have disC : Disjoint (F ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro p hp hC
    by_cases h : (s,s)∈X
    · have e : p=justF := by simpa [C,h] using hC
      have no : s∉p.support := by rw [e,suppF]; simp [sQ,ne_of_gt fs]
      rcases Finset.mem_union.mp hp with hp|hp
      · exact no (inF hp).2
      · by_cases h' : (f,f)∈X
        · have e' : p=justS := by simpa [B,h'] using hp
          exact no (by rw [e',suppS]; simp)
        · simp [B,h'] at hp
    · simp [C,h] at hC
  have disD : Disjoint ((F ∪ B) ∪ C) D := by
    apply Finset.disjoint_left.mpr
    intro p hp hD
    by_cases h : X=T
    · have e : p=1 := by simpa [D,h] using hD
      have no (v : Fin n) : v∉p.support := by simp [e]
      rcases Finset.mem_union.mp hp with hp|hp
      · rcases Finset.mem_union.mp hp with hp|hp
        · exact no f (inF hp).1
        · by_cases h' : (f,f)∈X
          · have e' : p=justS := by simpa [B,h'] using hp
            exact no s (by rw [e',suppS]; simp)
          · simp [B,h'] at hp
      · by_cases h' : (s,s)∈X
        · have e' : p=justF := by simpa [C,h'] using hp
          exact no f (by rw [e',suppF]; simp)
        · simp [C,h'] at hp
    · simp [D,h] at hD
  rw [hSet,Finset.card_union_of_disjoint disD,Finset.card_union_of_disjoint disC,
    Finset.card_union_of_disjoint disB,fcnt]
  have cb : B.card = (if (f,f)∈X then 1 else 0) := by by_cases h : (f,f)∈X <;> simp [B,h]
  have cc : C.card = (if (s,s)∈X then 1 else 0) := by by_cases h : (s,s)∈X <;> simp [C,h]
  have cd : D.card = (if X=T then 1 else 0) := by by_cases h : X=T <;> simp [D,h]
  rw [cb,cc,cd]

end PEqualNP.Outside.L_lib_2351_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_2351 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n d baseCount : Nat), 0 < d →
  let V := Fin n
  (∃ (E T : Finset (V × V)) (firstMark secondMark : V × V),
    Disjoint E T ∧ T.card = d+2 ∧ firstMark ∈ T ∧ secondMark ∈ T ∧ firstMark ≠ secondMark ∧
    ∀ X : Finset (V × V), X ⊆ T →
      ((Finset.univ : Finset (Equiv.Perm V)).filter
        (fun σ => ∀ i, (i, σ i) ∈ E ∪ X)).card =
      baseCount + (if firstMark ∈ X then 1 else 0) + (if secondMark ∈ X then 1 else 0) +
        (if X = T then 1 else 0)) ↔
  d+2 ≤ n ∧ baseCount ≤ 2^(n-(d+2)) := by
  classical
  dsimp only
  intro n d b hd
  let V := Fin n × Fin n
  let M := Equiv.Perm (Fin n)
  have bridge (E X : Finset V) (f s : V) (T : Finset V)
      (de : DecidableEq V) (ft : Fintype M)
      (dp : DecidablePred (fun σ : M => ∀ i : Fin n,
        (i,σ i)∈ @max _ (@Finset.instMax V de) E X))
      (df df' : Decidable (f∈X)) (ds ds' : Decidable (s∈X)) (dt dt' : Decidable (X=T)) :
      ((@Finset.filter M
        (fun σ : M => ∀ i : Fin n, (i,σ i)∈ @max _ (@Finset.instMax V de) E X) dp (@Finset.univ M ft)).card =
        b + @ite Nat (f∈X) df 1 0 + @ite Nat (s∈X) ds 1 0 + @ite Nat (X=T) dt 1 0) ↔
      (PEqualNP.Outside.L_lib_2351_aux.matchings E X).card =
        b + @ite Nat (f∈X) df' 1 0 + @ite Nat (s∈X) ds' 1 0 + @ite Nat (X=T) dt' 1 0 := by
    have u : @max _ (@Finset.instMax V de) E X =
        @max _ (@Finset.instMax V (fun x y => instDecidableEqProd x y)) E X :=
      congrArg (fun d : DecidableEq V => @max _ (@Finset.instMax V d) E X) (Subsingleton.elim _ _)
    have h :
        @Finset.filter M _ dp (@Finset.univ M ft) = PEqualNP.Outside.L_lib_2351_aux.matchings E X := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro hp
        apply (PEqualNP.Outside.L_lib_2351_aux.mem_matches (E := E) (X := X) (p := p)).mpr
        intro i
        have e := congrArg (fun S : Finset V => (i,p i)∈S) u
        exact Eq.mp e (hp i)
      · intro hp i
        have e := congrArg (fun S : Finset V => (i,p i)∈S) u
        exact Eq.mpr e
          ((PEqualNP.Outside.L_lib_2351_aux.mem_matches (E := E) (X := X) (p := p)).mp hp i)
    have a (p : Prop) (x y : Decidable p) : @ite Nat p x 1 0 = @ite Nat p y 1 0 :=
      congrArg (fun d => @ite Nat p d 1 0) (Subsingleton.elim _ _)
    rw [h, a _ df df',a _ ds ds', a _ dt dt']
  constructor
  · rintro ⟨E,T,f,s,hE,hT,hf,hs,hn,h⟩
    have h' : PEqualNP.Outside.L_lib_2351_aux.baseline E T f s b := by
      intro X hX
      exact (bridge E X f s T _ _ _ _ _ _ _ _ _).mp (h X hX)
    simpa only [Fintype.card_fin] using
      PEqualNP.Outside.L_lib_2351_aux.upper E T f s d b hd hE hT hf hs hn h'
  · rintro ⟨hn,hb⟩
    obtain ⟨E,T,f,s,hE,hT,hf,hs,hne,h⟩ := PEqualNP.Outside.L_lib_2351_aux.lower n d b hd hn hb
    refine ⟨E,T,f,s,hE,hT,hf,hs,hne,?_⟩
    intro X hX
    exact (bridge E X f s T _ _ _ _ _ _ _ _ _).mpr (h X hX)
