import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2232_aux

open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V]

def Match (B : Finset (V × V)) (σ : Equiv.Perm V) : Prop :=
  ∀ v, (v, σ v) ∈ B

noncomputable def matchset (B : Finset (V × V)) : Finset (Equiv.Perm V) := by
  classical
  exact univ.filter (Match B)

lemma mem_matches {B : Finset (V × V)} {σ : Equiv.Perm V} :
    σ ∈ matchset B ↔ Match B σ := by simp [matchset]

def Edge (E : Finset (V × V)) (x y : V) : Prop := (x, y) ∈ E ∧ x ≠ y

def Avoid (E : Finset (V × V)) (s x y : V) : Prop := Edge E x y ∧ x ≠ s ∧ y ≠ s

def Reach (E : Finset (V × V)) (s x y : V) : Prop :=
  x ≠ s ∧ y ≠ s ∧ ReflTransGen (Avoid E s) x y

lemma reach_trans {E : Finset (V × V)} {s x y z : V} (h : Reach E s x y)
    (h' : Reach E s y z) : Reach E s x z := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

lemma chain_perm {R : V → V → Prop} {l : List V} (hl : l ≠ []) (nd : l.Nodup)
    (hc : l.IsChain R) (he : R (l.getLast hl) (l.head hl)) (a : V) (ha : a ∈ l) :
    R a (l.formPerm a) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  by_cases hh : i + 1 < l.length
  · rw [List.formPerm_apply_lt_getElem l nd i hh]
    exact List.isChain_iff_getElem.mp hc i hh
  · have hi' : i + 1 = l.length := by omega
    rw [List.formPerm_apply_getElem l nd i hi, hi']
    simpa [List.getLast_eq_getElem, List.head_eq_getElem, Nat.mod_self,
      show i = l.length - 1 by omega] using he

lemma form_last {l : List V} (hl : l ≠ []) : l.formPerm (l.getLast hl) = l.head hl := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons a l => exact List.formPerm_apply_getLast a l

lemma chain_avoids {E : Finset (V × V)} {s : V} {l : List V}
    (hc : l.IsChain (Edge E)) (h : s ∉ l) : l.IsChain (Avoid E s) := by
  apply hc.imp_of_mem_imp
  intro x y hx hy he
  exact ⟨he, fun e => h (e ▸ hx), fun e => h (e ▸ hy)⟩

lemma reach_chain {E : Finset (V × V)} {s : V} {l : List V}
    (hc : l.IsChain (Edge E)) (h : s ∉ l) (hl : l ≠ []) :
    Reach E s (l.head hl) (l.getLast hl) :=
  ⟨fun he => h (he ▸ List.head_mem hl), fun he => h (he ▸ List.getLast_mem hl),
    List.relationReflTransGen_of_exists_isChain l (chain_avoids hc h) hl⟩

lemma head_reach {E : Finset (V × V)} {s : V} {l : List V} {a : V}
    (hc : l.IsChain (Edge E)) (hs : s ∉ l) (hl : l ≠ []) (ha : a ∈ l) :
    Reach E s (l.head hl) a := by
  refine ⟨fun he => hs (he ▸ List.head_mem hl), fun he => hs (he ▸ ha), ?_⟩
  exact (chain_avoids hc hs).induction _ l
    (fun _ _ he hp => ReflTransGen.tail hp he) (fun _ => ReflTransGen.refl) a ha

lemma last_reach {E : Finset (V × V)} {s : V} {l : List V} {a : V}
    (hc : l.IsChain (Edge E)) (hs : s ∉ l) (hl : l ≠ []) (ha : a ∈ l) :
    Reach E s a (l.getLast hl) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  have hh : (l₁ ++ a :: l₂).getLast hl = (a :: l₂).getLast (by simp) := by
    exact List.getLast_append_of_right_ne_nil _ _ (List.cons_ne_nil _ _)
  rw [hh]
  exact reach_chain (List.isChain_append.mp hc).2.1 (by
    intro hh
    exact hs (List.mem_append_right _ hh)) (by simp)

lemma no_third {B : Finset (V × V)} (hc : (matchset B).card ≤ 2)
    {p q r : Equiv.Perm V} (hp : Match B p) (hq : Match B q) (hr : Match B r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : False := by
  have h : ({p,q,r} : Finset (Equiv.Perm V)) ⊆ matchset B := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    all_goals apply mem_matches.mpr; assumption
  have hh := card_le_card h
  simp [hpq, hpr, hqr] at hh
  omega

lemma edge_chain_nodup {E : Finset (V × V)} {s : V}
    (diag : ∀ v, (v, v) ∈ E ∪ {(s,s)})
    (unique : ∀ p, Match (E ∪ {(s,s)}) p → p = 1)
    (l : List V) (hc : l.IsChain (Edge E)) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have htail := ih hc.tail
    rw [List.nodup_cons]
    refine ⟨?_, htail⟩
    intro ha
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
    let pre := a :: u
    have hp : pre ≠ [] := by simp [pre]
    have ha' : a ∉ u := by
      have hd := List.nodup_append.mp htail
      exact fun h => hd.2.2 a h a (by simp) rfl
    have nd : pre.Nodup := List.nodup_cons.mpr ⟨ha', (List.nodup_append.mp htail).1⟩
    have hh : (pre ++ a :: v).IsChain (Edge E) := hc
    have hpre : pre.IsChain (Edge E) := (List.isChain_append.mp hh).1
    have close : Edge E (pre.getLast hp) a :=
      (List.isChain_append.mp hh).2.2 _ (by simp [List.getLast?_eq_some_getLast hp]) _ (by simp)
    have hclose : Edge E (pre.getLast hp) (pre.head hp) := close
    have hm : Match (E ∪ {(s,s)}) pre.formPerm := by
      intro x
      by_cases hx : x ∈ pre
      · exact mem_union_left _ (chain_perm hp nd hpre hclose x hx).1
      · simpa [List.formPerm_apply_of_notMem hx] using diag x
    have end_edge := chain_perm hp nd hpre hclose (pre.getLast hp) (List.getLast_mem hp)
    rw [unique _ hm] at end_edge
    exact end_edge.2 rfl

lemma path_from_single {E : Finset (V × V)} {e : V × V} {p : Equiv.Perm V}
    (hp : Match (E ∪ {e}) p) (he : p e.1 = e.2) :
    ReflTransGen (Edge E) e.2 e.1 := by
  classical
  by_contra hn
  let U := univ.filter (fun v => ReflTransGen (Edge E) e.2 v)
  have memU {v : V} : v ∈ U ↔ ReflTransGen (Edge E) e.2 v := by simp [U]
  have hsub : U.image p ⊆ U := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    by_cases hh : p i = i
    · simpa [hh]
    apply memU.mpr
    have hip : (i, p i) ∈ E := by
      rcases mem_union.mp (hp i) with h | h
      · exact h
      · have h' := congrArg Prod.fst (mem_singleton.mp h)
        exact False.elim (hn (h' ▸ memU.mp hi))
    exact (memU.mp hi).tail ⟨hip, Ne.symm hh⟩
  have hh := eq_of_subset_of_card_le hsub (by simp [card_image_of_injective _ p.injective] :
    U.card ≤ (U.image p).card)
  have he' : e.2 ∈ U.image p := by rw [hh]; exact memU.mpr ReflTransGen.refl
  obtain ⟨i, hi, hi'⟩ := mem_image.mp he'
  have hie : i = e.1 := p.injective (hi'.trans he.symm)
  exact hn (hie ▸ memU.mp hi)

lemma board {E T : Finset (V × V)} (s : V) (hd : Disjoint E T) (hs : (s,s) ∈ T)
    (diag : ∀ i, i ≠ s → (i,i) ∈ E)
    (test : ∀ X : Finset (V × V), X ⊆ T → X.card ≤ 2 → (matchset (E ∪ X)).card = X.card)
    (X : Finset (V × V)) (hX : X ⊆ T) :
    (matchset (E ∪ X)).card = X.card := by
  classical
  have hdiag (x : V) : (x,x) ∈ E ∪ {(s,s)} := by
    rcases eq_or_ne x s with rfl | h
    · simp
    · exact mem_union_left _ (diag x h)
  have disj {e : V × V} (he : e ∈ T) : e ∉ E := fun h => disjoint_left.mp hd h he
  have zero : matchset E = ∅ := card_eq_zero.mp (by simpa using test ∅ (empty_subset _) (by simp))
  have noBase {p : Equiv.Perm V} (hp : Match E p) : False := by
    have := mem_matches.mpr hp
    simpa [zero] using this
  have unique {e : V × V} (he : e ∈ T) :
      ∃! p : Equiv.Perm V, Match (E ∪ {e}) p := by
    have hh := test {e} (singleton_subset_iff.mpr he) (by simp)
    simpa [mem_matches] using (card_eq_one_iff_existsUnique.mp (hh.trans (by simp)))
  have sid : Match (E ∪ {(s,s)}) (1 : Equiv.Perm V) := fun x => hdiag x
  have s_unique : ∀ p, Match (E ∪ {(s,s)}) p → p = 1 := by
    obtain ⟨p, _, hp⟩ := unique hs
    exact fun q hq => (hp q hq).trans (hp 1 sid).symm
  have use {e : V × V} {p : Equiv.Perm V} (hp : Match (E ∪ {e}) p) :
      p e.1 = e.2 := by
    by_contra h
    apply noBase
    intro i
    rcases mem_union.mp (hp i) with hE | hT
    · exact hE
    · have ht := mem_singleton.mp hT
      have h₁ : i = e.1 := congrArg Prod.fst ht
      have h₂ : p i = e.2 := congrArg Prod.snd ht
      exact False.elim (h (h₁ ▸ h₂))
  let μ (e : V × V) (he : e ∈ T) : Equiv.Perm V := Classical.choose (unique he)
  have μfit (e : V × V) (he : e ∈ T) : Match (E ∪ {e}) (μ e he) :=
    (Classical.choose_spec (unique he)).1
  have μuniq (e : V × V) (he : e ∈ T) (p : Equiv.Perm V) (hp : Match (E ∪ {e}) p) :
      p = μ e he := (Classical.choose_spec (unique he)).2 p hp
  have compare {e f : V × V} (he : e ∈ T) (hf : f ∈ T) (hn : e ≠ f) :
      μ e he ≠ μ f hf := by
    intro heq
    rcases mem_union.mp (μfit f hf e.1) with h | h
    · exact disj he (by rwa [← heq, use (μfit e he)] at h)
    · exact hn (by rwa [← heq, use (μfit e he), mem_singleton, Prod.eta] at h)
  have two {e f : V × V} (he : e ∈ T) (hf : f ∈ T) (hn : e ≠ f) {p : Equiv.Perm V}
      (hp : Match (E ∪ {e,f}) p) (hpe : p e.1 = e.2) (hpf : p f.1 = f.2) : False := by
    have sub : ({e,f} : Finset (V × V)) ⊆ T := by simp [insert_subset_iff, he, hf]
    have mem_mono {a : V × V} {q : Equiv.Perm V} (hq : Match (E ∪ {a}) q)
        (ha : a = e ∨ a = f) : Match (E ∪ {e,f}) q := by
      intro i
      rcases mem_union.mp (hq i) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (by simpa [mem_singleton.mp h] using ha)
    have diff {a b : V × V} {r : Equiv.Perm V}
        (h : a ∈ T) (hne : a ≠ b) (hr : Match (E ∪ {b}) r) (hr' : r a.1 = a.2) :
        False := by
      have hh := hr a.1
      rw [hr', Prod.eta, mem_union, mem_singleton] at hh
      exact hh.elim (disj h) hne
    have hc : (matchset (E ∪ {e,f})).card ≤ 2 := by rw [test _ sub (by simp [hn])]; simp [hn]
    exact no_third hc (mem_mono (μfit e he) (Or.inl rfl))
      (mem_mono (μfit f hf) (Or.inr rfl)) hp (compare he hf hn)
      (fun eq => diff hf hn.symm (μfit e he) (eq.symm ▸ hpf))
      (fun eq => diff he hn (μfit f hf) (eq.symm ▸ hpe))
  have nd (l : List V) (hc : l.IsChain (Edge E)) : l.Nodup :=
    edge_chain_nodup hdiag s_unique l hc
  have noSelf {e : V × V} (he : e ∈ T) (h : Reach E s e.2 e.1) : False := by
    have hn : e ≠ (s,s) := fun hh => h.1 (congrArg Prod.snd hh)
    obtain ⟨l, hl, hc, hh, ht⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen h.2.2
    have hc' : l.IsChain (Edge E) := hc.imp (fun _ _ h => h.1)
    have hns : s ∉ l := by
      intro hm
      exact (hc.induction (fun z => z ≠ s) l (fun _ _ hr _ => hr.2.2)
        (fun _ => hh ▸ h.1) s hm) rfl
    let R := fun a b => (a,b) ∈ E ∪ {e,(s,s)}
    have chl : l.IsChain R := hc'.imp (fun _ _ h => mem_union_left _ h.1)
    have close : R (l.getLast hl) (l.head hl) := by
      simp [R, hh, ht]
    have hfit : Match (E ∪ {e,(s,s)}) l.formPerm := by
      intro i
      by_cases h : i ∈ l
      · exact chain_perm hl (nd l hc') chl close i h
      · rw [List.formPerm_apply_of_notMem h]
        rcases eq_or_ne i s with rfl | hi
        · simp
        · exact mem_union_left _ (diag i hi)
    have hlast : l.formPerm e.1 = e.2 := by simpa [ht, hh] using form_last hl
    have hfix : l.formPerm s = s := List.formPerm_apply_of_notMem hns
    exact two he hs hn hfit hlast hfix
  have via {e : V × V} (he : e ∈ T) :
      ∃ l : List V, ∃ hl : l ≠ [], l.IsChain (Edge E) ∧ l.head hl = e.2 ∧
        l.getLast hl = e.1 ∧ s ∈ l := by
    obtain ⟨l, hl, hc, hh, ht⟩ :=
      List.exists_isChain_ne_nil_of_relationReflTransGen (path_from_single (μfit e he) (use (μfit e he)))
    refine ⟨l, hl, hc, hh, ht, ?_⟩
    by_contra h
    have hr := reach_chain hc h hl
    rw [hh, ht] at hr
    exact noSelf he hr
  have noCross {e f : V × V} (he : e ∈ T) (hf : f ∈ T) (h : Reach E s e.2 f.1) : False := by
    by_cases eq : e = f
    · subst f
      exact noSelf he h
    obtain ⟨P, hP, hcP, hhP, htP⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen h.2.2
    have hcP' : P.IsChain (Edge E) := hcP.imp (fun _ _ h => h.1)
    have hns : s ∉ P := by
      intro hm
      exact (hcP.induction (fun z => z ≠ s) P (fun _ _ hr _ => hr.2.2)
        (fun _ => hhP ▸ h.1) s hm) rfl
    obtain ⟨Q, hQ, hcQ, hhQ, htQ, hsQ⟩ :
        ∃ L : List V, ∃ hL : L ≠ [], L.IsChain (Edge E) ∧
          L.head hL = f.2 ∧ L.getLast hL = e.1 ∧ s ∈ L := by
      obtain ⟨A, hA, hcA, hhA, _, hsA⟩ := via hf
      obtain ⟨B, hB, hcB, _, htB, hsB⟩ := via he
      obtain ⟨U, U', rfl⟩ := List.append_of_mem hsA
      obtain ⟨W', W, rfl⟩ := List.append_of_mem hsB
      let L := (U ++ [s]) ++ W
      have hsL : s ∈ L := by simp [L]
      have hL : L ≠ [] := List.ne_nil_of_mem hsL
      have hA' : (U ++ [s]).IsChain (Edge E) :=
        (List.isChain_append.mp (by simpa only [List.append_assoc, List.singleton_append] using hcA :
          (((U ++ [s]) ++ U').IsChain (Edge E)))).1
      have hB' : ([s] ++ W).IsChain (Edge E) := (List.isChain_append.mp hcB).2.1
      refine ⟨L, hL, hA'.append_overlap hB' (List.cons_ne_nil _ _), ?_, ?_, hsL⟩
      · by_cases hu : U = []
        · simpa [L, hu] using hhA
        · simpa [L, List.append_assoc, List.head_append_of_ne_nil hu] using hhA
      · by_cases hw : W = []
        · simpa [L, hw, List.getLast_append_of_right_ne_nil _ [s] (List.cons_ne_nil _ _)] using htB
        · simpa [L, List.getLast_append_of_right_ne_nil _ _ hw,
            List.getLast_append_of_right_ne_nil W' (s :: W) (List.cons_ne_nil _ _),
            List.getLast_cons hw] using htB
    have disPQ : P.Disjoint Q := by
      intro y hyP hyQ
      obtain ⟨U, W, rfl⟩ := List.append_of_mem hsQ
      have hdQ := List.nodup_append.mp (nd _ hcQ)
      have hnU : s ∉ U := fun h => hdQ.2.2 s h s (by simp) rfl
      have hnW : s ∉ W := (List.nodup_cons.mp hdQ.2.1).1
      rcases List.mem_append.mp hyQ with hu | hw
      · have hneU : U ≠ [] := List.ne_nil_of_mem hu
        have hhead : U.head hneU = f.2 := by simpa [List.head_append_of_ne_nil hneU] using hhQ
        have hr₁ := head_reach (List.isChain_append.mp hcQ).1 hnU hneU hu
        have hr₂ := last_reach hcP' hns hP hyP
        rw [hhead] at hr₁
        rw [htP] at hr₂
        exact noSelf hf (reach_trans hr₁ hr₂)
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact hns hyP
        · have hneW : W ≠ [] := List.ne_nil_of_mem hw
          have hlast : W.getLast hneW = e.1 := by
            simpa [List.getLast_append_of_right_ne_nil _ (s :: W) (List.cons_ne_nil _ _),
              List.getLast_cons hneW] using htQ
          have hr₁ := head_reach hcP' hns hP hyP
          have hcW : W.IsChain (Edge E) := (List.isChain_append.mp hcQ).2.1.tail
          have hr₂ := last_reach hcW hnW hneW hw
          rw [hhP] at hr₁
          rw [hlast] at hr₂
          exact noSelf he (reach_trans hr₁ hr₂)
    let L := P ++ Q
    have hL : L ≠ [] := by simp [L, hP, hQ]
    have nL : L.Nodup := List.nodup_append.mpr
      ⟨nd P hcP', nd Q hcQ, fun a ha b hb e => disPQ ha (e.symm ▸ hb)⟩
    let R := fun a b => (a,b) ∈ E ∪ {e,f}
    have hcL : L.IsChain R := by
      refine (hcP'.imp (fun _ _ h => mem_union_left _ h.1)).append
        (hcQ.imp (fun _ _ h => mem_union_left _ h.1)) ?_
      intro a ha b hb
      have ha' : a = f.1 := by simpa [List.getLast?_eq_some_getLast hP, htP, eq_comm] using ha
      have hb' : b = f.2 := by simpa [List.head?_eq_head hQ, hhQ, eq_comm] using hb
      simp [R, ha', hb']
    have hhL : L.head hL = e.2 := by simpa [L, List.head_append_of_ne_nil hP] using hhP
    have htL : L.getLast hL = e.1 := by simpa [L, List.getLast_append_of_right_ne_nil P Q hQ] using htQ
    have close : R (L.getLast hL) (L.head hL) := by simp [R, hhL, htL]
    have hsL : s ∈ L := List.mem_append_right _ hsQ
    have hp : Match (E ∪ {e,f}) L.formPerm := by
      intro i
      by_cases hi : i ∈ L
      · exact chain_perm hL nL hcL close i hi
      · rw [List.formPerm_apply_of_notMem hi]
        exact mem_union_left _ (diag i (fun e => hi (e.symm ▸ hsL)))
    have hpe : L.formPerm e.1 = e.2 := by simpa [htL, hhL] using form_last hL
    have hpf : L.formPerm f.1 = f.2 := by
      have hPpos := List.length_pos_iff.mpr hP
      have hQpos := List.length_pos_iff.mpr hQ
      have hlen : L.length = P.length + Q.length := List.length_append
      have hidx : P.length - 1 + 1 < L.length := by omega
      have left : L[P.length - 1]'(by omega) = f.1 := by
        change (P ++ Q)[P.length - 1] = f.1
        rw [List.getElem_append_left (by omega : P.length - 1 < P.length)]
        simpa [List.getLast_eq_getElem] using htP
      have right : L[P.length]'(by omega) = f.2 := by
        change (P ++ Q)[P.length] = f.2
        rw [List.getElem_append_right le_rfl]
        simpa [List.head_eq_getElem] using hhQ
      have hright : L[P.length - 1 + 1]'hidx = f.2 := by
        simpa only [Nat.sub_add_cancel hPpos] using right
      rw [← left, ← hright]
      exact List.formPerm_apply_lt_getElem L nL _ hidx
    exact two he hf eq hp hpe hpf
  let U := univ.filter (fun v => ∃ e ∈ T, Reach E s e.2 v)
  have memU {v : V} : v ∈ U ↔ ∃ e ∈ T, Reach E s e.2 v := by simp [U]
  have htail {e : V × V} (he : e ∈ T) : e.1 ∉ U := fun hh => by
    obtain ⟨f, hf, h⟩ := memU.mp hh
    exact noCross hf he h
  have hhead {e : V × V} (he : e ∈ T) : e.2 ∈ insert s U := by
    rcases eq_or_ne e.2 s with h | h
    · simp [h]
    · exact mem_insert_of_mem (memU.mpr ⟨e, he, h, h, ReflTransGen.refl⟩)
  have atMost {p : Equiv.Perm V} (hp : Match (E ∪ X) p)
      {e f : V × V} (he : e ∈ X) (hf : f ∈ X) (hpe : p e.1 = e.2) (hpf : p f.1 = f.2) : e = f := by
    by_contra hn
    have he' := hX he
    have hf' := hX hf
    have dif : e.1 ≠ f.1 := fun h => hn (Prod.ext h (by rw [← hpe, ← hpf, h]))
    have hin : ((insert e.1 (insert f.1 U)).image p) ⊆ insert s U := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      simp only [mem_insert] at hi
      rcases hi with rfl | rfl | hi
      · rw [hpe]; exact hhead he'
      · rw [hpf]; exact hhead hf'
      by_cases ph : p i = s
      · simp [ph]
      by_cases ph' : p i = i
      · simp [ph', hi]
      obtain ⟨g, hg, hr⟩ := memU.mp hi
      rcases mem_union.mp (hp i) with hb | hb
      · exact mem_insert_of_mem (memU.mpr
          ⟨g, hg, hr.1, ph, hr.2.2.tail ⟨⟨hb, Ne.symm ph'⟩, hr.2.1, ph⟩⟩)
      · exact False.elim (htail (hX hb) hi)
    have hh := card_le_card hin
    rw [card_image_of_injective _ p.injective, card_insert_of_notMem, card_insert_of_notMem (htail hf')] at hh
    · have h := card_insert_le s U
      omega
    · simpa [dif] using htail he'
  let inject : X → Equiv.Perm V := fun e => μ e (hX e.2)
  have hinj : Function.Injective inject := fun e f h => Subtype.ext (by
    by_contra hn
    exact compare (hX e.2) (hX f.2) hn h)
  have all : matchset (E ∪ X) = univ.image inject := by
    ext p
    rw [mem_matches, mem_image]
    constructor
    · intro hp
      have hex : ∃ e ∈ X, p e.1 = e.2 := by
        by_contra! h
        apply noBase
        intro i
        rcases mem_union.mp (hp i) with h | h'
        · exact h
        · exact False.elim (h (i,p i) h' rfl)
      obtain ⟨e, he, hpe⟩ := hex
      have hfit : Match (E ∪ {e}) p := by
        intro i
        rcases mem_union.mp (hp i) with h | h
        · exact mem_union_left _ h
        · have eq := atMost hp h he rfl hpe
          exact mem_union_right _ (mem_singleton.mpr eq)
      exact ⟨⟨e,he⟩, mem_univ _, (μuniq e (hX he) p hfit).symm⟩
    · rintro ⟨e, _, rfl⟩ i
      rcases mem_union.mp (μfit e (hX e.2) i) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ ((mem_singleton.mp h).symm ▸ e.2)
  rw [all, card_image_of_injective _ hinj]
  simp

end PEqualNP.Outside.L_lib_2232_aux

theorem PEqualNP.Outside.L_lib_2232 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : ℕ) (s : Fin n) (E T : Finset (Fin n × Fin n)),
  Disjoint E T → (s, s) ∈ T → (∀ i : Fin n, i ≠ s → (i, i) ∈ E) →
  let count := fun X : Finset (Fin n × Fin n) =>
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ => ∀ i : Fin n, (i, σ i) ∈ E ∪ X)).card
  (∀ X : Finset (Fin n × Fin n), X ⊆ T → X.card ≤ 2 → count X = X.card) →
  ∀ X : Finset (Fin n × Fin n), X ⊆ T → count X = X.card := by
  intro n s E T hd hs diag count test X hX
  have htest (Y : Finset (Fin n × Fin n)) (hY : Y ⊆ T) (hcard : Y.card ≤ 2) :
      (PEqualNP.Outside.L_lib_2232_aux.matchset (E ∪ Y)).card = Y.card := by
    have h := test Y hY hcard
    dsimp [count] at h
    unfold PEqualNP.Outside.L_lib_2232_aux.matchset PEqualNP.Outside.L_lib_2232_aux.Match
    convert! h
  have h := PEqualNP.Outside.L_lib_2232_aux.board s hd hs diag htest X hX
  dsimp [count]
  unfold PEqualNP.Outside.L_lib_2232_aux.matchset PEqualNP.Outside.L_lib_2232_aux.Match at h
  convert! h
