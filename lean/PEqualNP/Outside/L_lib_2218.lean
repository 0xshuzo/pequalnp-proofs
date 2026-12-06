import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2218_aux

private abbrev Board (a b : ℕ) := Finset (Fin a × Fin b)
private abbrev Site (a b : ℕ) := Fin a ⊕ Fin b
private abbrev Mask (a b : ℕ) := Finset (Site a b)
private abbrev Reply (a b : ℕ) := Option (Mask a b × Mask a b)

private noncomputable def ans {a b : ℕ} (G : Board a b) (u : Site a b → Option Bool) : Reply a b :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let fam := (Finset.univ : Finset (Mask a b)).filter (fun W =>
    (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
    ∀ i j, (i,j) ∈ G → Sum.inl i ∈ W → Sum.inr j ∈ W)
  if fam.Nonempty then some (
    Finset.univ.filter (fun v => ∀ W ∈ fam, v ∈ W),
    Finset.univ.filter (fun v => ∃ W ∈ fam, v ∈ W))
  else none

private noncomputable def pin {a b : ℕ} (s : Finset (Fin a)) : Site a b → Option Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Sum.elim (fun i => if i ∈ s then some true else none) (fun _ => none)

private noncomputable def forced {a b : ℕ} (G : Board a b) (s : Finset (Fin a)) : Mask a b := by
  classical
  exact Finset.univ.filter (Sum.elim (fun i => i ∈ s) (fun j => ∃ i ∈ s, (i,j) ∈ G))

private lemma ans_spec {a b : ℕ} (G : Board a b) (s : Finset (Fin a)) :
    ans G (pin s) = some (forced G s,Finset.univ) := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let test (W : Mask a b) :=
    (∀ v, pin s v = none ∨ pin s v = some (decide (v ∈ W))) ∧
      ∀ i j, (i,j) ∈ G → Sum.inl i ∈ W → Sum.inr j ∈ W
  let fam : Finset (Mask a b) := Finset.univ.filter test
  have inFam (W : Mask a b) : W ∈ fam ↔ test W := by simp [fam]
  have hA : forced G s ∈ fam := (inFam _).2 (by
    constructor
    · intro v
      cases v with
      | inl i => by_cases hi : i ∈ s <;> simp [pin,forced,hi]
      | inr j => simp [pin]
    · intro i j hij hi
      exact (by
        have he : i ∈ s := by simpa [forced] using hi
        simpa [forced] using (show ∃ u ∈ s, (u,j) ∈ G from ⟨i,he,hij⟩)))
  have hU : Finset.univ ∈ fam := (inFam _).2 (by
    constructor
    · intro v
      cases v with
      | inl i => by_cases hi : i ∈ s <;> simp [pin,hi]
      | inr j => simp [pin]
    · simp)
  have hsub (W : Mask a b) (hW : W ∈ fam) : forced G s ⊆ W := by
    obtain ⟨hp,hG⟩ := (inFam W).1 hW
    have hl (i : Fin a) (hi : i ∈ s) : Sum.inl i ∈ W := by
      simpa [pin,hi] using hp (Sum.inl i)
    intro v hv
    cases v with
    | inl i => exact hl i (by simpa [forced] using hv)
    | inr j =>
      obtain ⟨i,hi,hij⟩ : ∃ i ∈ s, (i,j) ∈ G := by simpa [forced] using hv
      exact hG i j hij (hl i hi)
  have hL : Finset.univ.filter (fun v => ∀ W ∈ fam, v ∈ W) = forced G s := by
    ext v
    have hm : (∀ W ∈ fam, v ∈ W) ↔ v ∈ forced G s :=
      ⟨fun h => h _ hA,fun h W hW => hsub W hW h⟩
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hm
  have hR : (Finset.univ : Mask a b).filter (fun v => ∃ W ∈ fam, v ∈ W) = Finset.univ := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact ⟨Finset.univ,hU,Finset.mem_univ _⟩
  change (if fam.Nonempty then some
    (Finset.univ.filter (fun v => ∀ W ∈ fam, v ∈ W),
      Finset.univ.filter (fun v => ∃ W ∈ fam, v ∈ W)) else none) = _
  rw [if_pos ⟨_,hU⟩,hL,hR]

private lemma equal_reply {a b : ℕ} (G H : Board a b) (s : Finset (Fin a)) :
    ans G (pin s) = ans H (pin s) ↔
      ∀ j, (∃ i ∈ s, (i,j) ∈ G) ↔ (∃ i ∈ s, (i,j) ∈ H) := by
  simp only [ans_spec,Option.some.injEq,Prod.mk.injEq,and_true]
  constructor
  · intro h j
    have hh := congrArg (fun F : Mask a b => Sum.inr j ∈ F) h
    simpa [forced] using hh
  · intro h
    ext v
    cases v with
    | inl i => simp [forced]
    | inr j => simpa [forced] using h j

private noncomputable def dist {n : ℕ} {Y : Type} (f g : Fin n → Y) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i => f i ≠ g i)

private lemma mem_dist {n : ℕ} {Y : Type} (f g : Fin n → Y) (i : Fin n) :
    i ∈ dist f g ↔ f i ≠ g i := by simp [dist]

private noncomputable def lost {n : ℕ} {Y : Type} (y : Fin n → Option Y) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun i => (y i).isNone)

private noncomputable def wrong {n : ℕ} {Y : Type} (f : Fin n → Y) (y : Fin n → Option Y) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun i => (y i).isSome ∧ y i ≠ some (f i))

private lemma ecc {n : ℕ} {X Y : Type} (s : Finset X) (c : X → Fin n → Y) (e z : ℕ)
    (x₀ : X) :
    (∃ g : (Fin n → Option Y) → X, ∀ x ∈ s, ∀ y, (lost y).card ≤ z →
      (wrong (c x) y).card ≤ e → g y = x) ↔
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*e+z < (dist (c x) (c y)).card := by
  classical
  constructor
  · rintro ⟨g,hg⟩ x hx y hy hne
    by_contra! hd
    let D := dist (c x) (c y)
    obtain ⟨Z,hZD,hZ⟩ := Finset.exists_subset_card_eq (s := D) (Nat.min_le_right z D.card)
    let A := D \ Z
    have hA : A.card + Z.card = D.card := Finset.card_sdiff_add_card_eq_card hZD
    obtain ⟨B,hBA,hB⟩ := Finset.exists_subset_card_eq (s := A) (Nat.min_le_right e A.card)
    have hC : (A\B).card + B.card = A.card := Finset.card_sdiff_add_card_eq_card hBA
    let t (i : Fin n) := if i ∈ Z then none else if i ∈ B then some (c y i) else some (c x i)
    have hT : lost t = Z := by
      ext i
      by_cases hz : i ∈ Z <;> by_cases hb : i ∈ B <;> simp [lost,t,hz,hb]
    have htz : (lost t).card ≤ z := by rw [hT,hZ]; exact Nat.min_le_left _ _
    have hxE : wrong (c x) t ⊆ B := by
      intro i hi
      by_contra hb
      by_cases hz : i ∈ Z <;> simp [wrong,t,hz,hb] at hi
    have hyE : wrong (c y) t ⊆ A\B := by
      intro i hi
      by_cases hz : i ∈ Z
      · simp [wrong,t,hz] at hi
      · by_cases hb : i ∈ B
        · simp [wrong,t,hz,hb] at hi
        · have he : c x i ≠ c y i := by simpa [wrong,t,hz,hb] using hi
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨by simp [D,dist,he],hz⟩,hb⟩
    have hx' := Finset.card_le_card hxE
    have hy' := Finset.card_le_card hyE
    change D.card ≤ 2*e+z at hd
    exact hne ((hg x hx t htz (by omega)).symm.trans (hg y hy t htz (by omega)))
  · intro h
    let ok (t : Fin n → Option Y) (x : X) := x ∈ s ∧ (lost t).card ≤ z ∧ (wrong (c x) t).card ≤ e
    let g (t : Fin n → Option Y) := if ex : ∃ x, ok t x then Classical.choose ex else x₀
    refine ⟨g,?_⟩
    intro x hx t hz he
    have H : ∃ y, ok t y := ⟨x,hx,hz,he⟩
    have hy := Classical.choose_spec H
    simp only [g,dif_pos H]
    let y := Classical.choose H
    change y = x
    by_contra hne
    have hdist := h y hy.1 x hx hne
    have hs : dist (c y) (c x) ⊆ (lost t ∪ wrong (c y) t) ∪ wrong (c x) t := by
      intro i hi
      have hi' : c y i ≠ c x i := by simpa [dist] using hi
      cases ht : t i with
      | none => exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [lost,ht]))
      | some v =>
        by_cases hv : v = c y i
        · exact Finset.mem_union_right _ (by simp [wrong,ht,hv,hi'])
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [wrong,ht,hv]))
    have ha := Finset.card_le_card hs
    have hb := Finset.card_union_le (lost t ∪ wrong (c y) t) (wrong (c x) t)
    have hd := Finset.card_union_le (lost t) (wrong (c y) t)
    have hw : (wrong (c y) t).card ≤ e := hy.2.2
    exact (not_lt_of_ge (show (dist (c y) (c x)).card ≤ 2*e+z by omega)) hdist

private noncomputable def allowed {a b : ℕ} (l r : Fin b → Fin a) : Board a b :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun x => x.1 = l x.2 ∨ x.1 = r x.2)

private def support {a n : ℕ} (pools : Fin n → Finset (Fin a)) (v : Fin a) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v ∈ pools i)

private noncomputable def receive {a b n : ℕ} (pools : Fin n → Finset (Fin a)) (G : Board a b) (i : Fin n) :=
  ans G (pin (pools i))

private def possible {a b : ℕ} (l r : Fin b → Fin a) (n e z : ℕ) :=
  ∃ (pools : Fin n → Finset (Fin a)) (g : (Fin n → Option (Reply a b)) → Board a b),
    ∀ G ⊆ allowed l r, ∀ t, (lost t).card ≤ z → (wrong (receive pools G) t).card ≤ e → g t = G

private lemma onechange {a b n : ℕ} (pools : Fin n → Finset (Fin a))
    (i h : Fin a) (j : Fin b) :
    dist (receive pools {(h,j)}) (receive pools {(i,j),(h,j)}) =
      support pools i \ support pools h := by
  classical
  ext k
  rw [mem_dist]
  change (¬ ans _ (pin (pools k)) = ans _ (pin (pools k))) ↔ _
  simp only [support,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,equal_reply]
  have e₁ (z : Fin b) : (∃ v ∈ pools k, (v,z) ∈ ({(h,j)} : Board a b)) ↔
      h ∈ pools k ∧ z=j := by simp [Prod.mk.injEq, and_assoc]
  have e₂ (z : Fin b) : (∃ v ∈ pools k, (v,z) ∈ ({(i,j),(h,j)} : Board a b)) ↔
      (i ∈ pools k ∨ h ∈ pools k) ∧ z=j := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    aesop
  simp only [e₁,e₂]
  by_cases hi : i ∈ pools k <;> by_cases hh : h ∈ pools k <;> simp [hi,hh]
  all_goals exact ⟨j,rfl⟩

private lemma possible_distance {a b n e z : ℕ} (l r : Fin b → Fin a) :
    possible l r n e z ↔ ∃ pools : Fin n → Finset (Fin a),
      ∀ G ⊆ allowed l r, ∀ H ⊆ allowed l r, G ≠ H →
        2*e+z < (dist (receive pools G) (receive pools H)).card := by
  classical
  constructor
  · rintro ⟨pools,g,hg⟩
    refine ⟨pools,?_⟩
    have hh := (ecc (allowed l r).powerset (receive pools) e z ∅).1
      ⟨g,fun x hx => hg x (Finset.mem_powerset.mp hx)⟩
    exact fun G hG H hH hne => hh G (Finset.mem_powerset.mpr hG) H (Finset.mem_powerset.mpr hH) hne
  · rintro ⟨pools,hp⟩
    obtain ⟨g,hg⟩ := (ecc (allowed l r).powerset (receive pools) e z ∅).2
      (fun x hx y hy => hp x (Finset.mem_powerset.mp hx) y (Finset.mem_powerset.mp hy))
    exact ⟨pools,g,fun G hG => hg G (Finset.mem_powerset.mpr hG)⟩

private lemma labels {a b n e z : ℕ} (l r : Fin b → Fin a) (hne : ∀ j, l j ≠ r j) :
    possible l r n e z ↔ ∃ s : Fin a → Finset (Fin n), ∀ j,
      2*e+z < (s (l j) \ s (r j)).card ∧ 2*e+z < (s (r j) \ s (l j)).card := by
  classical
  rw [possible_distance]
  constructor
  · rintro ⟨pools,hp⟩
    refine ⟨support pools,fun j => ?_⟩
    have h₁ : (l j,j) ∈ allowed l r := by simp [allowed]
    have h₂ : (r j,j) ∈ allowed l r := by simp [allowed]
    constructor
    · rw [← onechange pools]
      apply hp _ (Finset.singleton_subset_iff.mpr h₂) _
        (Finset.insert_subset_iff.mpr ⟨h₁,Finset.singleton_subset_iff.mpr h₂⟩)
      intro e
      have h : (l j,j) ∈ ({(r j,j)} : Board a b) := e.symm ▸ (Finset.mem_insert_self _ _)
      exact hne j (congrArg Prod.fst (Finset.mem_singleton.mp h))
    · rw [← onechange pools]
      apply hp _ (Finset.singleton_subset_iff.mpr h₁) _
        (Finset.insert_subset_iff.mpr ⟨h₂,Finset.singleton_subset_iff.mpr h₁⟩)
      intro e
      have h : (r j,j) ∈ ({(l j,j)} : Board a b) := e.symm ▸ (Finset.mem_insert_self _ _)
      exact hne j (congrArg Prod.fst (Finset.mem_singleton.mp h)).symm
  · rintro ⟨s,hs⟩
    let p (i : Fin n) := Finset.univ.filter (fun v => i ∈ s v)
    refine ⟨p,?_⟩
    have hb (G H : Board a b) (hH : H ⊆ allowed l r) (i k : Fin a) (j : Fin b)
        (hpeer : ∀ q : Fin a, (q,j) ∈ H → q=i ∨ q=k)
        (hi : (i,j) ∈ G) (hi' : (i,j) ∉ H) :
        s i \ s k ⊆ dist (receive p G) (receive p H) := by
      intro t ht
      obtain ⟨ht₁,ht₂⟩ := Finset.mem_sdiff.mp ht
      have hYes : ∃ u ∈ p t, (u,j) ∈ G := ⟨i,by simp [p,ht₁],hi⟩
      have hNo : ¬∃ u ∈ p t, (u,j) ∈ H := by
        rintro ⟨u,hu,huj⟩
        rcases hpeer u huj with rfl | rfl
        · exact hi' huj
        · exact ht₂ (by simpa [p] using hu)
      exact (mem_dist _ _ _).2 (fun h => hNo ((equal_reply G H _).1 h j |>.mp hYes))
    have one (G H : Board a b) (hG : G ⊆ allowed l r) (hH : H ⊆ allowed l r)
        (h : ¬ G ⊆ H) : 2*e+z < (dist (receive p G) (receive p H)).card := by
      obtain ⟨⟨i,j⟩,hij,hn⟩ := Finset.not_subset.mp h
      have Hsub q (h : (q,j) ∈ H) : q = l j ∨ q = r j := by
        simpa [allowed] using hH h
      have h' : i = l j ∨ i = r j := by simpa [allowed] using hG hij
      rcases h' with rfl | rfl
      · exact (hs j).1.trans_le (Finset.card_le_card (hb G H hH (l j) (r j) j Hsub hij hn))
      · exact (hs j).2.trans_le (Finset.card_le_card (hb G H hH (r j) (l j) j
          (fun q h => (Hsub q h).symm) hij hn))
    intro G hG H hH hne
    by_cases h : G ⊆ H
    · have hn : ¬ H ⊆ G := fun e => hne (Finset.Subset.antisymm h e)
      have hD : dist (receive p H) (receive p G) = dist (receive p G) (receive p H) := by
        ext i
        simp only [mem_dist,ne_comm]
      rw [← hD]
      exact one H G hH hG hn
    · exact one G H hG hH h

private def up {n : ℕ} (x : Finset (Fin n)) : Finset (Fin (n+1)) :=
  x.map (Fin.succEmb n)

private def tip {n : ℕ} (x : Finset (Fin n)) : Finset (Fin (n+1)) := insert 0 (up x)

private lemma zero_up {n : ℕ} (x : Finset (Fin n)) : 0 ∉ up x := by simp [up]

private lemma up_inj {n : ℕ} : Function.Injective (up : Finset (Fin n) → _) := by
  intro x y h
  exact Finset.map_injective (Fin.succEmb n) h

private lemma tip_inj {n : ℕ} : Function.Injective (tip : Finset (Fin n) → _) := by
  intro x y h
  apply up_inj
  have e := congrArg (fun S : Finset (Fin (n+1)) => S.erase 0) h
  simpa [tip,zero_up] using e

private lemma tip_ne_up {n : ℕ} (x y : Finset (Fin n)) : tip x ≠ up y := by
  intro h
  exact zero_up y (h ▸ (Finset.mem_insert_self _ _))

private lemma repr {n : ℕ} (x : Finset (Fin (n+1))) : ∃ y, x = up y ∨ x = tip y := by
  let y : Finset (Fin n) := Finset.univ.filter (fun i => i.succ ∈ x)
  have h (i : Fin n) : i.succ ∈ up y ↔ i.succ ∈ x := by simp [up,y]
  refine ⟨y,?_⟩
  by_cases h0 : 0 ∈ x
  · right
    ext i
    refine Fin.cases (by simp [tip,h0]) (fun j => ?_) i
    simpa [tip,Fin.succ_ne_zero] using (h j).symm
  · left
    ext i
    exact Fin.cases (by simp [h0,zero_up]) (fun j => (h j).symm) i

private def chain {n : ℕ} (S : Finset (Finset (Fin n))) : Prop :=
  ∃ a b : ℕ, a+b=n ∧ a ≤ b ∧
    (∀ x ∈ S, ∀ y ∈ S, x ⊆ y ∨ y ⊆ x) ∧
    ∀ k, (∃ x ∈ S, x.card=k) ↔ a ≤ k ∧ k ≤ b

private lemma top_exists {n : ℕ} {S : Finset (Finset (Fin n))} (hS : chain S) :
    ∃ t ∈ S, ∀ x ∈ S, x ⊆ t := by
  obtain ⟨a,b,_,hab,hm,hr⟩ := hS
  obtain ⟨t,ht,htb⟩ := (hr b).2 ⟨hab,le_rfl⟩
  refine ⟨t,ht,fun x hx => ?_⟩
  rcases hm x hx t ht with hh | hh
  · exact hh
  · have hxb := ((hr x.card).1 ⟨x,hx,rfl⟩).2
    have he := Finset.eq_of_subset_of_card_le hh (htb ▸ hxb)
    exact he.symm.le

private def leftC {n : ℕ} (S : Finset (Finset (Fin n))) (t : Finset (Fin n)) :=
  insert (tip t) (S.image up)

private def rightC {n : ℕ} (S : Finset (Finset (Fin n))) (t : Finset (Fin n)) :=
  (S.erase t).image tip

private lemma mem_left_up {n : ℕ} (S : Finset (Finset (Fin n))) (t x : Finset (Fin n)) :
    up x ∈ leftC S t ↔ x ∈ S := by
  simp [leftC,(tip_ne_up t x).symm,up_inj.eq_iff]

private lemma mem_left_tip {n : ℕ} (S : Finset (Finset (Fin n))) (t x : Finset (Fin n)) :
    tip x ∈ leftC S t ↔ x=t := by
  simp [leftC,tip_inj.eq_iff,fun y : Finset (Fin n) => (tip_ne_up x y).symm]

private lemma mem_right_up {n : ℕ} (S : Finset (Finset (Fin n))) (t x : Finset (Fin n)) :
    up x ∉ rightC S t := by simp [rightC,fun y : Finset (Fin n) => tip_ne_up y x]

private lemma mem_right_tip {n : ℕ} (S : Finset (Finset (Fin n))) (t x : Finset (Fin n)) :
    tip x ∈ rightC S t ↔ x ∈ S ∧ x≠t := by
  simp [rightC,tip_inj.eq_iff,and_comm]

private lemma split_chain {n : ℕ} (S : Finset (Finset (Fin n))) (t : Finset (Fin n))
    (h : chain S) (ht : t ∈ S) (hmax : ∀ a ∈ S, a ⊆ t) :
    chain (leftC S t) ∧ ((rightC S t).Nonempty → chain (rightC S t)) := by
  obtain ⟨a,b,hs,hab,hm,hr⟩ := h
  have htcard : t.card = b := by
    obtain ⟨u,hu,hub⟩ := (hr b).2 ⟨hab,le_rfl⟩
    have hle := Finset.card_le_card (hmax u hu)
    have hge := ((hr t.card).1 ⟨t,ht,rfl⟩).2
    omega
  have htup : ∀ {x}, x ∈ S → x.card = b → x=t := fun hx hxb =>
    Finset.eq_of_subset_of_card_le (hmax _ hx) (htcard ▸ hxb.ge)
  have hcUp (x : Finset (Fin n)) : (up x).card = x.card := by simp [up]
  have hcTip (x : Finset (Fin n)) : (tip x).card = x.card+1 := by simp [tip,zero_up,hcUp]
  have H (x : Finset (Fin (n+1))) :
      x ∈ leftC S t → x = tip t ∨ ∃ y ∈ S, up y = x := by
    intro hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Finset.mem_image.mp hx)
  constructor
  · refine ⟨a,b+1,by omega,by omega,?_,?_⟩
    · intro x hx y hy
      rcases H x hx with rfl | ⟨u,hu,rfl⟩ <;>
        rcases H y hy with rfl | ⟨v,hv,rfl⟩
      · exact Or.inl le_rfl
      · exact Or.inr (Finset.Subset.trans (Finset.map_subset_map.mpr (hmax v hv))
          (Finset.subset_insert _ _))
      · exact Or.inl (Finset.Subset.trans (Finset.map_subset_map.mpr (hmax u hu))
          (Finset.subset_insert _ _))
      · exact (hm u hu v hv).imp Finset.map_subset_map.mpr Finset.map_subset_map.mpr
    · intro k
      constructor
      · rintro ⟨x,hx,rfl⟩
        rcases H x hx with rfl | ⟨y,hy,rfl⟩
        · simp [hcTip,htcard]; omega
        · rw [hcUp]
          have hh := (hr y.card).1 ⟨y,hy,rfl⟩
          omega
      · rintro ⟨ha,hb⟩
        by_cases hh : k ≤ b
        · obtain ⟨y,hy,hyk⟩ := (hr k).2 ⟨ha,hh⟩
          exact ⟨up y,(mem_left_up S t y).2 hy,(hcUp y).trans hyk⟩
        · exact ⟨tip t,(mem_left_tip S t t).2 rfl,by rw [hcTip,htcard]; omega⟩
  · intro hne
    obtain ⟨x,hx⟩ := hne
    obtain ⟨u,hu,-⟩ := Finset.mem_image.mp hx
    have bounds (x : Finset (Fin n)) (hx : x ∈ S.erase t) : a ≤ x.card ∧ x.card < b := by
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hx
      have he := (hr x.card).1 ⟨x,hm,rfl⟩
      have h : x.card ≠ b := fun h => hn (htup hm h)
      omega
    have h := bounds u hu
    refine ⟨a+1,b,by omega,by omega,?_,?_⟩
    · intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
      have sub {u v : Finset (Fin n)} (h : u ⊆ v) : tip u ⊆ tip v :=
        Finset.insert_subset_insert _ (Finset.map_subset_map.mpr h)
      exact (hm u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2).imp sub sub
    · intro k
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        rw [hcTip]
        have h := bounds y hy
        omega
      · rintro ⟨ha,hb⟩
        obtain ⟨y,hy,hyk⟩ := (hr (k-1)).2 ⟨by omega,by omega⟩
        have hyt : y ≠ t := by intro e; rw [e,htcard] at hyk; omega
        exact ⟨tip y,(mem_right_tip S t y).2 ⟨hy,hyt⟩,by rw [hcTip,hyk]; omega⟩

private lemma symmetric (n : ℕ) :
    ∃ Q : Finset (Finset (Finset (Fin n))), (∀ S ∈ Q, chain S) ∧
      ∀ x : Finset (Fin n), ∃! S, S ∈ Q ∧ x ∈ S := by
  classical
  induction n with
  | zero =>
    have h (x : Finset (Fin 0)) : x = ∅ := Subsingleton.elim _ _
    refine ⟨{{∅}},?_,?_⟩
    · simp only [Finset.mem_singleton]
      rintro _ rfl
      refine ⟨0,0,rfl,le_rfl,by simp,?_⟩
      intro k
      simp [eq_comm]
    · intro x
      rw [h x]
      exact ⟨{∅},⟨by simp,by simp⟩,fun S h => Finset.mem_singleton.mp h.1⟩
  | succ n ih =>
    obtain ⟨Q,hq,hpart⟩ := ih
    let top (S : (↑Q : Type)) := Classical.choose (top_exists (hq S S.2))
    have tops (S : (↑Q : Type)) : top S ∈ S.val ∧ ∀ x ∈ S.val, x ⊆ top S :=
      Classical.choose_spec (top_exists (hq S S.2))
    let L (S : (↑Q : Type)) := leftC S.val (top S)
    let R (S : (↑Q : Type)) := rightC S.val (top S)
    let Q' : Finset (Finset (Finset (Fin (n+1)))) :=
      Finset.univ.biUnion (fun S : (↑Q : Type) =>
        insert (L S) (if (R S).Nonempty then {R S} else ∅))
    have casesQ (T : Finset (Finset (Fin (n+1)))) :
        T ∈ Q' ↔ ∃ S, T=L S ∨ (T=R S ∧ (R S).Nonempty) := by
      simp only [Q',Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor <;> rintro ⟨S,h⟩ <;> refine ⟨S,?_⟩ <;>
        by_cases he : (R S).Nonempty <;> simpa [he] using h
    refine ⟨Q',?_,?_⟩
    · intro S hs
      obtain ⟨U,rfl|⟨rfl,hR⟩⟩ := (casesQ S).1 hs
      · exact (split_chain _ _ (hq U U.2) (tops U).1 (tops U).2).1
      · exact (split_chain _ _ (hq U U.2) (tops U).1 (tops U).2).2 hR
    · intro x
      obtain ⟨y,hy⟩ := repr x
      obtain ⟨S,⟨hs,hyS⟩,huniq⟩ := hpart y
      let V : (↑Q : Type) := ⟨S,hs⟩
      have eqV (U : (↑Q : Type)) (hu : y ∈ U.val) : U = V := Subtype.ext (huniq _ ⟨U.2,hu⟩)
      rcases hy with rfl | rfl
      · refine ⟨L V,⟨(casesQ _).2 ⟨V,Or.inl rfl⟩,(mem_left_up _ _ _).2 hyS⟩,?_⟩
        rintro T ⟨hT,hx⟩
        obtain ⟨U,rfl|⟨rfl,-⟩⟩ := (casesQ T).1 hT
        · exact congrArg L (eqV U ((mem_left_up _ _ _).1 hx))
        · exact (mem_right_up _ _ _ hx).elim
      · by_cases h : y = top V
        · refine ⟨L V,⟨(casesQ _).2 ⟨V,Or.inl rfl⟩,(mem_left_tip _ _ _).2 h⟩,?_⟩
          rintro T ⟨hT,hx⟩
          obtain ⟨U,rfl|⟨rfl,-⟩⟩ := (casesQ T).1 hT
          · have hy := (mem_left_tip _ _ _).1 hx
            exact congrArg L (eqV U (hy.symm ▸ (tops U).1))
          · obtain ⟨hu,hne⟩ := (mem_right_tip _ _ _).1 hx
            exact (hne (by rwa [eqV U hu])).elim
        · have hr : tip y ∈ R V := (mem_right_tip _ _ _).2 ⟨hyS,h⟩
          refine ⟨R V,⟨(casesQ _).2 ⟨V,Or.inr ⟨rfl,tip y,hr⟩⟩,hr⟩,?_⟩
          rintro T ⟨hT,hx⟩
          obtain ⟨U,rfl|⟨rfl,-⟩⟩ := (casesQ T).1 hT
          · have hy := (mem_left_tip _ _ _).1 hx
            have he := eqV U (hy.symm ▸ (tops U).1)
            exact (h (by simpa [he] using hy)).elim
          · exact congrArg R (eqV U ((mem_right_tip _ _ _).1 hx).1)

private def middle (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powersetCard (n/2)

private lemma middle_card (n : ℕ) : (middle n).card = Nat.choose n (n/2) := by simp [middle]

private lemma chain_colors (n : ℕ) :
    ∃ c : Finset (Fin n) → Fin (n.choose (n/2)),
      ∀ x y, c x = c y → x ⊆ y ∨ y ⊆ x := by
  classical
  obtain ⟨Q,hq,hp⟩ := symmetric n
  have ctr (S : (↑Q : Type)) : ∃ x ∈ S.val, x.card = n/2 := by
    obtain ⟨a,b,he,hab,_,hr⟩ := hq S S.2
    exact (hr _).2 ⟨by omega,by omega⟩
  let center (S : (↑Q : Type)) : (↑(middle n) : Type) := ⟨Classical.choose (ctr S),
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Classical.choose_spec (ctr S)).2⟩⟩
  have inj : Function.Injective center := by
    intro U V h
    have hh := congrArg Subtype.val h
    have hU := (Classical.choose_spec (ctr U)).1
    have hV := (Classical.choose_spec (ctr V)).1
    obtain ⟨Z,_,hz⟩ := hp (center U).val
    exact Subtype.ext ((hz U ⟨U.2,hU⟩).trans (hz V ⟨V.2,hh.symm ▸ hV⟩).symm)
  let enc := (middle n).equivFinOfCardEq (middle_card n)
  let f (x : Finset (Fin n)) : (↑Q : Type) :=
    ⟨Classical.choose (hp x), (Classical.choose_spec (hp x)).1.1⟩
  have hmem (x) : x ∈ (f x).val := (Classical.choose_spec (hp x)).1.2
  refine ⟨fun x => enc (center (f x)),?_⟩
  intro x y h
  have hh := inj (enc.injective h)
  obtain ⟨_,_,_,_,hm,_⟩ := hq (f x) (f x).2
  exact hm x (hmem x) y (hh.symm ▸ hmem y)

private lemma color_equiv {a b n : ℕ} (l r : Fin b → Fin a) (hne : ∀ j, l j ≠ r j) :
    possible l r n 0 0 ↔ ∃ c : Fin a → Fin (n.choose (n/2)), ∀ j, c (l j) ≠ c (r j) := by
  rw [labels l r hne]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨C,hC⟩ := chain_colors n
    refine ⟨fun i => C (s i),?_⟩
    intro j he
    rcases hC _ _ he with hl | hl
    · have h := (hs j).1
      simpa [Finset.sdiff_eq_empty_iff_subset.mpr hl] using h
    · have h := (hs j).2
      simpa [Finset.sdiff_eq_empty_iff_subset.mpr hl] using h
  · rintro ⟨c,hc⟩
    let enc := (middle n).equivFinOfCardEq (middle_card n)
    let s (i : Fin a) := (enc.symm (c i)).val
    have hcard (i : Fin a) : (s i).card = n/2 :=
      (Finset.mem_powersetCard.mp (enc.symm (c i)).2).2
    refine ⟨s,?_⟩
    intro j
    have hne : s (l j) ≠ s (r j) := fun e => hc j (enc.symm.injective (Subtype.ext e))
    have h₁ : ¬ s (l j) ⊆ s (r j) := fun h =>
      hne (Finset.eq_of_subset_of_card_le h (by rw [hcard,hcard]))
    have h₂ : ¬ s (r j) ⊆ s (l j) := fun h =>
      hne (Finset.eq_of_subset_of_card_le h (by rw [hcard,hcard])).symm
    exact ⟨Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr h₁),
      Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr h₂)⟩

end PEqualNP.Outside.L_lib_2218_aux

theorem PEqualNP.Outside.L_lib_2218 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a b n e z : Nat,
let L := Fin a
  let R := Fin b
  let Board := Finset (L × R)
  let Site := Sum L R
  let Mask := Finset Site
  let Pin := Site → Option Bool
  let Reply := Option (Mask × Mask)
  let ans := fun (G : Board) (u : Pin) =>
  let fam := (Finset.univ : Finset Mask).filter (fun W =>
    (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
    ∀ i j, (i,j) ∈ G → Sum.inl i ∈ W → Sum.inr j ∈ W)
  if fam.Nonempty then some (
    (Finset.univ : Mask).filter (fun v => ∀ W ∈ fam, v ∈ W),
    (Finset.univ : Mask).filter (fun v => ∃ W ∈ fam, v ∈ W))
  else (none : Reply)
  ∀ (l r : R → L), (∀ j, l j ≠ r j) →
let U := (Finset.univ : Board).filter (fun x => x.1 = l x.2 ∨ x.1 = r x.2)
  let T := Fin n → Option Reply
  let possible := fun (bad lost : Nat) =>
  ∃ (pools : Fin n → Finset L) (g : T → Board), ∀ G ⊆ U, ∀ t : T,
    let pin := fun i : Fin n => Sum.elim
      (fun x : L => if x ∈ pools i then some true else none) (fun _ : R => none)
    ((Finset.univ : Finset (Fin n)).filter (fun i => (t i).isNone)).card ≤ lost →
    ((Finset.univ : Finset (Fin n)).filter (fun i => (t i).isSome ∧ t i ≠ some (ans G (pin i)))).card ≤ bad →
    g t = G
  (possible e z ↔ ∃ s : L → Finset (Fin n), ∀ j,
  2*e+z < (s (l j) \ s (r j)).card ∧ 2*e+z < (s (r j) \ s (l j)).card) ∧
(possible 0 0 ↔ ∃ c : L → Fin (Nat.choose n (n / 2)), ∀ j, c (l j) ≠ c (r j)) := by
  dsimp
  intro a b n e z l r h
  have hd (s t : Finset (Fin n)) :
      @SDiff.sdiff _ (@Finset.instSDiff (Fin n) (fun i j => Classical.propDecidable (i=j))) s t =
        @SDiff.sdiff _ (@Finset.instSDiff (Fin n) (instDecidableEqFin n)) s t := by
    ext i
    simp only [Finset.mem_sdiff]
  simp only [hd]
  exact ⟨PEqualNP.Outside.L_lib_2218_aux.labels (n := n) (e := e) (z := z) l r h,
    PEqualNP.Outside.L_lib_2218_aux.color_equiv (n := n) l r h⟩
