import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3354_aux

open Finset
open scoped BigOperators

variable {a : Nat} [NeZero a]

def cyc (r : Nat) : Fin a := ⟨r % a, Nat.mod_lt _ (NeZero.pos a)⟩

lemma cyc_lt {r : Nat} (h : r < a) : cyc r = (⟨r,h⟩ : Fin a) :=
  Fin.ext (Nat.mod_eq_of_lt h)

lemma cyc_zero : (cyc 0 : Fin a) = 0 := Fin.ext (by simp [cyc])

lemma cyc_one : (cyc 1 : Fin a) = 1 := Fin.ext rfl

lemma cyc_succ (r : Nat) : (cyc (r + 1) : Fin a) = cyc r + 1 := by
  apply Fin.ext
  simp only [cyc, Fin.val_add]
  change (r + 1) % a = ((r % a) + (1 % a)) % a
  exact Nat.add_mod r 1 a

def move (S : Finset (Fin a)) (i : Fin a) := S.map (Equiv.addRight i).toEmbedding

lemma move_mem {S : Finset (Fin a)} {i j : Fin a} : j ∈ move S i ↔ j - i ∈ S := by
  rw [move, mem_map_equiv]
  simp [Equiv.addRight, sub_eq_add_neg]

lemma move_mem' {S : Finset (Fin a)} {i j : Fin a} : j+i ∈ move S i ↔ j ∈ S := by
  rw [move_mem, add_sub_cancel_right]

lemma fixed_one (S : Finset (Fin a)) (h : move S 1 = S) : S = ∅ ∨ S = univ := by
  by_cases hs : S.Nonempty
  · right
    obtain ⟨x,hx⟩ := hs
    have H (b : Nat) : x + (cyc b : Fin a) ∈ S := by
      induction b with
      | zero => simpa [cyc_zero] using hx
      | succ b ih =>
        rw [cyc_succ, ← add_assoc]
        exact h ▸ move_mem'.2 ih
    apply eq_univ_of_forall
    intro y
    have he : cyc (y-x).val = y-x := cyc_lt (y-x).isLt
    simpa only [he, add_comm x, sub_add_cancel] using H (y-x).val
  · exact Or.inl (not_nonempty_iff_eq_empty.1 hs)

lemma expand_step (S : Finset (Fin a)) (hs : S.Nonempty) (hu : S ≠ univ) :
    S.card < (S ∪ move S 1).card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, ?_⟩
  intro eq
  have hd : move S 1 = S := eq_of_subset_of_card_le
    (by simpa only [← eq] using (subset_union_right : move S 1 ⊆ S ∪ move S 1))
    (by simp [move])
  exact (fixed_one S hd).elim hs.ne_empty hu

def dilate (S : Finset (Fin a)) (r : Nat) :=
  (range r).biUnion (fun t => move S (cyc t))

lemma mem_dilate {S : Finset (Fin a)} {r : Nat} {i : Fin a} :
    i ∈ dilate S r ↔ ∃ t < r, i - cyc t ∈ S := by
  simp only [dilate, mem_biUnion, mem_range, move_mem]

lemma dilate_succ (S : Finset (Fin a)) {r : Nat} (hr : 0 < r) :
    dilate S (r + 1) = dilate S r ∪ move (dilate S r) 1 := by
  ext i
  simp only [mem_union, move_mem, mem_dilate]
  constructor
  · rintro ⟨t, ht, hi⟩
    by_cases h : t < r
    · exact Or.inl ⟨t,h,hi⟩
    · have he : t = (t-1)+1 := by omega
      refine Or.inr ⟨t-1,by omega,?_⟩
      have he' : (cyc t : Fin a) = cyc (t-1) + 1 := by conv_lhs => rw [he, cyc_succ]
      rw [he'] at hi
      simpa only [sub_sub, add_comm] using hi
  · rintro (⟨t,ht,hi⟩|⟨t,ht,hi⟩)
    · exact ⟨t, by omega, hi⟩
    · exact ⟨t+1, by omega, by simpa only [cyc_succ, sub_sub, add_comm] using hi⟩

lemma dilate_one (S : Finset (Fin a)) : dilate S 1 = S := by
  ext i
  simp only [mem_dilate, Nat.lt_one_iff, exists_eq_left, cyc_zero, sub_zero]

lemma subset_dilate (S : Finset (Fin a)) {r : Nat} (hr : 0 < r) :
    S ⊆ dilate S r := fun i hi => mem_dilate.mpr ⟨0, hr, by simpa [cyc_zero] using hi⟩

lemma card_dilate (S : Finset (Fin a)) (hs : S.Nonempty) (r : Nat) :
    min a (S.card + r) ≤ (dilate S (r + 1)).card := by
  induction r with
  | zero =>
    rw [Nat.add_zero, dilate_one]
    exact min_le_right _ _
  | succ r ih =>
    rw [dilate_succ S (by omega : 0 < r+1)]
    apply le_of_not_gt
    intro bad
    have hn : dilate S (r+1) ≠ univ := by
      intro he
      rw [he, union_eq_left.2 (subset_univ _), card_univ, Fintype.card_fin] at bad
      exact (not_lt_of_ge (min_le_left _ _)) bad
    have hlt := expand_step _ (hs.mono (subset_dilate S (by omega))) hn
    omega

def window (k : Nat) (x : Fin a) : Finset (Fin a) :=
  (range k).image (fun t => (x + 1) - cyc t)

lemma window_mem {k : Nat} {x y : Fin a} :
    y ∈ window k x ↔ ∃ t < k, x + 1 - cyc t = y := by
  simp only [window, mem_image, mem_range]

lemma window_card (k : Nat) (hk : k ≤ a) (x : Fin a) :
    (window k x).card = k := by
  rw [window, card_image_of_injOn, card_range]
  intro r hr s hs he
  have he' : (cyc r : Fin a) = cyc s := by
    have h := congrArg (fun v : Fin a => x+1-v) he
    simpa [sub_sub_cancel] using h
  rw [cyc_lt ((mem_range.1 hr).trans_le hk), cyc_lt ((mem_range.1 hs).trans_le hk)] at he'
  exact congrArg Fin.val he'

lemma mixed_mem {S : Finset (Fin a)} {x : Fin a} {k : Nat} :
    ((window k x ∩ S).Nonempty ∧ (window k x ∩ Sᶜ).Nonempty) ↔
    x+1 ∈ dilate S k ∩ dilate Sᶜ k := by
  simp only [mem_inter, mem_dilate, Finset.Nonempty, window_mem]
  constructor
  · rintro ⟨⟨y,⟨t,ht,rfl⟩,hy⟩,⟨z,⟨u,hu,rfl⟩,hz⟩⟩
    exact ⟨⟨t,ht,hy⟩,⟨u,hu,hz⟩⟩
  · rintro ⟨⟨t,ht,hy⟩,⟨u,hu,hz⟩⟩
    exact ⟨⟨_, ⟨t,ht,rfl⟩, hy⟩,⟨_, ⟨u,hu,rfl⟩, hz⟩⟩

lemma mixed_bound {k : Nat} (hk : 3 ≤ k) (hka : k ≤ a)
    (S : Finset (Fin a)) (hS : S.Nonempty) (hT : (Sᶜ : Finset (Fin a)).Nonempty) :
    let M := (univ : Finset (Fin a)).filter
      (fun x => (window k x ∩ S).Nonempty ∧ (window k x ∩ Sᶜ).Nonempty)
    k ≤ M.card ∧ (k < a → 2 ≤ S.card → 2 ≤ (Sᶜ : Finset (Fin a)).card → k < M.card) := by
  classical
  intro M
  have hc : M.card = (dilate S k ∩ dilate Sᶜ k).card := by
    have he : M.map (Equiv.addRight (1 : Fin a)).toEmbedding =
        dilate S k ∩ dilate Sᶜ k := by
      ext x
      simp only [mem_map_equiv, M, mem_filter, mem_univ, true_and, mixed_mem]
      simp [Equiv.addRight]
    rw [← he, card_map]
  have hu : dilate S k ∪ dilate Sᶜ k = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ S
    · exact mem_union_left _ (subset_dilate S (by omega) hx)
    · exact mem_union_right _ (subset_dilate Sᶜ (by omega) (mem_compl.2 hx))
  have he := card_union_add_card_inter (dilate S k) (dilate Sᶜ k)
  rw [hu, card_univ, Fintype.card_fin, ← hc] at he
  have ht := card_compl S
  rw [Fintype.card_fin] at ht
  have hs₀ := card_pos.2 hS
  have hs₁ := card_pos.2 hT
  have hs₂ : S.card ≤ a := by simpa using S.card_le_univ
  have H (T : Finset (Fin a)) (hn : T.Nonempty) :
      min a (T.card + (k-1)) ≤ (dilate T k).card := by
    have h := card_dilate T hn (k-1)
    rwa [show k-1+1=k by omega] at h
  have h₀ := H S hS
  have h₁ := H Sᶜ hT
  constructor
  · omega
  · omega

lemma palette_profile {C : Type} [DecidableEq C] {k : Nat} (hK : 3 ≤ k) (hka : k ≤ a)
    (f : Fin a → C) (hn : ¬ ∃ c, ∀ x, f x=c)
    (hb : (∑ x : Fin a, (((window k x).image f).card-1)) ≤ k) :
    (∑ x : Fin a, (((window k x).image f).card-1))=k ∧
    (∀ x, ((window k x).image f).card ≤ 2) ∧
    ∃ c d, c≠d ∧ (∀ x, f x=c ∨ f x=d) ∧
      (k=a ∨ ∃ x₀, ∀ x, f x=d ↔ x=x₀) := by
  classical
  let F (x : Fin a) := ((window k x).image f).card-1
  let M (S : Finset (Fin a)) := univ.filter
      (fun x => (window k x ∩ S).Nonempty ∧ (window k x ∩ Sᶜ).Nonempty)
  have hcount (S : Finset (Fin a)) (hsep : ∀ x ∈ S, ∀ y ∉ S, f x≠f y) :
      (M S).card ≤ ∑ x,F x := by
    rw [card_filter]
    apply sum_le_sum
    intro x hx
    split
    · obtain ⟨⟨y,hy⟩,⟨z,hz⟩⟩ := ‹(window k x ∩ S).Nonempty ∧ _›
      obtain ⟨hyw,hyS⟩ := mem_inter.1 hy
      obtain ⟨hzw,hzS⟩ := mem_inter.1 hz
      have hh' := card_le_card (show ({f y,f z} : Finset C) ⊆ (window k x).image f from
        insert_subset_iff.2 ⟨mem_image_of_mem _ hyw,singleton_subset_iff.2 (mem_image_of_mem _ hzw)⟩)
      rw [card_pair (hsep _ hyS _ (mem_compl.1 hzS))] at hh'
      dsimp [F]
      omega
    · exact Nat.zero_le _
  let x₀ : Fin a := ⟨0,by omega⟩
  obtain ⟨x₁,hx₁⟩ : ∃ x, f x ≠ f x₀ := by
    by_contra! h
    exact hn ⟨_,h⟩
  let fiber (c : C) := univ.filter (fun x : Fin a => f x=c)
  have mf (c : C) (x : Fin a) : x ∈ fiber c ↔ f x=c := by simp [fiber]
  have s₀ : (fiber (f x₀)).Nonempty := ⟨x₀,(mf _ _).2 rfl⟩
  have t₀ : ((fiber (f x₀))ᶜ : Finset (Fin a)).Nonempty :=
    ⟨x₁,mem_compl.2 (fun h => hx₁ ((mf _ _).1 h))⟩
  have sep₀ : ∀ x ∈ fiber (f x₀), ∀ y ∉ fiber (f x₀), f x≠f y :=
    fun x hx y hy he => hy ((mf _ _).2 (he.symm.trans ((mf _ _).1 hx)))
  have hm := (mixed_bound hK hka _ s₀ t₀).1
  have hs := hcount _ sep₀
  have he : (∑ x,F x)=k := by
    change k ≤ (M (fiber (f x₀))).card at hm
    exact le_antisymm hb (hm.trans hs)
  have hs' : ∀ x, ((window k x).image f).card ≤ 2 := by
    intro t
    by_contra! ht
    let G (x : Fin a) : Nat := if x ∈ M (fiber (f x₀)) then 1 else 0
    have hl (x : Fin a) : G x ≤ F x := by
      by_cases hx : x ∈ M (fiber (f x₀))
      · obtain ⟨⟨y,hy⟩,⟨z,hz⟩⟩ := (mem_filter.1 hx).2
        obtain ⟨hyw,hyS⟩ := mem_inter.1 hy
        obtain ⟨hzw,hzS⟩ := mem_inter.1 hz
        have hh' := card_le_card (show ({f y,f z} : Finset C) ⊆ (window k x).image f from
          insert_subset_iff.2 ⟨mem_image_of_mem _ hyw,singleton_subset_iff.2 (mem_image_of_mem _ hzw)⟩)
        rw [card_pair (sep₀ _ hyS _ (mem_compl.1 hzS))] at hh'
        simp only [G,hx,ite_true,F]
        omega
      · simp [G,hx]
    have ht' : G t < F t := by
      unfold G F
      split <;> omega
    have hh := Finset.sum_lt_sum (s := (univ : Finset (Fin a))) (fun x _ => hl x)
      ⟨t,mem_univ _,ht'⟩
    have he' : ∑ x,G x=(M (fiber (f x₀))).card := by
      rw [card_filter]
      apply sum_congr rfl
      intro x hx
      simp only [G,M,mem_filter,mem_univ,true_and]
    rw [he',he] at hh
    exact (not_lt_of_ge hm) hh
  refine ⟨he,hs',?_⟩
  by_cases hh : k=a
  · have wAll : window k x₀ = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ,Fintype.card_fin,window_card _ hka,hh])
    let c := f x₀
    let d := f x₁
    have hcd : c≠d := hx₁.symm
    have hsub : ({c,d} : Finset C) ⊆ (window k x₀).image f := by
      rw [wAll]
      exact insert_subset_iff.2 ⟨mem_image_of_mem _ (mem_univ x₀),
        singleton_subset_iff.2 (mem_image_of_mem _ (mem_univ x₁))⟩
    have hf : ({c,d} : Finset C) = (window k x₀).image f :=
      eq_of_subset_of_card_le hsub (by rw [card_pair hcd]; exact hs' x₀)
    refine ⟨c,d,hcd,fun x => ?_,Or.inl hh⟩
    have hy : f x ∈ (window k x₀).image f := by rw [wAll]; exact mem_image_of_mem _ (mem_univ _)
    rwa [← hf,mem_insert,mem_singleton] at hy
  have hstrict : k < a := lt_of_le_of_ne hka hh
  have hno (S : Finset (Fin a)) (hz : ∀ x ∈ S, ∀ y ∉ S, f x ≠ f y)
      (h₁ : 2 ≤ S.card) (h₂ : 2 ≤ (Sᶜ : Finset (Fin a)).card) : False := by
    have H := (mixed_bound hK hka S (card_pos.1 (by omega))
      (card_pos.1 (by omega))).2 hstrict h₁ h₂
    exact H.not_ge ((hcount S hz).trans he.le)
  have oneSide (c : C) (hc : (fiber c).Nonempty) (hd : ((fiber c)ᶜ : Finset _).Nonempty) :
      (fiber c).card=1 ∨ ((fiber c)ᶜ : Finset _).card=1 := by
    have hp := card_pos.2 hc
    have hq := card_pos.2 hd
    by_contra! h
    exact hno (fiber c) (fun x hx y hy e => hy ((mf _ _).2 (e.symm.trans ((mf _ _).1 hx))))
      (by omega) (by omega)
  have build (c : C) (heq : ((fiber c)ᶜ : Finset (Fin a)).card=1) :
      ∃ c d, c≠d ∧ (∀ x, f x=c ∨ f x=d) ∧
        (k=a ∨ ∃ x₀, ∀ x, f x=d ↔ x=x₀) := by
    obtain ⟨x,heq⟩ := card_eq_one.1 heq
    have hx : f x≠c := fun e => mem_compl.1 (heq.symm ▸ mem_singleton_self x) ((mf c x).2 e)
    have hn' (y : Fin a) (hy : f y≠c) : y=x :=
      mem_singleton.1 (heq ▸ mem_compl.2 (fun hh => hy ((mf c y).1 hh)))
    refine ⟨c,f x,hx.symm,fun y => ?_,Or.inr ⟨x,fun y => ?_⟩⟩
    · by_cases hy : f y=c
      · exact Or.inl hy
      · exact Or.inr (by rw [hn' y hy])
    · exact ⟨fun hy => hn' y (hy ▸ hx),fun hy => by rw [hy]⟩
  rcases oneSide _ s₀ t₀ with ho|ho
  · have s₁ : (fiber (f x₁)).Nonempty := ⟨x₁,(mf _ _).2 rfl⟩
    have t₁ : ((fiber (f x₁))ᶜ : Finset (Fin a)).Nonempty :=
      ⟨x₀,mem_compl.2 (fun h => hx₁.symm ((mf _ _).1 h))⟩
    rcases oneSide _ s₁ t₁ with ho'|ho'
    · exfalso
      let S := fiber (f x₀) ∪ fiber (f x₁)
      have hdis : Disjoint (fiber (f x₀)) (fiber (f x₁)) :=
        disjoint_left.2 (fun x h h' => hx₁ (((mf _ _).1 h').symm.trans ((mf _ _).1 h)))
      have htwo : S.card=2 := by
        change (fiber (f x₀) ∪ fiber (f x₁)).card = _
        rw [card_union_of_disjoint hdis,ho,ho']
      have hcompl := card_compl S
      rw [Fintype.card_fin,htwo] at hcompl
      apply hno S (fun x hx y hy e => ?_) htwo.ge (by omega)
      rcases mem_union.1 hx with h|h
      · exact hy (mem_union_left _ ((mf _ _).2 (e.symm.trans ((mf _ _).1 h))))
      · exact hy (mem_union_right _ ((mf _ _).2 (e.symm.trans ((mf _ _).1 h))))
    · exact build _ ho'
  · exact build _ ho

structure Shape (q : Nat) where
  size : Fin q → Nat
  k : Nat
  minK : 3 ≤ k
  minSize : ∀ i, k ≤ size i

namespace Shape

variable {q : Nat} (H : Shape q)

abbrev V := Σ i : Fin q, Fin (H.size i)

abbrev EType := H.V × H.V

instance (i : Fin q) : NeZero (H.size i) := ⟨by have := H.minSize i; have := H.minK; omega⟩

def key (i : Fin q) : Nat := H.size i * q + i.val

lemma size_lt_key {i j : Fin q} (h : H.size i < H.size j) : H.key i < H.key j := by
  unfold key
  have h' := Nat.mul_le_mul_right q (show H.size i + 1 ≤ H.size j by omega)
  rw [Nat.add_mul, one_mul] at h'
  have := i.isLt
  omega

lemma size_le_key {i j : Fin q} (h : H.key i < H.key j) : H.size i ≤ H.size j :=
  le_of_not_gt (fun hn => (H.size_lt_key hn).not_gt h)

lemma key_inj : Function.Injective H.key := by
  intro i j e
  have hSize : H.size i=H.size j := le_antisymm
    (le_of_not_gt (fun h => (H.size_lt_key h).ne e.symm))
    (le_of_not_gt (fun h => (H.size_lt_key h).ne e))
  unfold key at e
  rw [hSize] at e
  exact Fin.ext (Nat.add_left_cancel e)

lemma first {B : Finset (Fin q)} (hB : B.Nonempty) :
    ∃ i ∈ B, ∀ j ∈ B.erase i, H.key i < H.key j := by
  classical
  let s := B.image H.key
  have hs : s.Nonempty := hB.image _
  obtain ⟨i,hi,he⟩ := mem_image.1 (min'_mem s hs)
  refine ⟨i,hi,fun j hj => lt_of_le_of_ne ?_ (fun h => (mem_erase.1 hj).1 (H.key_inj h.symm))⟩
  rw [he]
  exact min'_le s _ (mem_image_of_mem _ (mem_of_mem_erase hj))

def bundle (i : Fin q) (y : Nat) : Finset (Fin (H.size i)) :=
  if hy : y < H.size i then window H.k ⟨y,hy⟩
  else (range H.k).image (fun t => cyc (H.k * (y - H.size i) + t))

lemma bundle_mem_of_lt {i : Fin q} {x : Fin (H.size i)} {y : Nat} (h : y < H.size i) :
    x ∈ H.bundle i y ↔ x ∈ window H.k ⟨y,h⟩ := by simp only [bundle,dif_pos h]

lemma bundle_card (i : Fin q) (y : Nat) : (H.bundle i y).card = H.k := by
  by_cases h : y < H.size i
  · rw [bundle, dif_pos h, window_card _ (H.minSize i)]
  · rw [bundle, dif_neg h, card_image_of_injOn, card_range]
    intro r hr s hs he
    have hg (b : Nat) : (cyc (H.k * (y-H.size i) + b) : Fin (H.size i)) =
        cyc (H.k * (y-H.size i)) + cyc b := by
      apply Fin.ext
      simp only [cyc, Fin.val_add]
      exact Nat.add_mod .. 
    dsimp only at he
    rw [hg r, hg s] at he
    have eq := add_left_cancel he
    rw [cyc_lt ((mem_range.1 hr).trans_le (H.minSize i)),
      cyc_lt ((mem_range.1 hs).trans_le (H.minSize i))] at eq
    exact congrArg Fin.val eq

def W : Finset H.EType :=
  univ.filter (fun e => H.key e.1.1 < H.key e.2.1 ∧ e.1.2 ∈ H.bundle e.1.1 e.2.2.val)

lemma mem_W {u v : H.V} :
    (u,v) ∈ H.W ↔ H.key u.1 < H.key v.1 ∧ u.2 ∈ H.bundle u.1 v.2.val := by simp [W]

def vert (i : Fin q) (x : Nat) (h : x < H.size i) : H.V := ⟨i,⟨x,h⟩⟩

def orient (v u : H.V) : H.EType :=
  if H.key v.1 < H.key u.1 then (v,u) else (u,v)

lemma orient_symm {u v : H.V} (h : v.1 ≠ u.1) :
    H.orient u v = H.orient v u := by
  unfold orient
  rcases lt_or_gt_of_ne (fun hh => h (H.key_inj hh.symm)) with hh|hh
  · simp [hh,hh.not_gt]
  · simp [hh,hh.not_gt]

lemma window_zero {i : Fin q} {x y : Fin (H.size i)}
    (h : x.val = y.val) : x ∈ window H.k y := by
  have he : x=y := Fin.ext h
  subst x
  have hK := H.minK
  exact window_mem.mpr ⟨1,by omega,by simp [cyc_one]⟩

lemma window_adjacent {i : Fin q} {x y : Fin (H.size i)}
    (h : x.val + 1 = y.val ∨ y.val + 1 = x.val) : x ∈ window H.k y := by
  have hK := H.minK
  have hs := H.minSize i
  have hstep (u v : Fin (H.size i)) (e : u.val + 1 = v.val) : u+1=v := by
    apply Fin.ext
    rw [Fin.val_add]
    have h₁ : (1 : Fin (H.size i)).val = 1 := Nat.mod_eq_of_lt (by omega : (1:Nat) < H.size i)
    rw [h₁, e, Nat.mod_eq_of_lt v.isLt]
  rcases h with h|h
  · exact window_mem.mpr ⟨2,by omega,by
      rw [show 2=1+1 by rfl,cyc_succ,cyc_one,← sub_sub,add_sub_cancel_right,
        ← hstep _ _ h,add_sub_cancel_right]⟩
  · exact window_mem.mpr ⟨0,by omega,by rw [cyc_zero,sub_zero,hstep _ _ h]⟩

lemma orient_close {u v : H.V} (h : u.1 ≠ v.1)
    (hu : u.2.val < H.size v.1) (hv : v.2.val < H.size u.1)
    (hc : u.2.val = v.2.val ∨ u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) :
    H.orient u v ∈ H.W := by
  have aux (b c : H.V) (hl : H.key b.1 < H.key c.1) (hx : c.2.val < H.size b.1)
      (hh : b.2.val = c.2.val ∨ b.2.val + 1 = c.2.val ∨ c.2.val + 1 = b.2.val) :
      (b,c) ∈ H.W := by
    refine (H.mem_W).2 ⟨hl,(H.bundle_mem_of_lt hx).2 ?_⟩
    rcases hh with e|e
    · exact H.window_zero e
    · exact H.window_adjacent e
  rcases lt_or_gt_of_ne (fun hh => h (H.key_inj hh)) with hh|hh
  · simpa [orient,hh] using aux u v hh hv hc
  · simpa [orient,hh.not_gt] using aux v u hh hu
      (hc.elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm))

def clash (E : Finset H.EType) (B : Finset (Fin q)) (w : H.V → Fin q) :=
  E.filter (fun e => e.1.1 ∈ B ∧ e.2.1 ∈ B ∧ w e.1 = w e.2)

def star (E : Finset H.EType) (v : H.V) (j : Fin q) :=
  E.filter (fun e => (e.1=v ∧ e.2.1=j) ∨ (e.2=v ∧ e.1.1=j))

lemma one_star {i : Fin q} {v : H.V} (h : H.key i < H.key v.1) :
    (H.star H.W v i).card = H.k := by
  let m : Fin (H.size i) ↪ H.EType :=
    ⟨fun x => (⟨i,x⟩,v),fun x y e => by simpa using e⟩
  have he : H.star H.W v i = (H.bundle i v.2.val).map m := by
    ext ⟨u,t⟩
    rw [star,mem_filter,H.mem_W,mem_map]
    constructor
    · rintro ⟨⟨hk,hn⟩,⟨hu,hr⟩ | ⟨ht,hr⟩⟩
      · change u=v at hu
        change t.1=i at hr
        rw [hu,hr] at hk
        exact (h.not_gt hk).elim
      · change t=v at ht
        subst t
        obtain ⟨p,x⟩ := u
        change p=i at hr
        subst p
        exact ⟨x,hn,rfl⟩
    · rintro ⟨x,hx,he⟩
      change (⟨i,x⟩, v) = (u,t) at he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      subst u
      subst t
      exact ⟨⟨h,hx⟩,Or.inr ⟨rfl,rfl⟩⟩
  rw [he, card_map, H.bundle_card]

structure Anchor (B : Finset (Fin q)) where
  base : Fin q
  base_mem : base ∈ B
  least : ∀ j ∈ B.erase base, H.key base < H.key j

namespace Anchor

variable {H} {B : Finset (Fin q)} (A : H.Anchor B)

abbrev Q := ↥(B.erase A.base)
abbrev X := Fin (H.size A.base)

def root (x : A.X) : H.V := ⟨A.base,x⟩
def atLevel (j : A.Q) (x : A.X) : H.V :=
  H.vert j.val x.val (x.isLt.trans_le (H.size_le_key (A.least _ j.property)))

def bucket (e : H.EType) : Nat :=
  if e.1.1 = A.base then e.2.2.val
  else if e.1.2.val = e.2.2.val then e.1.2.val
  else H.size A.base

def filtered (w : H.V → Fin q) (x : A.X) : Finset H.EType :=
  (H.clash H.W B w).filter (fun e => A.bucket e = x.val)

def forbidden (w : H.V → Fin q) (x : A.X) :=
  (window H.k x).image (w ∘ A.root)

def appeared (w : H.V → Fin q) (P : Finset (Fin q)) (x : A.X) :=
  ((univ : Finset A.Q).image (fun j => w (A.atLevel j x))) ∩ (P \ A.forbidden w x)

lemma root_edge {w : H.V → Fin q} {x y : A.X} {j : A.Q}
    (hy : y ∈ window H.k x) (hc : w (A.root y) = w (A.atLevel j x)) :
    (A.root y,A.atLevel j x) ∈ A.filtered w x := by
  have hw : (A.root y,A.atLevel j x) ∈ H.W :=
    H.mem_W.2 ⟨A.least _ j.property,(H.bundle_mem_of_lt x.isLt).2 hy⟩
  refine mem_filter.2 ⟨mem_filter.2 ⟨hw,A.base_mem,mem_of_mem_erase j.property,hc⟩,?_⟩
  simp [bucket,root,atLevel,vert]

lemma same_edge {w : H.V → Fin q} {x : A.X} {i j : A.Q} (hn : i ≠ j)
    (hc : w (A.atLevel i x) = w (A.atLevel j x)) :
    H.orient (A.atLevel i x) (A.atLevel j x) ∈ A.filtered w x := by
  have hne : i.val ≠ j.val := fun h => hn (Subtype.ext h)
  have hi : i.val ≠ A.base := (mem_erase.1 i.property).1
  have hj : j.val ≠ A.base := (mem_erase.1 j.property).1
  have hmi := mem_of_mem_erase i.property
  have hmj := mem_of_mem_erase j.property
  have he := H.orient_close (u := A.atLevel i x) (v := A.atLevel j x) hne
    (x.isLt.trans_le (H.size_le_key (A.least _ j.property)))
    (x.isLt.trans_le (H.size_le_key (A.least _ i.property))) (Or.inl rfl)
  unfold orient at he ⊢
  split at he <;> rename_i hk
  · simp only [hk,ite_true,filtered,mem_filter,clash]
    exact ⟨⟨he,hmi,hmj,hc⟩,by simp [bucket,atLevel,vert,hi]⟩
  · simp only [hk,ite_false,filtered,mem_filter,clash]
    exact ⟨⟨he,hmj,hmi,hc.symm⟩,by simp [bucket,atLevel,vert,hj]⟩

lemma forbidden_subset {w : H.V → Fin q} {P : Finset (Fin q)}
    (hp : ∀ u : H.V, u.1 ∈ B → w u ∈ P) (x : A.X) :
    A.forbidden w x ⊆ P := by
  intro c hc
  obtain ⟨y,_,rfl⟩ := mem_image.1 hc
  exact hp (A.root y) A.base_mem

lemma local_count (w : H.V → Fin q) (P : Finset (Fin q))
    (hp : ∀ u : H.V, u.1 ∈ B → w u ∈ P) (x : A.X) :
    Fintype.card A.Q - (A.appeared w P x).card ≤ (A.filtered w x).card := by
  classical
  let D := A.appeared w P x
  let f (i : A.Q) := w (A.atLevel i x)
  have hhas (c : D) : ∃ j : A.Q, f j = c.val :=
    (mem_image.1 (mem_inter.1 c.property).1).imp (fun _ h => h.2)
  choose lead hlead using hhas
  have lead_inj : Function.Injective lead := fun c d he =>
    Subtype.ext ((hlead c).symm.trans ((congrArg f he).trans (hlead d)))
  let R : Finset A.Q := univ.image lead
  let S : Finset A.Q := univ \ R
  have hS : S.card = Fintype.card A.Q - D.card := by
    change (univ \ univ.image lead).card = _
    rw [card_sdiff_of_subset (subset_univ _),card_univ,
      card_image_of_injective _ lead_inj,card_univ,Fintype.card_coe]
    rw [Fintype.card_coe]
  let pr (e : H.EType) := if e.1.1 = A.base ∨ ∃ j ∈ R, e.1 = A.atLevel j x then e.2.1 else e.1.1
  have hh (j : S) : ∃ e ∈ A.filtered w x, pr e = j.val.val := by
    have hj : j.val ∉ R := (mem_sdiff.1 j.property).2
    have hne : j.val.val ≠ A.base := (mem_erase.1 j.val.property).1
    by_cases h : f j.val ∈ A.forbidden w x
    · obtain ⟨y,hy,hcol⟩ := mem_image.1 h
      refine ⟨(A.root y,A.atLevel j.val x),A.root_edge hy hcol,?_⟩
      simp [pr,root,atLevel,vert]
    · have hP : f j.val ∈ P := hp _ (mem_of_mem_erase j.val.property)
      have hd : f j.val ∈ D := mem_inter.2
        ⟨mem_image_of_mem _ (mem_univ _),mem_sdiff.2 ⟨hP,h⟩⟩
      let t := lead ⟨f j.val,hd⟩
      have ht : t ∈ R := mem_image_of_mem _ (mem_univ _)
      have hnj : j.val ≠ t := fun he => hj (he.symm ▸ ht)
      apply Exists.intro (H.orient (A.atLevel j.val x) (A.atLevel t x))
      refine ⟨A.same_edge hnj (hlead ⟨f j.val,hd⟩).symm,?_⟩
      have hd₁ : ∃ i ∈ R, A.atLevel t x = A.atLevel i x := ⟨t,ht,rfl⟩
      have hd₂ : ¬ ∃ i ∈ R, A.atLevel j.val x = A.atLevel i x := by
        rintro ⟨i,hi,he⟩
        have hji : j.val=i := Subtype.ext (congrArg Sigma.fst he)
        exact hj (hji.symm ▸ hi)
      unfold orient
      split
      · change (if j.val.val = A.base ∨ ∃ i ∈ R, A.atLevel j.val x = A.atLevel i x
          then t.val else j.val.val) = _
        simp only [hne,hd₂,or_self,ite_false]
      · change (if t.val = A.base ∨ ∃ i ∈ R, A.atLevel t x = A.atLevel i x
          then j.val.val else t.val) = _
        rw [if_pos (Or.inr hd₁)]
  choose edge he hpr using hh
  have hInj : Function.Injective edge := fun i j h =>
    Subtype.ext (Subtype.ext ((hpr i).symm.trans ((congrArg pr h).trans (hpr j))))
  have hcard := Fintype.card_le_of_injective
    (fun j : S => (⟨edge j,he j⟩ : ↥(A.filtered w x)))
    (fun i j h => hInj (congrArg Subtype.val h))
  rwa [Fintype.card_coe,Fintype.card_coe,hS] at hcard

lemma sum_bucket (w : H.V → Fin q) :
    (univ.biUnion (A.filtered w)).card = ∑ x : A.X, (A.filtered w x).card := by
  classical
  apply card_biUnion
  intro x _ y _ hxy
  apply disjoint_left.2
  intro e he he'
  exact hxy (Fin.ext ((mem_filter.1 he).2.symm.trans (mem_filter.1 he').2))

lemma bucket_subset (w : H.V → Fin q) :
    univ.biUnion (A.filtered w) ⊆ H.clash H.W B w := by
  classical
  intro e he
  obtain ⟨x,_,hx⟩ := mem_biUnion.1 he
  exact (mem_filter.1 hx).1

lemma local_bound {w : H.V → Fin q} {P : Finset (Fin q)}
    (hP : B.card=P.card) (hp : ∀ v : H.V, v.1 ∈ B → w v ∈ P) (x : A.X) :
    (A.forbidden w x).card-1 ≤ (A.filtered w x).card := by
  have hsub : A.appeared w P x ⊆ P \ A.forbidden w x := inter_subset_right
  have he := card_le_card hsub
  have hb := A.local_count w P hp x
  have hd := card_le_card (A.forbidden_subset hp x)
  rw [card_sdiff_of_subset (A.forbidden_subset hp x)] at he
  rw [Fintype.card_coe,card_erase_of_mem A.base_mem,hP] at hb
  omega

lemma all_appear {w : H.V → Fin q} {P : Finset (Fin q)}
    (hP : B.card=P.card) (hp : ∀ v : H.V, v.1 ∈ B → w v ∈ P)
    (x : A.X) (hS : 0 < (A.forbidden w x).card)
    (hC : (A.filtered w x).card ≤ (A.forbidden w x).card-1) :
    P \ A.forbidden w x ⊆ (univ : Finset A.Q).image (fun j => w (A.atLevel j x)) := by
  have hb := A.local_count w P hp x
  rw [Fintype.card_coe,card_erase_of_mem A.base_mem,hP] at hb
  have hN := card_le_card (A.forbidden_subset hp x)
  have hm : P \ A.forbidden w x = A.appeared w P x := by
    symm
    apply eq_of_subset_of_card_le inter_subset_right
    change (P \ A.forbidden w x).card ≤ (A.appeared w P x).card
    rw [card_sdiff_of_subset (A.forbidden_subset hp x)]
    omega
  rw [hm]
  exact inter_subset_left

lemma forbidden_pos (w : H.V → Fin q) (x : A.X) : 0 < (A.forbidden w x).card :=
  card_pos.2 ⟨_,mem_image_of_mem _ (H.window_zero rfl : x ∈ _)⟩

lemma no_cross {w : H.V → Fin q}
    (hb : H.clash H.W B w = univ.biUnion (A.filtered w))
    {x y : A.X} {i j : A.Q} (hne : i ≠ j)
    (hadj : x.val+1=y.val ∨ y.val+1=x.val) : w (A.atLevel i x) ≠ w (A.atLevel j y) := by
  classical
  intro hc
  let u := A.atLevel i x
  let v := A.atLevel j y
  have hi : i.val ≠ A.base := (mem_erase.1 i.property).1
  have hj : j.val ≠ A.base := (mem_erase.1 j.property).1
  have he := H.orient_close (u := u) (v := v) (fun hh => hne (Subtype.ext hh))
    (x.isLt.trans_le (H.size_le_key (A.least _ j.property)))
    (y.isLt.trans_le (H.size_le_key (A.least _ i.property))) (Or.inr hadj)
  have hm (e : H.EType) (h : e ∈ H.clash H.W B w) :
      A.bucket e < H.size A.base := by
    rw [hb] at h
    obtain ⟨z,_,hz⟩ := mem_biUnion.1 h
    rw [(mem_filter.1 hz).2]
    exact z.isLt
  have hne' : x.val ≠ y.val := by omega
  unfold orient at he
  split at he
  · have hh := hm (u,v) (mem_filter.2 ⟨he,mem_of_mem_erase i.property,mem_of_mem_erase j.property,hc⟩)
    simp [u,v,bucket,atLevel,vert,hi,hne'] at hh
  · have hh := hm (v,u) (mem_filter.2 ⟨he,mem_of_mem_erase j.property,mem_of_mem_erase i.property,hc.symm⟩)
    simp [u,v,bucket,atLevel,vert,hj,Ne.symm hne'] at hh

lemma anchor_hits {w : H.V → Fin q} (x : A.X) (j : A.Q) :
    ((window H.k x).filter (fun y => w (A.root y) = w (A.atLevel j x))).card ≤ (A.filtered w x).card := by
  classical
  let enc (y : A.X) : H.EType := (A.root y,A.atLevel j x)
  apply card_le_card_of_injOn enc
  · intro y hy
    exact A.root_edge (mem_filter.1 hy).1 (mem_filter.1 hy).2
  · intro y _ z _ he
    apply Fin.ext
    exact congrArg (fun e : H.EType => e.1.2.val) he

lemma no_duplicates {w : H.V → Fin q} {P : Finset (Fin q)} {c d : Fin q}
    (hP : B.card=P.card) (hp : ∀ v : H.V, v.1 ∈ B → w v ∈ P)
    (hFor : ∀ x, A.forbidden w x ⊆ {c,d})
    (hL : ∀ x, (A.filtered w x).card = (A.forbidden w x).card-1)
    (hb : H.clash H.W B w = univ.biUnion (A.filtered w)) :
    ∀ x, Function.Injective (fun j : A.Q => w (A.atLevel j x)) := by
  classical
  intro x i j he
  by_contra hn
  have hh := A.same_edge hn he
  have hc := card_pos.2 ⟨_,hh⟩
  have hF := hL x
  have ht := card_le_card (hFor x)
  have ht' : ({c,d} : Finset (Fin q)).card ≤ 2 := by
    simpa only [card_singleton] using card_insert_le c ({d} : Finset (Fin q))
  have hfor : (A.forbidden w x).card = 2 := by omega
  have hperm : A.forbidden w x = {c,d} := eq_of_subset_of_card_le (hFor x) (by omega)
  let t := w (A.atLevel i x)
  have hNot : t ∉ A.forbidden w x := by
    intro h
    obtain ⟨z,hz,hz'⟩ := mem_image.1 h
    have hroot := A.root_edge (j := i) hz hz'
    have hne : (A.root z,A.atLevel i x) ≠ H.orient (A.atLevel i x) (A.atLevel j x) := by
      intro hh'
      have he' := congrArg (fun e : H.EType => e.1.1) hh'
      have hi := (mem_erase.1 i.property).1
      have hj := (mem_erase.1 j.property).1
      unfold orient at he'
      split at he'
      · exact hi he'.symm
      · exact hj he'.symm
    have htwo := card_le_card (show ({_,_} : Finset H.EType) ⊆ A.filtered w x from
      insert_subset_iff.2 ⟨hroot,singleton_subset_iff.2 hh⟩)
    rw [card_pair hne] at htwo
    omega
  let y : A.X := if h : x.val+1 < H.size A.base then ⟨x.val+1,h⟩ else ⟨x.val-1,by have := x.isLt; omega⟩
  have hadj : x.val+1=y.val ∨ y.val+1=x.val := by
    have hk := H.minK
    have hs := H.minSize A.base
    unfold y
    split
    · exact Or.inl rfl
    · right
      change x.val-1+1=x.val
      omega
  have hya : t ∈ P \ A.forbidden w y := mem_sdiff.2
    ⟨hp _ (mem_of_mem_erase i.property),fun h => hNot (hperm.symm ▸ hFor y h)⟩
  obtain ⟨l,_,hl⟩ := mem_image.1 (A.all_appear hP hp y (A.forbidden_pos _ _) (hL y).le hya)
  by_cases hz : i=l
  · exact A.no_cross hb (fun h => hn (hz.trans h.symm)) hadj (he.symm.trans hl.symm)
  · exact A.no_cross hb hz hadj hl.symm

lemma nonconstant {w : H.V → Fin q} {P : Finset (Fin q)}
    (hP : B.card=P.card) (hp : ∀ v : H.V, v.1 ∈ B → w v ∈ P)
    (hn : ¬ ∃ c, ∀ x, w (A.root x)=c) (hC : (H.clash H.W B w).card ≤ H.k) :
    ∃ c d x₀, w (A.root x₀)=d ∧ c ∈ P ∧
      (∀ v : H.V, v.1 ∈ B.erase A.base → w v ≠ c) ∧
      (H.clash H.W (B.erase A.base) w = ∅) ∧
      (H.clash H.W B w).card=H.k ∧
      ∀ e ∈ H.clash H.W B w, e.1=A.root x₀ ∧ w e.2=d := by
  classical
  let f := w ∘ A.root
  let D := A.forbidden w
  let L := A.filtered w
  let M := H.clash H.W B w
  change M.card ≤ H.k at hC
  have hs : (∑ x : A.X, ((D x).card-1)) ≤ ∑ x : A.X, (L x).card :=
    sum_le_sum (fun x _ => A.local_bound hP hp x)
  have hu : (∑ x : A.X, (L x).card) ≤ M.card := by
    rw [← A.sum_bucket w]
    exact card_le_card (A.bucket_subset w)
  obtain ⟨he,ht,c,d,hcd,hColors,hsplit⟩ :=
    palette_profile H.minK (H.minSize A.base) f hn ((hs.trans hu).trans hC)
  change (∑ x : A.X, ((D x).card-1))=H.k at he
  have hM : M.card=H.k := by omega
  have hUnion : M = univ.biUnion L := by
    symm
    apply eq_of_subset_of_card_le (A.bucket_subset w)
    rw [A.sum_bucket w]
    exact hM.le.trans (he ▸ hs)
  have hL (x : A.X) : (L x).card = (D x).card-1 := by
    apply le_antisymm _ (A.local_bound hP hp x)
    by_contra! hx
    have hh := sum_lt_sum (s := (univ : Finset A.X))
      (fun y _ => A.local_bound hP hp y) ⟨x,mem_univ _,hx⟩
    change (∑ x : A.X, ((D x).card-1)) < (∑ x : A.X, (L x).card) at hh
    omega
  have hFor (x : A.X) : D x ⊆ {c,d} := by
    intro p h
    obtain ⟨y,hy,rfl⟩ := mem_image.1 h
    exact mem_insert.2 ((hColors y).imp id (mem_singleton.2))
  have hUniq := A.no_duplicates hP hp hFor hL hUnion
  have found (x : A.X) (h : (D x).card = 2) : ∃ j : A.Q, w (A.atLevel j x) ∈ D x := by
    by_contra! hno
    have hc : ((univ : Finset A.Q).image (fun j => w (A.atLevel j x))).card ≤ (P \ D x).card := by
      apply card_le_card
      intro p hp'
      obtain ⟨j,_,rfl⟩ := mem_image.1 hp'
      exact mem_sdiff.2 ⟨hp _ (mem_of_mem_erase j.property),hno j⟩
    rw [card_image_of_injective _ (hUniq x),card_univ,Fintype.card_coe,
      card_erase_of_mem A.base_mem,hP, card_sdiff_of_subset (A.forbidden_subset hp x),h] at hc
    have hn := card_le_card (A.forbidden_subset hp x)
    change (D x).card ≤ P.card at hn
    omega
  have hRare : ∃ c d : Fin q, c≠d ∧ (∀ x, f x=c ∨ f x=d) ∧
      ∃ x₀, ∀ x, f x=d ↔ x=x₀ := by
    rcases hsplit with h|⟨z,hz⟩
    · let r : A.X := ⟨0, by have := H.minK; have := H.minSize A.base; omega⟩
      have hW : window H.k r = univ := eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_univ,Fintype.card_fin,window_card _ (H.minSize A.base),h])
      have h₂ : (D r).card=2 := by
        have hpos := A.forbidden_pos w r
        change 0 < (D r).card at hpos
        have hn₁ : (D r).card ≠ 1 := by
          intro hh
          obtain ⟨p,hp'⟩ := card_eq_one.1 hh
          apply hn
          refine ⟨p,fun x => mem_singleton.1 (hp' ▸ ?_)⟩
          change w (A.root x) ∈ (window H.k r).image f
          rw [hW]
          exact mem_image_of_mem _ (mem_univ x)
        have h₂ := ht r
        change (D r).card ≤ 2 at h₂
        omega
      obtain ⟨j,hj⟩ := found r h₂
      let t := w (A.atLevel j r)
      have hhit := A.anchor_hits (w := w) r j
      rw [hW,hL r,h₂] at hhit
      have hex : (univ.filter (fun x : A.X => f x=t)).card=1 := by
        obtain ⟨y,hy,hy'⟩ := mem_image.1 hj
        have hpos : 0 < (univ.filter (fun x : A.X => f x=t)).card :=
          card_pos.2 ⟨y,mem_filter.2 ⟨mem_univ _,hy'⟩⟩
        change (univ.filter (fun x : A.X => f x=t)).card ≤ 2-1 at hhit
        omega
      obtain ⟨y,heq⟩ := card_eq_one.1 hex
      have huni (x : A.X) : f x=t ↔ x=y := by
        have hh₁ : x ∈ univ.filter (fun x : A.X => f x=t) ↔ f x=t := by simp
        rw [heq,mem_singleton] at hh₁
        exact hh₁.symm
      have hct : t=c ∨ t=d := by
        exact (hColors y).imp (fun e => ((huni y).2 rfl).symm.trans e)
          (fun e => ((huni y).2 rfl).symm.trans e)
      rcases hct with hh|hh
      · exact ⟨d,t,fun h => hcd (hh.symm.trans h.symm),
          fun x => Or.symm ((hColors x).imp (fun e => e.trans hh.symm) id),y,huni⟩
      · exact ⟨c,t,fun h => hcd (h.trans hh),fun x => (hColors x).imp id (fun e => e.trans hh.symm),y,huni⟩
    · exact ⟨c,d,hcd,hColors,z,hz⟩
  obtain ⟨c',d',hne,hColors',x₀,hSingle⟩ := hRare
  have hMaj (x : A.X) : ∀ T : Finset A.X, T.card=H.k →
      H.k-1 ≤ (T.filter (fun y => f y=c')).card := by
    intro T hT
    have hsome : T.filter (fun y => ¬ f y=c') ⊆ {x₀} := by
      intro y hy
      exact mem_singleton.2 ((hSingle _).1 ((hColors' y).resolve_left (mem_filter.1 hy).2))
    have hle := card_le_card hsome
    have hh := card_filter_add_card_filter_not (s := T) (p := fun y => f y=c')
    rw [card_singleton] at hle
    omega
  have hP' : c' ∈ P := by
    let T : Finset A.X := window H.k x₀
    have hh := hMaj x₀ T (window_card _ (H.minSize A.base) _)
    obtain ⟨x,hx⟩ := card_pos.1 (show 0 < (T.filter (fun y => f y=c')).card by
      have := H.minK; omega)
    rw [← (mem_filter.1 hx).2]
    exact hp _ A.base_mem
  have hInside (e : H.EType) (h : e ∈ M) : A.bucket e < H.size A.base := by
    rw [hUnion] at h
    obtain ⟨x,_,hx⟩ := mem_biUnion.1 h
    rw [(mem_filter.1 hx).2]
    exact x.isLt
  have eqLevel (v : H.V) (hv : v.1 ∈ B.erase A.base) (x : A.X) (he : x.val = v.2.val) :
      A.atLevel ⟨v.1,hv⟩ x = v := by
    obtain ⟨p,y⟩ := v
    apply congrArg (Sigma.mk p)
    exact Fin.ext he
  have hAvoid (v : H.V) (hv : v.1 ∈ B.erase A.base) : w v ≠ c' := by
    intro h
    by_cases hv' : v.2.val < H.size A.base
    · let x : A.X := ⟨v.2.val,hv'⟩
      let j : A.Q := ⟨v.1,hv⟩
      have hvx : A.atLevel j x=v := by cases v; rfl
      have hh := A.anchor_hits (w := w) x j
      rw [hvx,h,hL x] at hh
      have hm := hMaj x _ (window_card _ (H.minSize A.base) x)
      change H.k-1 ≤ ((window H.k x).filter (fun y => w (A.root y)=c')).card at hm
      have h₂ := ht x
      change (D x).card ≤ 2 at h₂
      have := H.minK
      omega
    · let T := H.bundle A.base v.2.val
      have hh := hMaj x₀ T (H.bundle_card _ _)
      obtain ⟨y,hy⟩ := card_pos.1 (show 0 < (T.filter (fun y => f y=c')).card by
        have := H.minK; omega)
      have hy' := mem_filter.1 hy
      have he' := (H.mem_W (u := A.root y) (v := v)).2 ⟨A.least _ hv,hy'.1⟩
      have hn' := hInside _ (mem_filter.2 ⟨he',A.base_mem,mem_of_mem_erase hv,hy'.2.trans h.symm⟩)
      exact hv' (by simpa [bucket,root] using hn')
  have hOut (e : H.EType) (h : e ∈ M) : e.1.1=A.base := by
    by_contra hk
    obtain ⟨he',hu',hv',hc⟩ := mem_filter.1 h
    have kr := (H.mem_W.1 (show (e.1,e.2) ∈ H.W from he')).1
    have hvn : e.2.1 ≠ A.base := by
      intro heq
      rw [heq] at kr
      apply (A.least _ (mem_erase.2 ⟨hk,hu'⟩)).not_gt kr
    have hb := hInside _ h
    simp only [bucket,hk,ite_false] at hb
    split at hb
    · rename_i eq
      let x : A.X := ⟨e.1.2.val,hb⟩
      let i : A.Q := ⟨e.1.1,mem_erase.2 ⟨hk,hu'⟩⟩
      let j : A.Q := ⟨e.2.1,mem_erase.2 ⟨hvn,hv'⟩⟩
      have hi : A.atLevel i x=e.1 := eqLevel _ _ _ rfl
      have hj : A.atLevel j x=e.2 := eqLevel _ _ _ eq
      have heq := hUniq x (show w (A.atLevel i x)=w (A.atLevel j x) by rw [hi,hj]; exact hc)
      exact kr.ne (congrArg (fun t : A.Q => H.key t.val) heq)
    · exact (lt_irrefl _) hb
  refine ⟨c',d',x₀,(hSingle _).2 rfl,hP',hAvoid,?_,hM,?_⟩
  · apply eq_empty_iff_forall_notMem.2
    intro e he'
    obtain ⟨hh,hu',hv',hc⟩ := mem_filter.1 he'
    exact (mem_erase.1 hu').1 (hOut _ (mem_filter.2 ⟨hh,mem_of_mem_erase hu',mem_of_mem_erase hv',hc⟩))
  · intro e he'
    have hb := hOut _ he'
    obtain ⟨he'',hu',hv',hc⟩ := mem_filter.1 he'
    have hvn : e.2.1 ≠ A.base := by
      have hh := (H.mem_W.1 (show (e.1,e.2) ∈ H.W from he'')).1.ne
      rw [hb] at hh
      exact fun heq => hh (by rw [heq])
    obtain ⟨u,v⟩ := e
    obtain ⟨i,x⟩ := u
    change i=A.base at hb
    subst i
    have hm : f x=d' := (hColors' x).resolve_left (fun heq =>
      hAvoid v (mem_erase.2 ⟨hvn,hv'⟩) (hc.symm.trans heq))
    exact ⟨congrArg A.root ((hSingle _).1 hm),hc.symm.trans hm⟩

end Anchor

def aligned (B : Finset (Fin q)) (w : H.V → Fin q) :=
  ∀ u v : H.V, u.1 ∈ B → v.1 ∈ B → (w u=w v ↔ u.1=v.1)

lemma rigid (B P : Finset (Fin q)) (w : H.V → Fin q) (hP : B.card=P.card)
    (hp : ∀ u : H.V, u.1 ∈ B → w u ∈ P) (hC : (H.clash H.W B w).card ≤ H.k) :
    H.aligned B w ∨ ∃ v j, (H.star H.W v j).card=H.k ∧
      H.clash H.W B w = H.star H.W v j := by
  classical
  induction B using Finset.strongInductionOn generalizing P
  next B ih =>
    by_cases hB : B.Nonempty
    · obtain ⟨i,hi,hleast⟩ := H.first hB
      let A : H.Anchor B := ⟨i,hi,hleast⟩
      let R := B.erase i
      let M := H.clash H.W B w
      have subR : R ⊂ B := erase_ssubset hi
      have subM : H.clash H.W R w ⊆ M := by
        intro e he
        obtain ⟨h,h₁,h₂,h₃⟩ := mem_filter.1 he
        exact mem_filter.2 ⟨h,mem_of_mem_erase h₁,mem_of_mem_erase h₂,h₃⟩
      have recurse (c : Fin q) (hc : c∈P)
          (hn : ∀ v : H.V, v.1 ∈ R → w v ≠ c) :
          H.aligned R w ∨ ∃ v j, (H.star H.W v j).card=H.k ∧
            H.clash H.W R w = H.star H.W v j := by
        apply ih R subR (P.erase c)
        · rw [card_erase_of_mem hi,card_erase_of_mem hc,hP]
        · intro u hu
          exact mem_erase.2 ⟨hn _ hu,hp _ (mem_of_mem_erase hu)⟩
        · exact (card_le_card subM).trans hC
      by_cases hc : ∃ c, ∀ x, w (A.root x)=c
      · obtain ⟨c,hc⟩ := hc
        have hConst (u : H.V) (hu : u.1=i) : w u=c := by
          obtain ⟨j,x⟩ := u
          change j=i at hu
          subst j
          exact hc x
        have hcp : c ∈ P := by
          let x : A.X := ⟨0,by change 0 < H.size i; have := H.minK; have := H.minSize i; omega⟩
          exact hc x ▸ hp _ hi
        by_cases hx : ∃ v : H.V, v.1 ∈ R ∧ w v=c
        · obtain ⟨v,hv,heq⟩ := hx
          right
          have hj := hleast _ hv
          refine ⟨v,i,H.one_star hj,?_⟩
          symm
          apply eq_of_subset_of_card_le ?_ (hC.trans (H.one_star hj).ge)
          intro e he
          obtain ⟨h,he'⟩ := mem_filter.1 he
          apply mem_filter.2
          refine ⟨h,?_⟩
          rcases he' with ⟨ha,hb⟩|⟨ha,hb⟩
          · have hr := (H.mem_W.1 (show (e.1,e.2) ∈ H.W from h)).1
            rw [ha,hb] at hr
            exact (hj.not_gt hr).elim
          · exact ⟨hb.symm ▸ hi,ha.symm ▸ mem_of_mem_erase hv,(hConst _ hb).trans (ha.symm ▸ heq.symm)⟩
        · push Not at hx
          have hEq : M = H.clash H.W R w := by
            apply Subset.antisymm ?_ subM
            intro e he
            obtain ⟨h,h₁,h₂,hcol⟩ := mem_filter.1 he
            have hne := (H.mem_W.1 (show (e.1,e.2) ∈ H.W from h)).1.ne
            have H₁ : e.1.1 ≠ i := by
              intro heq
              have h₂' : e.2.1 ≠ i := fun t => hne (by rw [heq,t])
              exact hx _ (mem_erase.2 ⟨h₂',h₂⟩) (hcol.symm.trans (hConst _ heq))
            have H₂ : e.2.1 ≠ i := fun heq =>
              hx _ (mem_erase.2 ⟨H₁,h₁⟩) (hcol.trans (hConst _ heq))
            exact mem_filter.2 ⟨h,mem_erase.2 ⟨H₁,h₁⟩,mem_erase.2 ⟨H₂,h₂⟩,hcol⟩
          rcases recurse c hcp hx with ha|⟨v,j,hS,hEq'⟩
          · left
            intro u v hu hv
            by_cases h1 : u.1=i <;> by_cases h2 : v.1=i
            · simp [hConst _ h1,hConst _ h2,h1,h2]
            · simp [hConst _ h1,h1,Ne.symm h2,Ne.symm (hx _ (mem_erase.2 ⟨h2,hv⟩))]
            · simp [hConst _ h2,h2,h1,hx _ (mem_erase.2 ⟨h1,hu⟩)]
            · exact ha _ _ (mem_erase.2 ⟨h1,hu⟩) (mem_erase.2 ⟨h2,hv⟩)
          · exact Or.inr ⟨v,j,hS,hEq.trans hEq'⟩
      · obtain ⟨c,d,x,hd,hcp,hn,hzero,hcard,hshape⟩ := A.nonconstant hP hp hc hC
        have ha : H.aligned R w := by
          rcases recurse c hcp hn with ha|⟨v,j,hS,he⟩
          · exact ha
          · rw [hzero] at he
            rw [← he,card_empty] at hS
            have := H.minK
            omega
        obtain ⟨e,he⟩ := card_pos.1 (show 0<M.card by
          change M.card=H.k at hcard
          have := H.minK
          omega)
        let j := e.2.1
        let v := A.root x
        have hv : v.1=i := rfl
        have he₁ := (hshape e he).1
        have hd' := (hshape e he).2
        have hj : j ∈ R := by
          obtain ⟨h,_,h₂,_⟩ := mem_filter.1 he
          have hh := (H.mem_W.1 (show (e.1,e.2) ∈ H.W from h)).1
          rw [he₁] at hh
          exact mem_erase.2 ⟨fun hs => hh.ne (congrArg H.key hs.symm),h₂⟩
        have hEq : M = H.star H.W v j := by
          ext p
          rw [star,mem_filter]
          constructor
          · intro hp'
            obtain ⟨h,h₁,h₂,h₃⟩ := mem_filter.1 hp'
            obtain ⟨h₁',h₂'⟩ := hshape _ hp'
            have hh := (H.mem_W.1 (show (p.1,p.2) ∈ H.W from h)).1
            rw [h₁'] at hh
            have hj' : p.2.1 ∈ R :=
              mem_erase.2 ⟨fun hEq => hh.ne (congrArg H.key hEq.symm),h₂⟩
            exact ⟨h,Or.inl ⟨h₁',(ha _ _ hj' hj).1 (h₂'.trans hd'.symm)⟩⟩
          · rintro ⟨h,⟨h₁',h₂'⟩|⟨h₁',h₂'⟩⟩
            · have hj' : p.2.1 ∈ R := h₂'.symm ▸ hj
              have hw' := (ha _ _ hj' hj).2 h₂'
              have hd₀ : w v=d := hd
              exact mem_filter.2 ⟨h,h₁'.symm ▸ hi,mem_of_mem_erase hj',
                (h₁'.symm ▸ hd₀).trans (hd'.symm.trans hw'.symm)⟩
            · have hh := (H.mem_W.1 (show (p.1,p.2) ∈ H.W from h)).1
              rw [h₁',h₂'] at hh
              exact ((hleast _ hj).not_gt hh).elim
        exact Or.inr ⟨v,j,hEq ▸ hcard,hEq⟩
    · left
      rw [not_nonempty_iff_eq_empty.1 hB]
      simp [aligned]

def Oriented (E : Finset H.EType) :=
  ∀ e ∈ E, H.key e.1.1 < H.key e.2.1

def pairs : Finset (Fin q × Fin q) := univ.filter (fun p => H.key p.1 < H.key p.2)

def pairEdges (E : Finset H.EType) (p : Fin q × Fin q) :=
  E.filter (fun e => (e.1.1,e.2.1)=p)

def side (i : Fin q) : Finset H.V := univ.filter (fun v => v.1=i)

lemma side_card (i : Fin q) : (H.side i).card = H.size i := by
  let g (x : Fin (H.size i)) : H.V := ⟨i,x⟩
  have he : H.side i = univ.image g := by
    ext v
    simp only [side,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · obtain ⟨j,x⟩ := v
      intro e
      change j=i at e
      subst j
      exact ⟨x,rfl⟩
    · rintro ⟨x,h⟩
      rw [← h]
  have hg : Function.Injective g := fun x y h => by simpa [g] using h
  rw [he,card_image_of_injective _ hg,card_univ,Fintype.card_fin]

lemma section_sum {E : Finset H.EType} (hE : H.Oriented E) :
    E.card = ∑ p ∈ H.pairs, (H.pairEdges E p).card := by
  apply card_eq_sum_card_fiberwise
  intro e he
  exact mem_filter.2 ⟨mem_univ _,hE _ he⟩

lemma star_left {E : Finset H.EType} (hE : H.Oriented E) {i j : Fin q}
    (h : H.key i < H.key j) {v : H.V} (hv : v ∈ H.side i) :
    H.star E v j = (H.pairEdges E (i,j)).filter (fun e => e.1=v) := by
  have hi := (mem_filter.1 hv).2
  ext e
  simp only [star,pairEdges,mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨he,⟨ha,hb⟩|⟨ha,hb⟩⟩
    · exact ⟨⟨he,ha.symm ▸ hi,hb⟩,ha⟩
    · have ht := hE _ he
      rw [ha,hi,hb] at ht
      exact (h.not_gt ht).elim
  · rintro ⟨⟨he,ha,hb⟩,hc⟩
    exact ⟨he,Or.inl ⟨hc,hb⟩⟩

lemma star_right {E : Finset H.EType} (hE : H.Oriented E) {i j : Fin q}
    (h : H.key i < H.key j) {v : H.V} (hv : v ∈ H.side j) :
    H.star E v i = (H.pairEdges E (i,j)).filter (fun e => e.2=v) := by
  have hj := (mem_filter.1 hv).2
  ext e
  simp only [star,pairEdges,mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨he,⟨ha,hb⟩|⟨ha,hb⟩⟩
    · have ht := hE _ he
      rw [ha,hj,hb] at ht
      exact (h.not_gt ht).elim
    · exact ⟨⟨he,hb,ha.symm ▸ hj⟩,ha⟩
  · rintro ⟨⟨he,ha,hb⟩,hc⟩
    exact ⟨he,Or.inr ⟨hc,ha⟩⟩

lemma sum_left {E : Finset H.EType} (hE : H.Oriented E) {i j : Fin q} (h : H.key i < H.key j) :
    (H.pairEdges E (i,j)).card = ∑ v ∈ H.side i, (H.star E v j).card := by
  rw [card_eq_sum_card_fiberwise (s := H.pairEdges E (i,j)) (t := H.side i) (f := Prod.fst)
    (fun e he => mem_filter.2 ⟨mem_univ _,(Prod.mk.inj ((mem_filter.1 he).2)).1⟩)]
  exact sum_congr rfl (fun v hv => congrArg card (H.star_left hE h hv).symm)

lemma sum_right {E : Finset H.EType} (hE : H.Oriented E) {i j : Fin q} (h : H.key i < H.key j) :
    (H.pairEdges E (i,j)).card = ∑ v ∈ H.side j, (H.star E v i).card := by
  rw [card_eq_sum_card_fiberwise (s := H.pairEdges E (i,j)) (t := H.side j) (f := Prod.snd)
    (fun e he => mem_filter.2 ⟨mem_univ _,(Prod.mk.inj ((mem_filter.1 he).2)).2⟩)]
  exact sum_congr rfl (fun v hv => congrArg card (H.star_right hE h hv).symm)

def wrong (w : H.V → Fin q) := ¬ ∃ g : Equiv.Perm (Fin q), ∀ v, w v=g v.1

noncomputable def fails (E : Finset H.EType) : Finset (Finset H.EType) := by
  classical
  exact (E.powersetCard H.k).filter (fun F => ∃ w, H.wrong w ∧ H.clash E univ w ⊆ F)

lemma recolor (E : Finset H.EType) (hE : H.Oriented E) {v : H.V} {j : Fin q} (h : v.1 ≠ j) :
    ∃ w, H.wrong w ∧ H.clash E univ w = H.star E v j := by
  classical
  let w (u : H.V) := if u=v then j else u.1
  refine ⟨w,?_,?_⟩
  · rintro ⟨g,hg⟩
    obtain ⟨i,x⟩ := v
    have hs : 2 ≤ H.size i := by have := H.minK; have := H.minSize i; omega
    let y : Fin (H.size i) := if x.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hxy : y ≠ x := by
      intro e
      have ee := congrArg Fin.val e
      unfold y at ee
      split at ee <;> simp only [] at ee <;> omega
    have hy : (⟨i,y⟩ : H.V) ≠ ⟨i,x⟩ := by simpa
    have h₁ := hg (⟨i,x⟩ : H.V)
    have h₂ := hg (⟨i,y⟩ : H.V)
    simp only [w,ite_true] at h₁
    simp only [w,hy,ite_false] at h₂
    exact h (h₂.trans h₁.symm)
  · ext e
    simp only [clash,star,mem_filter,mem_univ,true_and]
    by_cases hx : e.1=v <;> by_cases hy : e.2=v
    · refine ⟨fun hh => ?_, fun hh => ?_⟩ <;>
        exfalso <;> have hlt := hE _ hh.1 <;> rw [hx,hy] at hlt <;> exact (lt_irrefl _) hlt
    · simp only [w,hx,hy,ite_true,ite_false,true_and,false_and,or_false]
      exact and_congr_right (fun _ => eq_comm)
    · simp [w,hx,hy]
    · simp only [w,hx,hy,ite_false,false_and,or_self,and_false,iff_false]
      exact fun h => (hE _ h.1).ne (congrArg H.key h.2)

lemma minimum_degree {E : Finset H.EType} (hE : H.Oriented E)
    (hr : ∀ w, H.wrong w → H.k ≤ (H.clash E univ w).card) :
    ∀ v j, v.1 ≠ j → H.k ≤ (H.star E v j).card := by
  intro v j hn
  obtain ⟨w,hw,he⟩ := H.recolor E hE hn
  exact he ▸ hr w hw

def critical (E : Finset H.EType) : Finset (H.V × Fin q) :=
  univ.filter (fun p => (H.star E p.1 p.2).card=H.k)

lemma critical_ne {E : Finset H.EType} (hE : H.Oriented E) {v : H.V} {j : Fin q}
    (h : (v,j) ∈ H.critical E) : v.1 ≠ j := by
  intro eq
  have he : H.star E v j = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro e he
    obtain ⟨hm,hn⟩ := mem_filter.1 he
    have hlt := hE _ hm
    rcases hn with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
      rw [ha,hb,eq] at hlt <;> exact (lt_irrefl _) hlt
  have hc := (mem_filter.1 h).2
  change (H.star E v j).card=H.k at hc
  rw [he,card_empty] at hc
  have := H.minK
  omega

lemma star_inj {E : Finset H.EType} (hE : H.Oriented E) :
    Set.InjOn (fun p : H.V × Fin q => H.star E p.1 p.2) (H.critical E : Set _) := by
  intro ⟨v,i⟩ hv ⟨u,j⟩ hu hEq
  change H.star E v i = H.star E u j at hEq
  have hcard : (H.star E v i).card=H.k := (mem_filter.1 hv).2
  have hk := H.minK
  by_cases he : v=u
  · subst u
    obtain ⟨e,he⟩ := card_pos.1 (show 0 < (H.star E v i).card by omega)
    have he' := hEq ▸ he
    obtain ⟨hE',hh⟩ := mem_filter.1 he
    have hn : e.1 ≠ e.2 := fun eq => (hE _ hE').ne (congrArg (fun v : H.V => H.key v.1) eq)
    have hh' := (mem_filter.1 he').2
    have h : i=j := by
      rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hh' with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
      · exact h₂.symm.trans h₄
      · exact (hn (h₁.trans h₃.symm)).elim
      · exact (hn (h₃.trans h₁.symm)).elim
      · exact h₂.symm.trans h₄
    exact Prod.ext rfl h
  · exfalso
    have hf : H.star E v i ⊆ {H.orient v u} := by
      intro e he'
      have hother : e ∈ H.star E u j := hEq ▸ he'
      obtain ⟨he',hh⟩ := mem_filter.1 he'
      have hh' := (mem_filter.1 hother).2
      have ht := hE _ he'
      apply mem_singleton.2
      rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hh' with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
      · exact (he (h₁.symm.trans h₃)).elim
      · rw [h₁,h₃] at ht
        have hh : e = (v,u) := Prod.ext h₁ h₃
        rw [hh]
        simp [orient,ht]
      · rw [h₁,h₃] at ht
        have hh : e = (u,v) := Prod.ext h₃ h₁
        rw [hh]
        simp [orient,ht.not_gt]
      · exact (he (h₁.symm.trans h₃)).elim
    have hn := card_le_card hf
    rw [card_singleton] at hn
    omega

lemma crit_fails {E : Finset H.EType} (hE : H.Oriented E) {p : H.V × Fin q}
    (h : p ∈ H.critical E) : H.star E p.1 p.2 ∈ H.fails E := by
  classical
  have hc := (mem_filter.1 h).2
  obtain ⟨w,hw,he⟩ := H.recolor E hE (H.critical_ne hE h)
  have hs : H.star E p.1 p.2 ⊆ E := filter_subset _ _
  have ht : H.clash E univ w ⊆ H.star E p.1 p.2 := by rw [he]
  exact mem_filter.2 ⟨mem_powersetCard.2 ⟨hs,hc⟩,w,hw,ht⟩

lemma crit_le {E : Finset H.EType} (hE : H.Oriented E) :
    (H.critical E).card ≤ (H.fails E).card :=
  card_le_card_of_injOn (fun p => H.star E p.1 p.2)
    (fun _ => H.crit_fails hE) (H.star_inj hE)

def cut (E : Finset H.EType) (i j : Fin q) :=
  (H.side i).filter (fun v => (H.star E v j).card=H.k)

lemma critical_sum {E : Finset H.EType} (hE : H.Oriented E) :
    (H.critical E).card = ∑ p ∈ H.pairs, ((H.cut E p.1 p.2).card+(H.cut E p.2 p.1).card) := by
  classical
  let coord (p : H.V × Fin q) : Fin q × Fin q :=
    if H.key p.1.1 < H.key p.2 then (p.1.1,p.2) else (p.2,p.1.1)
  have incl (p) (hp : p ∈ H.critical E) : coord p ∈ H.pairs := by
    obtain ⟨v,j⟩ := p
    have hn := H.critical_ne hE hp
    rcases lt_or_gt_of_ne (fun h => hn (H.key_inj h)) with h|h
    · simp [coord,pairs,h]
    · simp [coord,pairs,h,h.not_gt]
  rw [card_eq_sum_card_fiberwise (f := coord) incl]
  apply sum_congr rfl
  intro ⟨i,j⟩ hp
  have h := (mem_filter.1 hp).2
  let l := (H.cut E i j).image (fun v => (v,j))
  let r := (H.cut E j i).image (fun v => (v,i))
  have he : (H.critical E).filter (fun p => coord p=(i,j)) = l ∪ r := by
    ext ⟨v,t⟩
    change _ ↔ (v,t) ∈ (H.cut E i j).image (fun v => (v,j)) ∪ (H.cut E j i).image (fun v => (v,i))
    simp only [mem_filter,critical,mem_univ,true_and,mem_union,mem_image,cut,side,Prod.mk.injEq]
    constructor
    · rintro ⟨hc,he⟩
      unfold coord at he
      split at he
      · obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
        exact Or.inl ⟨v,⟨h₁,h₂ ▸ hc⟩,rfl,h₂.symm⟩
      · obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
        exact Or.inr ⟨v,⟨h₂,h₁ ▸ hc⟩,rfl,h₁.symm⟩
    · rintro (⟨u,⟨h₁,hc⟩,rfl,rfl⟩|⟨u,⟨h₁,hc⟩,rfl,rfl⟩)
      · exact ⟨hc,by simp [coord,h₁,h]⟩
      · exact ⟨hc,by simp [coord,h₁,h.not_gt]⟩
  rw [he,card_union_of_disjoint]
  · change l.card+r.card = _
    dsimp [l,r]
    rw [card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he),
      card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)]
  · apply disjoint_left.2
    intro a ha hb
    obtain ⟨v,hv,rfl⟩ := mem_image.1 ha
    obtain ⟨u,hu,he'⟩ := mem_image.1 hb
    exact h.ne (congrArg (fun p : H.V × Fin q => H.key p.2) he')

def price := H.k * H.pairs.sum (fun p => max (H.size p.1) (H.size p.2))

def answer := H.pairs.sum (fun p =>
  let a := min (H.size p.1) (H.size p.2)
  let b := max (H.size p.1) (H.size p.2)
  b + (a - H.k * (b - a)))

lemma exact_sections {E : Finset H.EType} (hE : H.Oriented E) (hPrice : E.card=H.price)
    (hmin : ∀ v j, v.1 ≠ j → H.k ≤ (H.star E v j).card) :
    ∀ p ∈ H.pairs, (H.pairEdges E p).card=H.k*H.size p.2 := by
  classical
  have hLB (p) (hp : p ∈ H.pairs) : H.k*H.size p.2 ≤ (H.pairEdges E p).card := by
    have h := (mem_filter.1 hp).2
    obtain ⟨i,j⟩ := p
    rw [H.sum_right hE h]
    have he : (∑ _v ∈ H.side j, H.k)=H.k*H.size j := by
      rw [sum_const_nat (fun _ _ => rfl),H.side_card,mul_comm]
    rw [← he]
    exact sum_le_sum (fun v hv => hmin _ _ (fun hv' => h.ne (congrArg H.key (hv'.symm.trans (mem_filter.1 hv).2))))
  have hh : ∑ p ∈ H.pairs, H.k*H.size p.2 = E.card := by
    rw [hPrice,price,Finset.mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [max_eq_right (H.size_le_key (mem_filter.1 hp).2)]
  intro p hp
  apply le_antisymm _ (hLB p hp)
  by_contra! hn
  have hf := sum_lt_sum hLB ⟨p,hp,hn⟩
  rw [hh,← H.section_sum hE] at hf
  exact (lt_irrefl _) hf

lemma cut_bounds {E : Finset H.EType} (hE : H.Oriented E)
    (hmin : ∀ v j, v.1 ≠ j → H.k ≤ (H.star E v j).card)
    {i j : Fin q} (h : H.key i < H.key j) (hPrice : (H.pairEdges E (i,j)).card=H.k*H.size j) :
    (H.cut E j i).card=H.size j ∧ H.size i - H.k*(H.size j-H.size i) ≤ (H.cut E i j).card := by
  classical
  have hl (v) (hv : v ∈ H.side i) : H.k ≤ (H.star E v j).card :=
    hmin _ _ (fun e => h.ne (congrArg H.key ((mem_filter.1 hv).2.symm.trans e)))
  have hr (v) (hv : v ∈ H.side j) : H.k ≤ (H.star E v i).card :=
    hmin _ _ (fun e => h.ne (congrArg H.key (e.symm.trans (mem_filter.1 hv).2)))
  constructor
  · have hEq : H.cut E j i=H.side j := by
      apply filter_eq_self.2
      intro v hv
      apply le_antisymm _ (hr v hv)
      by_contra! hbad
      have hsum := sum_lt_sum hr ⟨v,hv,hbad⟩
      rw [sum_const_nat (fun _ _ => rfl),H.side_card,mul_comm,
        ← H.sum_right hE h,hPrice] at hsum
      exact (lt_irrefl _) hsum
    rw [hEq,H.side_card]
  · let S := (H.side i).filter (fun v => (H.star E v j).card ≠ H.k)
    have hsum := sum_le_sum (s := H.side i) (f := fun v => H.k +
      if (H.star E v j).card ≠ H.k then 1 else 0) (g := fun v => (H.star E v j).card)
      (fun v hv => by have := hl v hv; split <;> omega)
    rw [sum_add_distrib,← H.sum_left hE h,hPrice,
      sum_const_nat (fun _ _ => rfl),H.side_card,mul_comm,← card_filter] at hsum
    have hsum' := card_filter_add_card_filter_not (s := H.side i)
      (p := fun v => (H.star E v j).card=H.k)
    change (H.cut E i j).card + S.card = (H.side i).card at hsum'
    change H.k*H.size i+S.card ≤ H.k*H.size j at hsum
    rw [H.side_card] at hsum'
    have hmul : H.k*(H.size j-H.size i)=H.k*H.size j-H.k*H.size i := Nat.mul_sub_left_distrib ..
    rw [hmul]
    omega

lemma lower_count {E : Finset H.EType} (hE : H.Oriented E) (hPrice : E.card=H.price)
    (hRo : ∀ w, H.wrong w → H.k ≤ (H.clash E univ w).card) :
    H.answer ≤ (H.fails E).card := by
  have hmin := H.minimum_degree hE hRo
  apply le_trans _ (H.crit_le hE)
  rw [answer,H.critical_sum hE]
  apply sum_le_sum
  intro p hp
  have h := (mem_filter.1 hp).2
  have ho := H.size_le_key h
  obtain ⟨hr,hl⟩ := H.cut_bounds hE hmin h (H.exact_sections hE hPrice hmin p hp)
  simp only [min_eq_left ho,max_eq_right ho,hr]
  omega

lemma oriented_W : H.Oriented H.W := fun e he => (H.mem_W.1 (show (e.1,e.2) ∈ H.W from he)).1

lemma W_price : H.W.card=H.price := by
  classical
  rw [H.section_sum H.oriented_W,price,Finset.mul_sum]
  apply sum_congr rfl
  intro ⟨i,j⟩ hp
  have h := (mem_filter.1 hp).2
  rw [H.sum_right H.oriented_W h,max_eq_right (H.size_le_key h)]
  trans ∑ _ ∈ H.side j, H.k
  · apply sum_congr rfl
    intro v hv
    have hj := (mem_filter.1 hv).2
    exact H.one_star (hj.symm ▸ h)
  · rw [sum_const_nat (fun _ _ => rfl),H.side_card,mul_comm]

lemma W_aligned_perm {w : H.V → Fin q} (h : H.aligned univ w) :
    ∃ g : Equiv.Perm (Fin q), ∀ v, w v=g v.1 := by
  let u (i : Fin q) : H.V := H.vert i 0 (by have := H.minK; have := H.minSize i; omega)
  have hi : Function.Injective (w ∘ u) := fun i j e => (h _ _ (mem_univ _) (mem_univ _)).1 e
  exact ⟨Equiv.ofBijective (w ∘ u) ⟨hi,Finite.surjective_of_injective hi⟩,
    fun v => (h _ _ (mem_univ _) (mem_univ _)).2 rfl⟩

lemma W_classify {w : H.V → Fin q} (hw : H.wrong w) (hC : (H.clash H.W univ w).card≤H.k) :
    ∃ v j, (H.star H.W v j).card=H.k ∧ H.clash H.W univ w = H.star H.W v j :=
  (H.rigid univ univ w rfl (fun _ _ => mem_univ _) hC).resolve_left (fun ha => hw (H.W_aligned_perm ha))

lemma W_robust : ∀ w, H.wrong w → H.k ≤ (H.clash H.W univ w).card := by
  intro w hw
  by_contra! hn
  obtain ⟨v,j,hs,he⟩ := H.W_classify hw hn.le
  rw [he,hs] at hn
  exact (lt_irrefl _) hn

lemma W_fails : (H.fails H.W).card = (H.critical H.W).card := by
  classical
  apply le_antisymm _ (H.crit_le H.oriented_W)
  let T := (H.critical H.W).image (fun p => H.star H.W p.1 p.2)
  have he : T.card = (H.critical H.W).card := card_image_of_injOn (H.star_inj H.oriented_W)
  rw [← he]
  apply card_le_card
  intro F hF
  obtain ⟨hf,w,hw,hs⟩ := mem_filter.1 hF
  have hcard := (mem_powersetCard.1 hf).2
  obtain ⟨v,j,hd,he'⟩ := H.W_classify hw ((card_le_card hs).trans hcard.le)
  have heq : H.star H.W v j = F := eq_of_subset_of_card_le (he' ▸ hs) (hd.symm ▸ hcard.le)
  exact mem_image.2 ⟨(v,j),mem_filter.2 ⟨mem_univ _,hd⟩,heq⟩

lemma core_degree {i j : Fin q} (h : H.key i < H.key j) (x : Fin (H.size i)) :
    (((H.star H.W ⟨i,x⟩ j).filter (fun e => e.2.2.val < H.size i))).card = H.k := by
  classical
  let y (t : Fin H.k) : Fin (H.size i) := x + cyc t.val - 1
  let v (t : Fin H.k) : H.V := H.vert j (y t).val ((y t).isLt.trans_le (H.size_le_key h))
  let m (t : Fin H.k) : H.EType := (⟨i,x⟩,v t)
  have hInj : Function.Injective m := by
    intro t u he
    have h' := congrArg (fun e : H.EType => e.2.2.val) he
    change (y t).val = (y u).val at h'
    have hEq : cyc t.val = (cyc u.val : Fin (H.size i)) := by
      have hn : y t = y u := Fin.ext h'
      simpa [y] using congrArg (fun v : Fin (H.size i) => v+1) hn
    rw [cyc_lt (t.isLt.trans_le (H.minSize i)),cyc_lt (u.isLt.trans_le (H.minSize i))] at hEq
    exact Fin.ext (congrArg (fun t : Fin (H.size i) => t.val) hEq)
  have hEq : (H.star H.W ⟨i,x⟩ j).filter (fun e => e.2.2.val < H.size i) = univ.image m := by
    ext e
    constructor
    · intro he
      obtain ⟨hmem,h0⟩ := mem_filter.1 he
      obtain ⟨hW, hstar⟩ := mem_filter.1 hmem
      have hlt := (H.mem_W.1 (show (e.1,e.2) ∈ H.W from hW)).1
      have eq : e.1=(⟨i,x⟩ : H.V) ∧ e.2.1=j := by
        rcases hstar with hh|⟨h1,h2⟩
        · exact hh
        · rw [h1,h2] at hlt
          exact (h.not_gt hlt).elim
      obtain ⟨u,t⟩ := e
      obtain ⟨j',z⟩ := t
      obtain ⟨h1,h2⟩ := eq
      change u = ⟨i,x⟩ at h1
      change j'=j at h2
      subst u
      subst j'
      have h0' : z.val < H.size i := h0
      obtain ⟨r,hr,hr'⟩ := window_mem.1 ((H.bundle_mem_of_lt h0').1 (H.mem_W.1 hW).2)
      have hy : y ⟨r,hr⟩ = ⟨z.val,h0'⟩ := by
        change x + cyc r - 1 = _
        change (⟨z.val,h0'⟩ : Fin (H.size i)) + 1 - cyc r = x at hr'
        rw [← hr']
        abel
      refine mem_image.2 ⟨⟨r,hr⟩,mem_univ _,Prod.ext rfl ?_⟩
      apply congrArg (Sigma.mk j)
      exact Fin.ext (congrArg (fun w : Fin (H.size i) => w.val) hy)
    · intro he
      obtain ⟨t,_,rfl⟩ := mem_image.1 he
      refine mem_filter.2 ⟨mem_filter.2 ⟨H.mem_W.2 ⟨h,?_⟩, Or.inl ⟨rfl,rfl⟩⟩,(y t).isLt⟩
      apply (H.bundle_mem_of_lt (y t).isLt).2
      refine window_mem.2 ⟨t.val,t.isLt,?_⟩
      change x + cyc t.val - 1 + 1 - cyc t.val = x
      abel
  rw [hEq,card_image_of_injective _ hInj,card_univ,Fintype.card_fin]

lemma extra_hit {i j : Fin q} (h : H.key i < H.key j) (x : Fin (H.size i)) :
    (∃ e ∈ H.star H.W ⟨i,x⟩ j, H.size i ≤ e.2.2.val) ↔
        x.val < H.k*(H.size j-H.size i) := by
  constructor
  · rintro ⟨⟨u,v⟩,he,hv⟩
    obtain ⟨hw,hh⟩ := mem_filter.1 he
    have hh' : u=(⟨i,x⟩ : H.V) ∧ v.1=j := by
      rcases hh with hh|⟨hh,he⟩
      · exact hh
      · have ht := (H.mem_W.1 hw).1
        change v=⟨i,x⟩ at hh
        change H.key u.1 < H.key v.1 at ht
        change u.1=j at he
        rw [hh,he] at ht
        exact (h.not_gt ht).elim
    obtain ⟨hu,hj⟩ := hh'
    subst u
    have hv' : v.2.val < H.size j := hj ▸ v.2.isLt
    change H.size i ≤ v.2.val at hv
    have hm := (H.mem_W.1 hw).2
    change x ∈ H.bundle i v.2.val at hm
    rw [bundle,dif_neg (not_lt_of_ge hv)] at hm
    obtain ⟨t,ht,heq⟩ := mem_image.1 hm
    have htl := mem_range.1 ht
    have hmul := Nat.mul_le_mul_left H.k (show v.2.val-H.size i+1 ≤ H.size j-H.size i by omega)
    rw [Nat.mul_add,mul_one] at hmul
    have hmod := Nat.mod_le (H.k*(v.2.val-H.size i)+t) (H.size i)
    have hev := congrArg (fun x : Fin (H.size i) => x.val) heq
    change (H.k*(v.2.val-H.size i)+t) % H.size i = x.val at hev
    rw [hev] at hmod
    omega
  · intro hx
    have hk : 0 < H.k := by have := H.minK; omega
    let d := x.val / H.k
    let t := x.val % H.k
    have hd : d < H.size j-H.size i := by
      apply (Nat.div_lt_iff_lt_mul hk).2
      simpa only [mul_comm] using hx
    let y := H.size i + d
    have hy : y < H.size j := by
      have hs := H.size_le_key h
      have hj : H.size i + (H.size j-H.size i) = H.size j := Nat.add_sub_of_le hs
      exact hj ▸ Nat.add_lt_add_left hd (H.size i)
    have ha : H.size i ≤ y := Nat.le_add_right .. 
    refine ⟨(⟨i,x⟩,H.vert j y hy),mem_filter.2 ⟨H.mem_W.2 ⟨h,?_⟩,Or.inl ⟨rfl,rfl⟩⟩,ha⟩
    change x ∈ H.bundle i y
    rw [bundle,dif_neg (not_lt_of_ge ha)]
    refine mem_image.2 ⟨t,mem_range.2 (Nat.mod_lt _ hk),?_⟩
    change cyc (H.k*(H.size i+d-H.size i)+t)=x
    rw [Nat.add_sub_cancel_left,add_comm]
    change cyc (x.val % H.k + H.k*(x.val / H.k))=x
    rw [Nat.mod_add_div]
    exact cyc_lt x.isLt

lemma small_degree_iff {i j : Fin q} (h : H.key i < H.key j) (x : Fin (H.size i)) :
    (H.star H.W ⟨i,x⟩ j).card=H.k ↔ H.k*(H.size j-H.size i) ≤ x.val := by
  let T := H.star H.W ⟨i,x⟩ j
  let C := T.filter (fun e => e.2.2.val < H.size i)
  have hC : C.card=H.k := H.core_degree h x
  have hsub : C ⊆ T := filter_subset _ _
  constructor
  · intro hEq
    by_contra! hx
    have he := eq_of_subset_of_card_le hsub (hEq.trans hC.symm).le
    obtain ⟨e,hm,hv⟩ := (H.extra_hit h x).2 hx
    have hn := (mem_filter.1 (show e ∈ C from he.symm ▸ hm)).2
    exact (not_lt_of_ge hv) hn
  · intro hx
    have he : T ⊆ C := fun e he => mem_filter.2 ⟨he,by
      by_contra! hn
      exact (not_lt_of_ge hx) ((H.extra_hit h x).1 ⟨e,he,hn⟩)⟩
    exact (congrArg card (Subset.antisymm he hsub)).trans hC

lemma complement_prefix (m t : Nat) :
    ((univ : Finset (Fin m)).filter (fun v => t ≤ v.val)).card = m-t := by
  let s := min m t
  let emb : Fin s ↪ Fin m := ⟨Fin.castLE (min_le_left _ _),
    fun x y he => Fin.ext (congrArg (fun v : Fin m => v.val) he)⟩
  have he : (univ : Finset (Fin s)).map emb = univ.filter (fun v => v.val < t) := by
    ext v
    constructor
    · rintro hv
      obtain ⟨u,_,rfl⟩ := mem_map.1 hv
      exact mem_filter.2 ⟨mem_univ _,u.isLt.trans_le (min_le_right _ _)⟩
    · intro hv
      have hvt := (mem_filter.1 hv).2
      exact mem_map.2 ⟨⟨v.val,lt_min v.isLt hvt⟩,mem_univ _,Fin.ext rfl⟩
  have hc := congrArg card he
  rw [card_map,card_univ,Fintype.card_fin] at hc
  have hn := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (p := fun v => v.val < t)
  simp only [not_lt,card_univ,Fintype.card_fin] at hn
  change min m t = _ at hc
  omega

lemma W_cut_small {i j : Fin q} (h : H.key i < H.key j) :
    (H.cut H.W i j).card=H.size i-H.k*(H.size j-H.size i) := by
  classical
  let emb : Fin (H.size i) ↪ H.V := ⟨fun x => ⟨i,x⟩,fun x y h => by simpa using h⟩
  have he : H.cut H.W i j =
      ((univ : Finset (Fin (H.size i))).filter (fun x => H.k*(H.size j-H.size i)≤x.val)).map emb := by
    ext v
    simp only [cut,side,mem_filter,mem_univ,true_and,mem_map]
    constructor
    · obtain ⟨j',x⟩ := v
      rintro ⟨h₁,h₂⟩
      change j'=i at h₁
      subst j'
      exact ⟨x,(H.small_degree_iff h x).1 h₂,rfl⟩
    · rintro ⟨x,hx,hx'⟩
      rw [← hx']
      exact ⟨rfl,(H.small_degree_iff h x).2 hx⟩
  rw [he,card_map,complement_prefix]

lemma W_witness : ∃ E : Finset H.EType, H.Oriented E ∧ E.card=H.price ∧
    (∀ w, H.wrong w → H.k ≤ (H.clash E univ w).card) ∧ (H.fails E).card=H.answer := by
  refine ⟨H.W,H.oriented_W,H.W_price,H.W_robust,?_⟩
  rw [H.W_fails,H.critical_sum H.oriented_W,answer]
  apply sum_congr rfl
  intro p hp
  have h := (mem_filter.1 hp).2
  have hl := H.size_le_key h
  have hmin := H.minimum_degree H.oriented_W H.W_robust
  obtain ⟨hr,_⟩ := H.cut_bounds H.oriented_W hmin h (H.exact_sections H.oriented_W H.W_price hmin p hp)
  rw [hr,H.W_cut_small h,min_eq_left hl,max_eq_right hl,Nat.add_comm]

end Shape

abbrev exchange {α : Type} (r s : α → Nat) (p : α × α) : Prop :=
  r p.1 < r p.2 ∧ s p.2 < s p.1 ∨ r p.2 < r p.1 ∧ s p.1 < s p.2

def reorder {α : Type} (r s : α → Nat) : Equiv.Perm (α × α) where
  toFun p := if exchange r s p then p.swap else p
  invFun p := if exchange r s p then p.swap else p
  left_inv p := by
    by_cases h : exchange r s p
    · have he : exchange r s p.swap := Or.symm h
      simp [h,he]
    · simp [h]
  right_inv p := by
    by_cases h : exchange r s p
    · have he : exchange r s p.swap := Or.symm h
      simp [h,he]
    · simp [h]

lemma reorder_lt {α : Type} (r s : α → Nat) {p : α × α}
    (hr : r p.1 ≠ r p.2) (hs : s p.1 ≠ s p.2) :
    s (reorder r s p).1 < s (reorder r s p).2 ↔ r p.1 < r p.2 := by
  rcases lt_or_gt_of_ne hr with h|h <;> rcases lt_or_gt_of_ne hs with e|e <;>
    simp [reorder,exchange,h,h.not_gt,e,e.not_gt]

lemma reorder_sym {α : Type} (r s : α → Nat) (f : α × α → Nat)
    (hf : ∀ p, f p.swap = f p) (p : α × α) : f (reorder r s p)=f p := by
  change f (if exchange r s p then p.swap else p) = _
  split <;> simp [hf]

lemma sorted_sum {q : Nat} (H : Shape q) (f : Fin q × Fin q → Nat) (hf : ∀ p, f p.swap=f p) :
    H.pairs.sum f = ((univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2)).sum f := by
  classical
  let g := reorder H.key (fun i : Fin q => i.val)
  let T := (univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2)
  have hEq : H.pairs.map g.toEmbedding = T := by
    ext t
    obtain ⟨p,rfl⟩ := g.surjective t
    rw [mem_map_equiv,g.symm_apply_apply,Shape.pairs,mem_filter,mem_filter]
    simp only [mem_univ,true_and]
    by_cases h : p.1 = p.2
    · have hs : ¬ exchange H.key (fun i : Fin q => i.val) p := by simp [exchange,h]
      simp [g,reorder,hs,h]
    · exact (reorder_lt _ _ (fun hp => h (H.key_inj hp)) (fun hp => h (Fin.ext hp))).symm
  calc
    _ = H.pairs.sum (fun p => f (g p)) := sum_congr rfl (fun p _ => (reorder_sym _ _ f hf p).symm)
    _ = (H.pairs.map g.toEmbedding).sum f := (sum_map H.pairs g.toEmbedding f).symm
    _ = _ := by rw [hEq]

namespace Shape

variable {q n : Nat} (H : Shape q)

noncomputable def rechart {z : Fin n → Fin q}
    (hs : ∀ i, Fintype.card {v : Fin n // z v=i} = H.size i) : H.V ≃ Fin n :=
  (Equiv.sigmaCongrRight (fun i => Fintype.equivOfCardEq
    (show Fintype.card (Fin (H.size i)) = Fintype.card {v : Fin n // z v=i} by
      rw [Fintype.card_fin,hs i]))).trans (Equiv.sigmaFiberEquiv z)

lemma rechart_z {z : Fin n → Fin q} (hs) (u : H.V) : z (H.rechart (z := z) hs u)=u.1 :=
  (Fintype.equivOfCardEq (show Fintype.card (Fin (H.size u.1)) = Fintype.card {v : Fin n // z v=u.1} by
    rw [Fintype.card_fin,hs u.1]) u.2).property

def edgeChart (e : H.V ≃ Fin n) : H.EType ≃ (Fin n × Fin n) :=
  (reorder (H.key ∘ Sigma.fst) (fun v => (e v).val)).trans (e.prodCongr e)

lemma rel_edgeChart (e : H.V ≃ Fin n) (R : Fin n → Fin n → Prop)
    (hR : Symmetric R) (p : H.EType) :
    R (H.edgeChart e p).1 (H.edgeChart e p).2 ↔ R (e p.1) (e p.2) := by
  unfold edgeChart reorder
  dsimp only [Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.coe_fn_mk]
  split
  · exact ⟨fun h => hR h,fun h => hR h⟩
  · rfl

lemma edgeChart_lt {e : H.V ≃ Fin n} {p : H.EType} (h : p.1.1 ≠ p.2.1) :
    (H.edgeChart e p).1 < (H.edgeChart e p).2 ↔ H.key p.1.1 < H.key p.2.1 := by
  exact reorder_lt (H.key ∘ Sigma.fst) (fun v => (e v).val) (p := p)
    (fun he => h (H.key_inj he)) (fun he => h (congrArg Sigma.fst (e.injective (Fin.ext he))))

noncomputable def raw (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)

noncomputable def model (e : H.V ≃ Fin n) (G : SimpleGraph (Fin n)) : Finset H.EType := by
  classical
  exact univ.filter (fun p => H.key p.1.1 < H.key p.2.1 ∧ G.Adj (e p.1) (e p.2))

lemma model_map (e : H.V ≃ Fin n) (G : SimpleGraph (Fin n))
    (h : ∀ u v, G.Adj (e u) (e v) → u.1 ≠ v.1) :
    (H.model e G).map (H.edgeChart e).toEmbedding = raw G := by
  classical
  ext t
  obtain ⟨p,rfl⟩ := (H.edgeChart e).surjective t
  rw [mem_map_equiv,(H.edgeChart e).symm_apply_apply]
  simp only [model,raw,mem_filter,mem_univ,true_and]
  rw [H.rel_edgeChart e G.Adj (fun _ _ h => G.adj_symm h) p]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨(H.edgeChart_lt (e := e) (p := p) (h _ _ hb)).2 ha,hb⟩
  · rintro ⟨ha,hb⟩
    exact ⟨(H.edgeChart_lt (e := e) (p := p) (h _ _ hb)).1 ha,hb⟩

def wrongReal (z : Fin n → Fin q) (w : Fin n → Fin q) :=
  ¬ ∃ g : Equiv.Perm (Fin q), ∀ v, w v=g (z v)

noncomputable def realFails (z : Fin n → Fin q) (k : Nat) (E : Finset (Fin n × Fin n)) :
    Finset (Finset (Fin n × Fin n)) := by
  classical
  exact (E.powersetCard k).filter (fun F =>
    ∃ w, wrongReal z w ∧ (E.filter (fun u => w u.1 = w u.2)) ⊆ F)

lemma wrong_iff (e : H.V ≃ Fin n) {z : Fin n → Fin q} (hz : ∀ u, z (e u)=u.1)
    (w : Fin n → Fin q) : wrongReal z w ↔ H.wrong (w ∘ e) := by
  apply not_congr
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,fun u => by simpa only [Function.comp_apply,hz u] using hg (e u)⟩
  · rintro ⟨g,hg⟩
    refine ⟨g,fun v => ?_⟩
    simpa only [Function.comp_apply,e.apply_symm_apply,← hz (e.symm v)] using hg (e.symm v)

lemma clash_of_map (e : H.V ≃ Fin n) (E : Finset H.EType) (w : Fin n → Fin q) :
    ((E.map (H.edgeChart e).toEmbedding).filter (fun u => w u.1=w u.2)) =
      (H.clash E univ (w ∘ e)).map (H.edgeChart e).toEmbedding := by
  ext t
  obtain ⟨p,rfl⟩ := (H.edgeChart e).surjective t
  simp only [mem_filter,mem_map_equiv,Equiv.symm_apply_apply,clash,mem_univ,true_and,Function.comp_apply]
  exact and_congr_right (fun _ => H.rel_edgeChart e (fun a b => w a=w b) (fun _ _ h => Eq.symm h) p)

lemma exact_map (e : H.V ≃ Fin n) {z : Fin n → Fin q} (hz : ∀ u, z (e u)=u.1)
    (E : Finset H.EType) :
    (realFails z H.k (E.map (H.edgeChart e).toEmbedding)).card = (H.fails E).card := by
  classical
  let g := H.edgeChart e
  let S : Finset (Finset (Fin n × Fin n)) := realFails z H.k (E.map g.toEmbedding)
  have iffmap (F : Finset H.EType) : (g.finsetCongr F) ∈ S ↔ F ∈ H.fails E := by
    simp only [S,realFails,fails,mem_filter,Equiv.finsetCongr_apply,mem_powersetCard,map_subset_map,card_map]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨w,hw,hsub⟩
      rw [H.clash_of_map, map_subset_map] at hsub
      exact ⟨w ∘ e,(H.wrong_iff e hz w).1 hw,hsub⟩
    · rintro ⟨w,hw,hsub⟩
      have he : (w ∘ e.symm) ∘ e = w := by funext v; simp
      refine ⟨w ∘ e.symm,(H.wrong_iff e hz _).2 (he.symm ▸ hw),?_⟩
      rw [H.clash_of_map,he,map_subset_map]
      exact hsub
  have heq : S = (H.fails E).map (g.finsetCongr).toEmbedding := by
    ext F
    obtain ⟨P,rfl⟩ := g.finsetCongr.surjective F
    rw [mem_map_equiv,g.finsetCongr.symm_apply_apply]
    exact iffmap P
  change S.card = _
  rw [heq,card_map]

def realize (e : H.V ≃ Fin n) (E : Finset H.EType) (hE : H.Oriented E) : SimpleGraph (Fin n) where
  Adj a b := (e.symm a,e.symm b) ∈ E ∨ (e.symm b,e.symm a) ∈ E
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun v h => h.elim (fun h => (lt_irrefl _) (hE _ h)) (fun h => (lt_irrefl _) (hE _ h))⟩

lemma realize_cross (e : H.V ≃ Fin n) {E : Finset H.EType} (hE : H.Oriented E)
    {a b : Fin n} (he : (H.realize e E hE).Adj a b) :
    (e.symm a).1 ≠ (e.symm b).1 := by
  intro h
  rcases he with he|he
  · exact (hE _ he).ne (congrArg H.key h)
  · exact (hE _ he).ne (congrArg H.key h.symm)

lemma realize_model (e : H.V ≃ Fin n) {E : Finset H.EType} (hE : H.Oriented E) :
    H.model e (H.realize e E hE) = E := by
  ext p
  obtain ⟨u,v⟩ := p
  simp only [model,mem_filter,mem_univ,true_and,realize,Equiv.symm_apply_apply]
  constructor
  · rintro ⟨h,he|he⟩
    · exact he
    · exact (h.not_gt (hE _ he)).elim
  · exact fun he => ⟨hE _ he,Or.inl he⟩

end Shape

end PEqualNP.Outside.L_lib_3354_aux

set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_3354 :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n q k : Nat), 2 ≤ q → 3 ≤ k → ∀ (z : Fin n → Fin q),
  let V := Fin n
  let C := Fin q
  let size := fun i : C => (Finset.univ.filter (fun v : V => z v = i)).card
  (∀ i, k ≤ size i) →
  let pairs := (Finset.univ : Finset (C × C)).filter (fun ij => ij.1 < ij.2)
  let price := k * pairs.sum (fun ij => max (size ij.1) (size ij.2))
  let answer := pairs.sum (fun ij =>
    let a := min (size ij.1) (size ij.2)
    let b := max (size ij.1) (size ij.2)
    b + (a - k * (b - a)))
  let E := fun (G : SimpleGraph V) =>
    (Finset.univ : Finset (V × V)).filter (fun uv => uv.1 < uv.2 ∧ G.Adj uv.1 uv.2)
  let wrong := fun (w : V → C) => ¬ ∃ g : Equiv.Perm C, ∀ u, w u = g (z u)
  let ok := fun (G : SimpleGraph V) =>
    (E G).card = price ∧ (∀ u v, G.Adj u v → z u ≠ z v) ∧
    (∀ w, wrong w → k ≤ ((E G).filter (fun uv => w uv.1 = w uv.2)).card)
  let failures := fun (G : SimpleGraph V) => (((E G).powersetCard k).filter (fun F =>
    ∃ w, wrong w ∧ ∀ e ∈ E G \ F, w e.1 ≠ w e.2)).card
  (∀ G, ok G → answer ≤ failures G) ∧ (∃ G, ok G ∧ failures G = answer) := by
  intro n q k hq hk z V C size hs pairs price answer E wrong ok failures
  classical
  let H : L_lib_3354_aux.Shape q := ⟨size,k,hk,hs⟩
  have hSize (i : C) : Fintype.card {v : V // z v=i} = H.size i := by
    exact Fintype.card_of_subtype
      (@Finset.filter V (fun v => z v=i) (fun _ => Classical.propDecidable _) Finset.univ)
      (fun _ => by simp)
  let e := H.rechart hSize
  have hz (u : H.V) : z (e u)=u.1 := H.rechart_z hSize u
  have hz' (u : V) : z u=(e.symm u).1 := by simpa only [e.apply_symm_apply] using hz (e.symm u)
  have hPairs : ((Finset.univ : Finset (C × C)).filter (fun p => p.1 < p.2)) = pairs := by
    ext p
    simp [pairs]
  have hprice : H.price=price := by
    unfold L_lib_3354_aux.Shape.price
    rw [L_lib_3354_aux.sorted_sum H _ (fun p => max_comm ..),hPairs]
  have hanswer : H.answer=answer := by
    unfold L_lib_3354_aux.Shape.answer
    rw [L_lib_3354_aux.sorted_sum H _ (fun p => by
      dsimp only [Prod.swap]
      rw [min_comm (H.size p.2) (H.size p.1),max_comm (H.size p.2) (H.size p.1)]),hPairs]
  have hE (G : SimpleGraph V) : E G = L_lib_3354_aux.Shape.raw G := by
    ext uv
    simp [E,L_lib_3354_aux.Shape.raw]
  have hMap (G : SimpleGraph V) (hc : ∀ u v, G.Adj u v → z u ≠ z v) :
      (H.model e G).map (H.edgeChart e).toEmbedding = E G := by
    rw [hE G]
    apply H.model_map
    intro u v h
    rw [← hz u,← hz v]
    exact hc _ _ h
  have hNo (G : SimpleGraph V) :
      failures G = (L_lib_3354_aux.Shape.realFails z k (E G)).card := by
    apply congrArg Finset.card
    ext F
    have hRf : F ∈ L_lib_3354_aux.Shape.realFails z k (E G) ↔
        F ∈ (E G).powersetCard k ∧ ∃ w : V → C, wrong w ∧
          (∀ p ∈ E G, w p.1=w p.2 → p∈F) := by
      unfold L_lib_3354_aux.Shape.realFails
      refine Finset.mem_filter.trans (and_congr_right (fun _ => ?_))
      constructor
      · rintro ⟨w,hw,h⟩
        exact ⟨w,hw,fun p hp he => h (Finset.mem_filter.2 ⟨hp,he⟩)⟩
      · rintro ⟨w,hw,h⟩
        exact ⟨w,hw,fun p hp => h p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2⟩
    rw [hRf]
    refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ F).trans ?_
    apply and_congr_right
    intro _
    let d : DecidableEq (V × V) := fun _ _ => Classical.propDecidable _
    constructor
    · rintro ⟨w,hw,hr⟩
      refine ⟨w,hw,fun p he hEq => ?_⟩
      by_contra hn
      exact hr _ ((@Finset.mem_sdiff _ d (E G) F p).2 ⟨he,hn⟩) hEq
    · rintro ⟨w,hw,hr⟩
      refine ⟨w,hw,fun p hp he => ?_⟩
      obtain ⟨hp,hF⟩ := (@Finset.mem_sdiff _ d (E G) F p).1 hp
      exact hF (hr p hp he)
  have hCost (G : SimpleGraph V) (hc : ∀ u v, G.Adj u v → z u ≠ z v) (w : V → C) :
      (@Finset.filter (V × V) (fun p => w p.1=w p.2) (fun _ => Classical.propDecidable _) (E G)).card =
        (H.clash (H.model e G) Finset.univ (w ∘ e)).card := by
    let T := (H.model e G).map (H.edgeChart e).toEmbedding
    have hm : @Finset.filter (V × V) (fun p => w p.1=w p.2) (fun _ => Classical.propDecidable _) (E G)
        = T.filter (fun p => w p.1=w p.2) := by
      ext p
      simp only [Finset.mem_filter]
      rw [show T = E G from hMap G hc]
    rw [hm,H.clash_of_map,Finset.card_map]
  have hCount (G : SimpleGraph V) (hc : ∀ u v, G.Adj u v → z u ≠ z v) :
      failures G = (H.fails (H.model e G)).card := by
    rw [hNo,← hMap G hc]
    exact H.exact_map e hz _
  have hEdges (G : SimpleGraph V) (hc : ∀ u v, G.Adj u v → z u ≠ z v) :
      (E G).card = (H.model e G).card := by rw [← hMap G hc,Finset.card_map]
  constructor
  · intro G hG
    obtain ⟨hp,hc,hr⟩ := hG
    rw [hCount G hc,← hanswer]
    apply H.lower_count (fun p he => (Finset.mem_filter.1 he).2.1)
    · exact (hEdges G hc).symm.trans (hp.trans hprice.symm)
    · intro w hw
      let w' := w ∘ e.symm
      have hcomp : w' ∘ e = w := by funext u; simp [w']
      have hwrong : wrong w' := (H.wrong_iff e hz w').2 (hcomp.symm ▸ hw)
      have h := hr w' hwrong
      rwa [hCost G hc w',hcomp] at h
  · obtain ⟨W,hOrd,hp,hr,hF⟩ := H.W_witness
    let G := H.realize e W hOrd
    have hc : ∀ u v, G.Adj u v → z u ≠ z v := by
      intro u v h
      rw [hz' u,hz' v]
      exact H.realize_cross e hOrd h
    have hm : H.model e G=W := H.realize_model e hOrd
    refine ⟨G,⟨?_,hc,?_⟩,?_⟩
    · rw [hEdges G hc,hm,hp,hprice]
    · intro w hw
      rw [hCost G hc w,hm]
      exact hr _ ((H.wrong_iff e hz w).1 hw)
    · rw [hCount G hc,hm,hF,hanswer]
