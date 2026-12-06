import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25809_aux

abbrev Trio (m : ℕ) (l : ℕ → ℕ) := (Finset.range m).filter (fun c => l c = 3)
abbrev Odd (q : ℕ) (s : ℕ → ℕ) := (Finset.range q).filter (fun a => s a % 2 = 1)
abbrev Vert (m q : ℕ) (l s : ℕ → ℕ) := Trio m l ∪ (Odd q s).image (m + ·)

lemma trio_iff {m l c} : c ∈ Trio m l ↔ c < m ∧ l c = 3 := by simp

lemma vert_iff {m q l s x} :
    x ∈ Vert m q l s ↔ (x < m ∧ l x = 3) ∨ (m ≤ x ∧ x-m < q ∧ s (x-m) % 2 = 1) := by
  simp only [Finset.mem_union, trio_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  apply or_congr_right
  constructor
  · rintro ⟨a,⟨ha,hsa⟩, rfl⟩
    simpa using And.intro (Nat.le_add_right m a) (And.intro ha hsa)
  · rintro ⟨h,ha,hs⟩
    exact ⟨x-m,⟨ha,hs⟩,by omega⟩

abbrev Fib (s : Finset ℕ) (f : ℕ → ℕ) (a : ℕ) := s.filter (fun x => f x = a)

abbrev Occ (fl : ℕ → ℕ) (fk : ℕ → ℕ → ℕ) (a c : ℕ) :=
  ∃ t : ℕ, t < fl a ∧ fk a t = c

abbrev Edge (m q : ℕ) (on : ℕ → ℕ → Prop) (x y : ℕ) :=
  (x < m ∧ y < m ∧ x ≠ y ∧ (∃ a : ℕ, a < q ∧ on a x ∧ on a y)) ∨
  (x < m ∧ m ≤ y ∧ y-m < q ∧ on (y-m) x) ∨
  (y < m ∧ m ≤ x ∧ x-m < q ∧ on (x-m) y)

lemma card_pick {m q : ℕ} {l fl pick f : ℕ → ℕ} {fk fi : ℕ → ℕ → ℕ}
    (bounded : ∀ a < q, ∀ t < fl a, fk a t < m)
    (unique : ∀ a < q, ∀ t < fl a, ∀ b < q, ∀ u < fl b,
      fk a t = fk b u → fi a t = fi b u → a = b ∧ t = u)
    (hex : ∀ c ∈ Trio m l, f c < q ∧ ∃ t < fl (f c), fk (f c) t = c ∧ fi (f c) t = pick c)
    {a : ℕ} (ha : a < q) :
    (∑ t ∈ Finset.range (fl a), (if l (fk a t) = 3 ∧ pick (fk a t) = fi a t then (1 : ℕ) else 0)) =
      (Fib (Trio m l) f a).card := by
  rw [← Finset.card_filter]
  apply Finset.card_bij (fun t _ => fk a t)
  · intro t ht
    simp only [Finset.mem_filter,Finset.mem_range] at ht
    have hc : fk a t ∈ Trio m l := trio_iff.mpr ⟨bounded a ha t ht.1,ht.2.1⟩
    obtain ⟨hb,u,hu,heq,hfi⟩ := hex (fk a t) hc
    exact Finset.mem_filter.mpr ⟨hc,(unique a ha t ht.1 _ hb u hu heq.symm (ht.2.2.symm.trans hfi.symm)).1.symm⟩
  · intro t ht u hu heq
    simp only [Finset.mem_filter,Finset.mem_range] at ht hu
    exact (unique a ha t ht.1 a ha u hu.1 heq (by rw [← ht.2.2,← hu.2.2,heq])).2
  · intro c hc
    obtain ⟨ht, hf⟩ := Finset.mem_filter.mp hc
    obtain ⟨_,t,ht',heq,hfi⟩ := hex c ht
    rw [hf] at ht' heq hfi
    refine ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht',?_⟩,heq⟩
    rw [heq,hfi]
    exact ⟨(trio_iff.mp ht).2,rfl⟩

lemma pad_count (m q : ℕ) (l s f : ℕ → ℕ)
    (pad : ∀ x, m ≤ x → f x = x-m) {a : ℕ} (ha : a < q) :
    (Fib (Vert m q l s) f a).card = (Fib (Trio m l) f a).card + s a % 2 := by
  have he : Fib (Vert m q l s) f a =
      Fib (Trio m l) f a ∪ (if s a % 2 = 1 then {m+a} else ∅) := by
    ext x
    rw [Finset.mem_filter,vert_iff,Finset.mem_union,Finset.mem_filter,trio_iff]
    constructor
    · rintro ⟨h|⟨hm,_,hs⟩,hf⟩
      · exact Or.inl ⟨h,hf⟩
      · have hxa : x-m = a := (pad x hm).symm.trans hf
        rw [hxa] at hs
        right
        simp [hs,show x=m+a by omega]
    · rintro (⟨h,hf⟩ | h)
      · exact ⟨Or.inl h,hf⟩
      · split at h
        next hs =>
          have hx : x=m+a := Finset.mem_singleton.mp h
          subst x
          have hm : m ≤ m+a := by omega
          simpa [pad _ hm,ha,hs,hm]
        next _ => exact (Finset.notMem_empty x h).elim
  rw [he,Finset.card_union_of_disjoint]
  · split
    · rename_i heq
      simp [heq]
    · rename_i hne
      have heq : s a % 2 = 0 := by omega
      simp [heq]
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    have h := (trio_iff.mp (Finset.mem_filter.mp hx).1).1
    split at hy
    · have := Finset.mem_singleton.mp hy
      omega
    · exact Finset.notMem_empty x hy

abbrev Pair (s : Finset ℕ) (M : ℕ → ℕ) :=
  ∀ x ∈ s, M x ∈ s ∧ M (M x) = x ∧ M x ≠ x

lemma pair_of_even (s : Finset ℕ) (he : s.card % 2 = 0) : ∃ M, Pair s M := by
  classical
  let e := Fintype.equivFinOfCardEq (α := ↥s) (Fintype.card_coe s)
  let step (x : Fin s.card) : Fin s.card :=
    if h : x.val % 2 = 0 then ⟨x.val+1, by have hx := x.isLt; omega⟩
    else ⟨x.val-1,by have hx := x.isLt; omega⟩
  have hv (x : Fin s.card) : (step x).val =
      if x.val % 2 = 0 then x.val + 1 else x.val - 1 := by
    by_cases h : x.val % 2 = 0 <;> simp [step,h]
  have hinv (x : Fin s.card) : step (step x) = x := by
    apply Fin.ext
    rw [hv,hv]
    split <;> split <;> omega
  have hneq (x : Fin s.card) : step x ≠ x := by
    intro h
    have hh := congrArg Fin.val h
    rw [hv] at hh
    split at hh <;> omega
  let M (x : ℕ) : ℕ := if h : x ∈ s then (e.symm (step (e ⟨x,h⟩))).val else x
  have go (x : ↥s) : M x.val = (e.symm (step (e x))).val := by
    simp [M,x.property]
  refine ⟨M,?_⟩
  intro x hx
  let y : ↥s := ⟨x,hx⟩
  let z := e.symm (step (e y))
  have hxy : M x = z.val := go y
  refine ⟨?_,?_,?_⟩
  · rw [hxy]
    exact z.property
  · rw [hxy,go z]
    change (e.symm (step (e (e.symm (step (e y)))))).val = y.val
    rw [Equiv.apply_symm_apply,hinv,Equiv.symm_apply_apply]
  · intro h
    have h' : z = y := Subtype.ext (hxy.symm.trans h)
    apply hneq (e y)
    calc
      _ = e z := (e.apply_symm_apply _).symm
      _ = e y := congrArg e h'

lemma even_of_pair {s : Finset ℕ} {M : ℕ → ℕ} (hp : Pair s M) : s.card % 2 = 0 := by
  let A := s.filter (fun x => x < M x)
  let B := s.filter (fun x => M x < x)
  have hc : A.card = B.card := by
    apply Finset.card_bij (fun x _ => M x)
    · intro x hx
      have ⟨h,hlt⟩ := Finset.mem_filter.mp hx
      obtain ⟨hm,hh,_⟩ := hp x h
      exact Finset.mem_filter.mpr ⟨hm,hh.symm ▸ hlt⟩
    · intro x hx y hy h
      have h1 := (hp x (Finset.mem_filter.mp hx).1).2.1
      have h2 := (hp y (Finset.mem_filter.mp hy).1).2.1
      rw [←h1,←h2,h]
    · intro y hy
      have ⟨h,hlt⟩ := Finset.mem_filter.mp hy
      obtain ⟨hm,hh,_⟩ := hp y h
      exact ⟨M y,Finset.mem_filter.mpr ⟨hm,hh.symm ▸ hlt⟩,hh⟩
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    exact (not_lt_of_ge (Finset.mem_filter.mp hb).2.le) (Finset.mem_filter.mp ha).2
  have hu : s = A ∪ B := by
    ext x
    simp only [Finset.mem_union,A,B,Finset.mem_filter]
    constructor
    · intro h
      rcases lt_or_gt_of_ne (hp x h).2.2 with hh | hh
      · exact Or.inr ⟨h,hh⟩
      · exact Or.inl ⟨h,hh⟩
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
  rw [hu,Finset.card_union_of_disjoint hd,hc]
  omega

lemma edge_of_fiber {m q : ℕ} {l s f : ℕ → ℕ} {on : ℕ → ℕ → Prop}
    (pad : ∀ x, m ≤ x → f x = x-m)
    (inside : ∀ c ∈ Trio m l, f c < q ∧ on (f c) c)
    {x y : ℕ} (hx : x ∈ Vert m q l s) (hy : y ∈ Vert m q l s) (hne : x ≠ y) (he : f x = f y) :
    Edge m q on x y := by
  rcases vert_iff.mp hx with hx|hx <;> rcases vert_iff.mp hy with hy|hy
  · have h := inside x (trio_iff.mpr hx)
    have h' := inside y (trio_iff.mpr hy)
    exact Or.inl ⟨hx.1,hy.1,hne,f x,h.1,h.2,he.symm ▸ h'.2⟩
  · have h := inside x (trio_iff.mpr hx)
    rw [pad _ hy.1] at he
    exact Or.inr (Or.inl ⟨hx.1,hy.1,hy.2.1,he ▸ h.2⟩)
  · have h := inside y (trio_iff.mpr hy)
    rw [pad _ hx.1] at he
    exact Or.inr (Or.inr ⟨hy.1,hx.1,hx.2.1,he.symm ▸ h.2⟩)
  · rw [pad _ hx.1,pad _ hy.1] at he
    exact (hne (by omega)).elim

lemma to_matching {m q : ℕ} {l s f : ℕ → ℕ} {on : ℕ → ℕ → Prop}
    (pad : ∀ x, m ≤ x → f x = x-m)
    (inside : ∀ c ∈ Trio m l, f c < q ∧ on (f c) c)
    (hmod : ∀ a < q, (Fib (Trio m l) f a).card % 2 = s a % 2) :
    ∃ M : ℕ → ℕ, ∀ x ∈ Vert m q l s, M x ∈ Vert m q l s ∧ M (M x) = x ∧ Edge m q on x (M x) := by
  classical
  let W := Vert m q l s
  have all : ∀ x ∈ W, f x < q := by
    intro x hx
    rcases vert_iff.mp hx with h|h
    · exact (inside x (trio_iff.mpr h)).1
    · rw [pad x h.1]
      exact h.2.1
  have parity (a : ℕ) : (Fib W f a).card % 2 = 0 := by
    by_cases h : a < q
    · rw [pad_count m q l s f pad h]
      have hn := hmod a h
      omega
    · have he : Fib W f a = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hw, hfa⟩ := Finset.mem_filter.mp hx
        exact h (hfa ▸ all x hw)
      simp [he]
  have hp (a) := Classical.choose_spec (pair_of_even (Fib W f a) (parity a))
  let P (a : ℕ) := Classical.choose (pair_of_even (Fib W f a) (parity a))
  let M (x : ℕ) := P (f x) x
  refine ⟨M,?_⟩
  intro x hx
  have hh : x ∈ Fib W f (f x) := Finset.mem_filter.mpr ⟨hx,rfl⟩
  have ⟨hy,hi,hn⟩ := hp (f x) x hh
  change M x ∈ Fib W f (f x) at hy
  obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
  refine ⟨hy,?_,edge_of_fiber pad inside hx hy (Ne.symm hn) he.symm⟩
  change P (f (M x)) (M x) = x
  rw [he]
  exact hi

noncomputable def common (q : ℕ) (on : ℕ → ℕ → Prop) (x y : ℕ) : ℕ :=
  haveI : ∀ p : Prop, Decidable p := Classical.propDecidable
  if h : ∃ a, a < q ∧ on a x ∧ on a y then Classical.choose h else 0

lemma common_ok {q on x y} (h : ∃ a, a < q ∧ on a x ∧ on a y) :
    common q on x y < q ∧ on (common q on x y) x ∧ on (common q on x y) y := by
  unfold common
  rw [dif_pos h]
  exact Classical.choose_spec h

noncomputable def faceOf (m q : ℕ) (on : ℕ → ℕ → Prop) (M : ℕ → ℕ) (x : ℕ) :=
  if m ≤ x then x-m else if m ≤ M x then M x-m
  else common q on (min x (M x)) (max x (M x))

lemma common_minmax {q on x y} (h : ∃ a, a < q ∧ on a x ∧ on a y) :
    common q on (min x y) (max x y) < q ∧
      on (common q on (min x y) (max x y)) x := by
  rcases le_total x y with hh|hh
  · rw [min_eq_left hh,max_eq_right hh]
    exact ⟨(common_ok h).1,(common_ok h).2.1⟩
  · rw [min_eq_right hh,max_eq_left hh]
    obtain ⟨a,ha,hx,hy⟩ := h
    have h' : ∃ a, a<q ∧ on a y ∧ on a x := ⟨a,ha,hy,hx⟩
    exact ⟨(common_ok h').1,(common_ok h').2.2⟩

lemma face_inside {m q on M x} (hx : x < m) (h : Edge m q on x (M x)) :
    faceOf m q on M x < q ∧ on (faceOf m q on M x) x := by
  rcases h with ⟨_,hy,_,h⟩ | ⟨_,hy,ha,h⟩ | ⟨_,hn,_,_⟩
  · simpa [faceOf,Nat.not_le_of_lt hx,Nat.not_le_of_lt hy] using common_minmax h
  · simpa [faceOf,Nat.not_le_of_lt hx,hy] using And.intro ha h
  · omega

lemma face_same {m q on M x} (hi : M (M x) = x) (h : Edge m q on x (M x)) :
    faceOf m q on M (M x) = faceOf m q on M x := by
  rcases h with ⟨hx,hy,_,_⟩ | ⟨hx,hy,_,_⟩ | ⟨hy,hx,_,_⟩
  · simp [faceOf,hi,Nat.not_le_of_lt hx,Nat.not_le_of_lt hy,min_comm,max_comm]
  · simp [faceOf,hi,hy,Nat.not_le_of_lt hx]
  · simp [faceOf,hi,hx,Nat.not_le_of_lt hy]

lemma edge_ne {m q on x y} (h : Edge m q on x y) : y ≠ x := by
  rintro rfl
  rcases h with ⟨_,_,hne,_⟩ | ⟨ha,hb,_,_⟩ | ⟨ha,hb,_,_⟩
  · exact hne rfl
  · omega
  · omega

lemma from_matching {m q : ℕ} {l s fl : ℕ → ℕ} {fk fi : ℕ → ℕ → ℕ}
    (bounds : ∀ a < q, ∀ t < fl a, fk a t < m ∧ fi a t < l (fk a t))
    (unique : ∀ a < q, ∀ t < fl a, ∀ b < q, ∀ u < fl b,
      fk a t = fk b u → fi a t = fi b u → a = b ∧ t = u)
    (M : ℕ → ℕ) (hm : ∀ x ∈ Vert m q l s, M x ∈ Vert m q l s ∧ M (M x) = x ∧ Edge m q (Occ fl fk) x (M x)) :
    ∃ pick : ℕ → ℕ, (∀ c < m, pick c < 3) ∧
      (∀ a < q, (∑ t ∈ Finset.range (fl a), (if l (fk a t) = 3 ∧ pick (fk a t) = fi a t then (1 : ℕ) else 0)) % 2 =
        s a % 2) := by
  classical
  let W := Vert m q l s
  let f := faceOf m q (Occ fl fk) M
  have hf (c : ℕ) (hc : c ∈ Trio m l) : f c < q ∧ Occ fl fk (f c) c :=
    face_inside (trio_iff.mp hc).1 (hm c (Finset.mem_union_left _ hc)).2.2
  have pad (x) (h : m ≤ x) : f x = x-m := by simp [f,faceOf,h]
  let pick (c : ℕ) := if h : c ∈ Trio m l then fi (f c) (Classical.choose (hf c h).2) else 0
  have hp (c : ℕ) (hc : c ∈ Trio m l) : pick c < 3 := by
    rw [show pick c = fi (f c) (Classical.choose (hf c hc).2) by simp only [pick,dif_pos hc]]
    have ht := Classical.choose_spec (hf c hc).2
    have hh := (bounds (f c) (hf c hc).1 _ ht.1).2
    rw [ht.2,(trio_iff.mp hc).2] at hh
    exact hh
  have hex (c : ℕ) (hc : c ∈ Trio m l) :
      f c < q ∧ ∃ t < fl (f c), fk (f c) t = c ∧ fi (f c) t = pick c := by
    have ht := Classical.choose_spec (hf c hc).2
    exact ⟨(hf c hc).1,Classical.choose (hf c hc).2,ht.1,ht.2,by simp only [pick,dif_pos hc]⟩
  refine ⟨pick,fun c _ => ?_,?_⟩
  · by_cases h : c ∈ Trio m l
    · exact hp c h
    · simp only [pick,dif_neg h]; decide
  · intro a ha
    have pp : Pair (Fib W f a) M := by
      intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy,hi,he'⟩ := hm x hx
      exact ⟨Finset.mem_filter.mpr ⟨hy,(face_same hi he').trans he⟩,hi,edge_ne he'⟩
    have even := even_of_pair pp
    rw [pad_count m q l s f pad ha] at even
    rw [card_pick (fun a ha t ht => (bounds a ha t ht).1) unique hex ha]
    omega

lemma build {m q : ℕ} {l s fl : ℕ → ℕ} {fk fi : ℕ → ℕ → ℕ}
    (bounds : ∀ a < q, ∀ t < fl a, fk a t < m ∧ fi a t < l (fk a t))
    (cover : ∀ c < m, ∀ p < l c, ∃ a < q, ∃ t < fl a, fk a t = c ∧ fi a t = p)
    (unique : ∀ a < q, ∀ t < fl a, ∀ b < q, ∀ u < fl b,
      fk a t = fk b u → fi a t = fi b u → a = b ∧ t = u) :
    (∃ pick : ℕ → ℕ, (∀ c < m, pick c < 3) ∧
      (∀ a < q, (∑ t ∈ Finset.range (fl a), (if l (fk a t) = 3 ∧ pick (fk a t) = fi a t then (1 : ℕ) else 0)) % 2 =
        s a % 2)) ↔
    (∃ M : ℕ → ℕ, ∀ x ∈ Vert m q l s, M x ∈ Vert m q l s ∧ M (M x) = x ∧ Edge m q (Occ fl fk) x (M x)) := by
  classical
  constructor
  · rintro ⟨pick,hbound,hpar⟩
    have choose (c : ℕ) (hc : c ∈ Trio m l) :
        ∃ a < q, ∃ t < fl a, fk a t = c ∧ fi a t = pick c := by
      obtain ⟨hm,hl⟩ := trio_iff.mp hc
      apply cover c hm (pick c)
      rw [hl]
      exact hbound c hm
    let f (c : ℕ) := if hc : c ∈ Trio m l then Classical.choose (choose c hc) else c-m
    have hex (c : ℕ) (hc : c ∈ Trio m l) :
        f c < q ∧ ∃ t < fl (f c), fk (f c) t = c ∧ fi (f c) t = pick c := by
      simpa only [f,dif_pos hc] using Classical.choose_spec (choose c hc)
    have pad (x) (h : m ≤ x) : f x = x-m := by simp [f,trio_iff,Nat.not_lt_of_ge h]
    refine to_matching pad (fun c hc => ?_) (fun a ha => ?_)
    · obtain ⟨ha,t,ht,he,_⟩ := hex c hc
      exact ⟨ha,t,ht,he⟩
    · rw [← card_pick (fun a ha t ht => (bounds a ha t ht).1) unique hex ha]
      exact hpar a ha
  · rintro ⟨M,hm⟩
    exact from_matching bounds unique M hm

end PEqualNP.Outside.L_lib_25809_aux

theorem PEqualNP.Outside.L_lib_25809 :
    ∀ (Cl : List (List ℕ)) (Fa : List (List (List ℕ))),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let fl : ℕ → ℕ := fun a => (Fa.getD a []).length
  let fk : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 0 0
  let fi : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 1 0
  let fj : ℕ → ℕ → ℕ := fun a t => ((Fa.getD a []).getD t []).getD 2 0
  let same : ℕ → ℕ := fun a =>
    ∑ t ∈ Finset.range (fl a), (if lit (fk a t) (fi a t) % 2 = lit (fk a t) (fj a t) % 2 then (1 : ℕ) else 0)
  let onc : ℕ → ℕ → Prop := fun a c => ∃ t : ℕ, t < fl a ∧ fk a t = c
  let pres : ℕ → Prop := fun x =>
    (x < m ∧ len x = 3) ∨ (m ≤ x ∧ x - m < Fa.length ∧ same (x - m) % 2 = 1)
  let adj : ℕ → ℕ → Prop := fun x y =>
    (x < m ∧ y < m ∧ x ≠ y ∧ (∃ a : ℕ, a < Fa.length ∧ onc a x ∧ onc a y)) ∨
    (x < m ∧ m ≤ y ∧ y - m < Fa.length ∧ onc (y - m) x) ∨
    (y < m ∧ m ≤ x ∧ x - m < Fa.length ∧ onc (x - m) y)
  (∀ c : ℕ, c < m → (len c = 2 ∨ len c = 3)) →
  (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a →
     (fk a t < m ∧ fi a t < len (fk a t) ∧ fj a t = (fi a t + 1) % len (fk a t))) →
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → ∃ a : ℕ, a < Fa.length ∧ ∃ t : ℕ, t < fl a ∧ fk a t = c ∧ fi a t = p) →
  (∀ a : ℕ, a < Fa.length → ∀ t : ℕ, t < fl a → ∀ b : ℕ, b < Fa.length → ∀ s : ℕ, s < fl b →
     fk a t = fk b s → fi a t = fi b s → (a = b ∧ t = s)) →
  ((∃ pick : ℕ → ℕ, (∀ c : ℕ, c < m → pick c < 3) ∧
      (∀ a : ℕ, a < Fa.length →
        (∑ t ∈ Finset.range (fl a), (if len (fk a t) = 3 ∧ pick (fk a t) = fi a t then (1 : ℕ) else 0)) % 2 = same a % 2)) ↔
   (∃ M : ℕ → ℕ, ∀ x : ℕ, pres x → (pres (M x) ∧ M (M x) = x ∧ adj x (M x)))) := by
  intro Cl Fa m len lit fl fk fi fj same onc pres adj _ bounds cover unique
  let W := L_lib_25809_aux.Vert m Fa.length len same
  have h (x) : x ∈ W ↔ pres x := L_lib_25809_aux.vert_iff
  have hh := L_lib_25809_aux.build (s := same)
    (fun a ha t ht => ⟨(bounds a ha t ht).1,(bounds a ha t ht).2.1⟩) cover unique
  rw [hh]
  constructor
  · rintro ⟨M,hM⟩
    exact ⟨M,fun x hx => let z := hM x ((h x).mpr hx); ⟨(h _).mp z.1,z.2⟩⟩
  · rintro ⟨M,hM⟩
    exact ⟨M,fun x hx => let z := hM x ((h x).mp hx); ⟨(h _).mpr z.1,z.2⟩⟩
