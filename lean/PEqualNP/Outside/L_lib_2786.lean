import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2786_aux

open Finset

private theorem lastColor (r b u v : Fin 3) :
    r ≠ b → u ≠ r → u ≠ b → v ≠ r → v ≠ b → u = v := by
  omega

private theorem covers {n d : ℕ} (loc : Fin (2*n+3) → Fin (2*n+3) → Fin d)
    (unique : ∀ u v a b, u < v → a < b → loc u v = loc a b → u = a ∧ v = b) :
    ∃ marks : Finset (Fin d), marks.card = 2*n ∧
    (∀ j ∈ marks, ∃ u v : Fin (2*n+3), u < v ∧ loc u v = j) ∧
    ∀ (base : Fin d → Bool) (B : (Fin d → Bool) → Bool),
    (∀ x : Fin d → Bool,
      (∀ j, (∀ u v : Fin (2*n+3), u < v → loc u v ≠ j) → x j = base j) →
      (B x = true ↔ ∃ c : Fin (2*n+3) → Fin 3, ∀ u v : Fin (2*n+3), u < v →
        x (loc u v) = true ∨ c u ≠ c v)) →
      ∀ S : Finset (Fin d),
        let k := min (marks ∩ S).card (marks \ S).card
        ∃ (a b : Fin k ↪ Fin d) (fixed : Fin d → Bool),
          (∀ i, a i ∈ marks ∩ S ∧ b i ∈ (marks \ S)) ∧
          (∀ j, (∀ u v : Fin (2*n+3), u < v → loc u v ≠ j) → fixed j = base j) ∧
          ∀ x : Fin d → Bool,
            (∀ j, (∀ i, a i ≠ j) → (∀ i, b i ≠ j) → x j = fixed j) →
            (B x = true ↔ ∀ i, x (a i) = true ∨ x (b i) = true) := by
  classical
  let r : Fin (2*n+3) := ⟨0, by omega⟩
  let b₀ : Fin (2*n+3) := ⟨1, by omega⟩
  let v (p : Fin (2*n)) : Fin (2*n+3) := ⟨p.val+3, by omega⟩
  have hrv (p : Fin (2*n)) : r < v p := by change 0 < p.val+3; omega
  have hbv (p : Fin (2*n)) : b₀ < v p := by change 1 < p.val+3; omega
  have hrb : r < b₀ := by change (0 : ℕ) < 1; exact Nat.zero_lt_one
  have hv : Function.Injective v := by
    intro p q h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change p.val+3 = q.val+3 at hh
    omega
  let mark : Fin (2*n) ↪ Fin d := ⟨fun p => loc r (v p),
    fun _ _ h => hv (unique _ _ _ _ (hrv _) (hrv _) h).2⟩
  let marks := univ.map mark
  refine ⟨marks, by simp [marks], ?_, ?_⟩
  · intro j hj
    obtain ⟨p,_,rfl⟩ := mem_map.mp hj
    exact ⟨r,v p,hrv p,rfl⟩
  intro base B hb S k
  have hkA : k ≤ (marks∩S).card := min_le_left _ _
  have hkB : k ≤ (marks\S).card := min_le_right _ _
  obtain ⟨aa⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k) (β := ↥(marks∩S)) (by simpa only [Fintype.card_fin,Fintype.card_coe] using hkA)
  obtain ⟨bb⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k) (β := ↥(marks\S)) (by simpa only [Fintype.card_fin,Fintype.card_coe] using hkB)
  let a : Fin k ↪ Fin d := aa.trans (Function.Embedding.subtype _)
  let b : Fin k ↪ Fin d := bb.trans (Function.Embedding.subtype _)
  have ha (i : Fin k) : a i ∈ marks∩S := (aa i).property
  have hbb (i : Fin k) : b i ∈ marks\S := (bb i).property
  have hdist (i j : Fin k) : a i ≠ b j := by
    intro h
    exact (mem_sdiff.mp (hbb j)).2 (h ▸ (mem_inter.mp (ha i)).2)
  have getA (i : Fin k) : ∃ p, mark p = a i := by
    obtain ⟨p,_,hp⟩ := mem_map.mp (mem_inter.mp (ha i)).1
    exact ⟨p,hp⟩
  have getB (i : Fin k) : ∃ p, mark p = b i := by
    obtain ⟨p,_,hp⟩ := mem_map.mp (mem_sdiff.mp (hbb i)).1
    exact ⟨p,hp⟩
  choose p hp using getA
  choose q hq using getB
  have pinj : Function.Injective p := fun i j h =>
    a.injective ((hp i).symm.trans ((congrArg mark h).trans (hp j)))
  have qinj : Function.Injective q := fun i j h =>
    b.injective ((hq i).symm.trans ((congrArg mark h).trans (hq j)))
  have pdist (i j : Fin k) : p i ≠ q j := fun h =>
    hdist i j ((hp i).symm.trans ((congrArg mark h).trans (hq j)))
  let forced (u w : Fin (2*n+3)) :=
    (u=r ∧ w=b₀) ∨ (u=b₀ ∧ b₀<w) ∨
    ∃ i, (u=v (p i) ∧ w=v (q i)) ∨ (u=v (q i) ∧ w=v (p i))
  let fixed (j : Fin d) :=
    if ∃ u w, u < w ∧ loc u w = j ∧ forced u w then false
    else if ∃ u w, u < w ∧ loc u w = j then true else base j
  have hnoForced (s : Fin (2*n)) : ¬ forced r (v s) := by
    rintro (⟨_,hh⟩ | ⟨hh,_⟩ | ⟨i, ⟨he,_⟩ | ⟨he,_⟩⟩)
    · exact (ne_of_gt (hbv s)) hh
    · exact (ne_of_lt hrb) hh
    · exact (ne_of_lt (hrv (p i))) he
    · exact (ne_of_lt (hrv (q i))) he
  have fixedOutside (j : Fin d) (hj : ∀ u w, u < w → loc u w ≠ j) : fixed j = base j := by
    have h : ¬ ∃ u w, u < w ∧ loc u w = j := by
      rintro ⟨u,w,huw,he⟩
      exact hj u w huw he
    have h' : ¬ ∃ u w, u < w ∧ loc u w = j ∧ forced u w := by
      rintro ⟨u,w,huw,he,_⟩
      exact h ⟨u,w,huw,he⟩
    simp [fixed,h,h']
  have fixedEdge (u w) (huw : u < w) : fixed (loc u w) = if forced u w then false else true := by
    by_cases hf : forced u w
    · have hh : ∃ a b, a < b ∧ loc a b = loc u w ∧ forced a b := ⟨u,w,huw,rfl,hf⟩
      simp [fixed,hf,hh]
    · have hh : ¬ ∃ a b, a < b ∧ loc a b = loc u w ∧ forced a b := by
        rintro ⟨a,b,hab,he,h⟩
        obtain ⟨rfl,rfl⟩ := unique _ _ _ _ hab huw he
        exact hf h
      simp [fixed,hf,hh,show ∃ a b, a < b ∧ loc a b = loc u w from ⟨u,w,huw,rfl⟩]
  have matchA (i : Fin k) : loc r (v (p i)) = a i := hp i
  have matchB (i : Fin k) : loc r (v (q i)) = b i := hq i
  refine ⟨a,b,fixed,fun i => ⟨ha i,hbb i⟩,fixedOutside,?_⟩
  intro x hx
  have outside (j : Fin d) (hj : ∀ u w, u < w → loc u w ≠ j) : x j = base j := by
    rw [hx j (fun i he => hj r (v (p i)) (hrv _) ((matchA i).trans he))
      (fun i he => hj r (v (q i)) (hrv _) ((matchB i).trans he)), fixedOutside j hj]
  rw [hb x outside]
  have forceZero (u w) (huw : u < w) (hf : forced u w) : x (loc u w) = false := by
    have noMark (s : Fin (2*n)) : loc r (v s) ≠ loc u w := by
      intro h
      obtain ⟨hr,hs⟩ := unique _ _ _ _ (hrv s) huw h
      exact hnoForced s (hr ▸ hs ▸ hf)
    rw [hx _ (fun i => (matchA i) ▸ noMark (p i))
      (fun i => (matchB i) ▸ noMark (q i)), fixedEdge _ _ huw, ite_eq_left hf]
  constructor
  · rintro ⟨c,hc⟩ i
    have hf (u w) (huw : u < w) (h : forced u w) : c u ≠ c w :=
      (hc _ _ huw).resolve_left (by simp [forceZero _ _ huw h])
    have hrb' := hf r b₀ hrb (Or.inl ⟨rfl,rfl⟩)
    have hpb := (hf b₀ (v (p i)) (hbv _) (Or.inr (Or.inl ⟨rfl,hbv _⟩))).symm
    have hqb := (hf b₀ (v (q i)) (hbv _) (Or.inr (Or.inl ⟨rfl,hbv _⟩))).symm
    have hpcq : c (v (p i)) ≠ c (v (q i)) := by
      rcases lt_or_gt_of_ne (fun h => pdist i i (hv h)) with h | h
      · exact hf _ _ h (Or.inr (Or.inr ⟨i,Or.inl ⟨rfl,rfl⟩⟩))
      · exact (hf _ _ h (Or.inr (Or.inr ⟨i,Or.inr ⟨rfl,rfl⟩⟩))).symm
    by_contra! h
    have hp' := ((hc r _ (hrv (p i))).resolve_left (by simpa [matchA] using h.1)).symm
    have hq' := ((hc r _ (hrv (q i))).resolve_left (by simpa [matchB] using h.2)).symm
    exact hpcq (lastColor _ _ _ _ hrb' hp' hpb hq' hqb)
  · intro released
    let select (i : Fin k) := if x (a i) then p i else q i
    let picked (u : Fin (2*n+3)) := ∃ i, u = v (select i)
    let c (u : Fin (2*n+3)) : Fin 3 :=
      if u=r then 0 else if u=b₀ then 1 else if picked u then 0 else 2
    have cr : c r = 0 := by simp [c]
    have cb : c b₀ = 1 := by simp [c,ne_of_gt hrb]
    have hPickP (i : Fin k) : picked (v (p i)) ↔ x (a i) = true := by
      constructor
      · rintro ⟨j,he⟩
        have hh := hv he
        by_cases hj : x (a j) = true
        · have h : i = j := pinj (by simpa [select,hj] using hh)
          simpa [h] using hj
        · exact (pdist i j (by simpa [select,hj] using hh)).elim
      · intro h
        exact ⟨i, by simp [select,h]⟩
    have hPickQ (i : Fin k) : picked (v (q i)) ↔ x (a i) = false := by
      constructor
      · rintro ⟨j,he⟩
        have hh := hv he
        cases hj : x (a j)
        · have h : i = j := qinj (by simpa [select,hj] using hh)
          simpa [h] using hj
        · exact (pdist j i (by simpa [select,hj] using hh.symm)).elim
      · intro h
        exact ⟨i, by simp [select,h]⟩
    have atP (i) : c (v (p i)) = if x (a i) then 0 else 2 := by
      simp [c,ne_of_gt (hrv _),ne_of_gt (hbv _),hPickP]
    have atQ (i) : c (v (q i)) = if x (a i) then 2 else 0 := by
      cases he : x (a i) <;> simp [c,ne_of_gt (hrv _),ne_of_gt (hbv _),hPickQ,he]
    have pairDifferent (i) : c (v (p i)) ≠ c (v (q i)) := by
      rw [atP,atQ]
      cases x (a i) <;> decide
    refine ⟨c,?_⟩
    intro u w huw
    by_cases hf : forced u w
    · right
      rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,h⟩ | ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · simp [cr,cb]
      · rw [cb]
        simp only [c,ne_of_gt h,ne_of_gt (hrb.trans h),ite_false]
        split_ifs <;> decide
      · exact pairDifferent i
      · exact (pairDifferent i).symm
    by_cases hpa : ∃ i, a i = loc u w
    · obtain ⟨i,he⟩ := hpa
      obtain ⟨rfl,rfl⟩ := unique _ _ _ _ (hrv (p i)) huw ((matchA i).trans he)
      rw [matchA,cr,atP]
      cases x (a i) <;> decide
    by_cases hqa : ∃ i, b i = loc u w
    · obtain ⟨i,he⟩ := hqa
      obtain ⟨rfl,rfl⟩ := unique _ _ _ _ (hrv (q i)) huw ((matchB i).trans he)
      rw [matchB,cr,atQ]
      rcases released i with h | h
      · simp [h]
      · exact Or.inl h
    · exact Or.inl (by rw [hx _ (fun i h => hpa ⟨i,h⟩)
        (fun i h => hqa ⟨i,h⟩), fixedEdge _ _ huw, ite_eq_right hf])

end PEqualNP.Outside.L_lib_2786_aux

theorem PEqualNP.Outside.L_lib_2786 :
    ∀ n d : ℕ,
  let V := Fin (2*n+3)
  ∀ loc : V → V → Fin d,
    (∀ u v a b : V, u < v → a < b → loc u v = loc a b → u = a ∧ v = b) →
    ∃ marks : Finset (Fin d), marks.card = 2*n ∧
    (∀ j ∈ marks, ∃ u v : V, u < v ∧ loc u v = j) ∧
    ∀ (base : Fin d → Bool) (B : (Fin d → Bool) → Bool),
    (∀ x : Fin d → Bool,
      (∀ j, (∀ u v : V, u < v → loc u v ≠ j) → x j = base j) →
      (B x = true ↔ ∃ c : V → Fin 3, ∀ u v : V, u < v →
        x (loc u v) = true ∨ c u ≠ c v)) →
      ∀ S : Finset (Fin d),
        let k := min (marks ∩ S).card (marks \ S).card
        ∃ (a b : Fin k ↪ Fin d) (fixed : Fin d → Bool),
          (∀ i, a i ∈ marks ∩ S ∧ b i ∈ (marks \ S)) ∧
          (∀ j, (∀ u v : V, u < v → loc u v ≠ j) → fixed j = base j) ∧
          ∀ x : Fin d → Bool,
            (∀ j, (∀ i, a i ≠ j) → (∀ i, b i ≠ j) → x j = fixed j) →
            (B x = true ↔ ∀ i, x (a i) = true ∨ x (b i) = true) := by
  intro n d
  exact PEqualNP.Outside.L_lib_2786_aux.covers
