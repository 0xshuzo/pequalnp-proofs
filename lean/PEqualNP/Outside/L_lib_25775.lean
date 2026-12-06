import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25775_aux
open Finset

private def Pairing (s : Finset ℕ) (f : ℕ → ℕ) :=
  ∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ f x ≠ x

private theorem remove_pair {s : Finset ℕ} {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hne : y ≠ x) :
    ((s.erase x).erase y).card + 2 = s.card := by
  have hy' := mem_erase.mpr ⟨hne,hy⟩
  have hc₁ := card_erase_add_one hx
  have hc₂ := card_erase_add_one hy'
  omega

private theorem parity_iff_pair (s : Finset ℕ) : s.card % 2 = 0 ↔ ∃ f, Pairing s f := by
  have go (n : ℕ) : ∀ s : Finset ℕ, s.card = n → (s.card % 2 = 0 ↔ ∃ f, Pairing s f) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hn
      by_cases hz : s = ∅
      · subst s
        exact ⟨fun _ => ⟨id,by simp [Pairing]⟩,by simp⟩
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hz
      constructor
      · intro h
        have hn' : 2 ≤ s.card := by
          have := card_pos.mpr ⟨x,hx⟩
          omega
        have hy' : (s.erase x).Nonempty := card_pos.mp (by have := card_erase_add_one hx; omega)
        obtain ⟨y,hy⟩ := hy'
        obtain ⟨hyx,hys⟩ := mem_erase.mp hy
        let S := (s.erase x).erase y
        have hcard : S.card + 2 = s.card := remove_pair hx hys hyx
        obtain ⟨f,hf⟩ := (ih S.card (by omega) S rfl).mp (by omega)
        let g (z : ℕ) := if z = x then y else if z = y then x else f z
        refine ⟨g,?_⟩
        intro z hz
        by_cases hzx : z = x
        · subst z
          simp [g,hyx,hys]
        by_cases hzy : z = y
        · subst z
          simp [g,hyx,hx,Ne.symm hyx]
        have hzS : z ∈ S := mem_erase.mpr ⟨hzy,mem_erase.mpr ⟨hzx,hz⟩⟩
        obtain ⟨hfS,hff,hne⟩ := hf z hzS
        obtain ⟨hfy,hfX⟩ := mem_erase.mp (show f z ∈ (s.erase x).erase y from hfS)
        obtain ⟨hfx,hfs⟩ := mem_erase.mp hfX
        simpa [g,hzx,hzy,hfx,hfy] using (show f z ∈ s ∧ f (f z) = z ∧ f z ≠ z from ⟨hfs,hff,hne⟩)
      · rintro ⟨f,hf⟩
        obtain ⟨hy,hyx,hyne⟩ := hf x hx
        let S := (s.erase x).erase (f x)
        have hc : S.card + 2 = s.card := remove_pair hx hy hyne
        have hS : Pairing S f := by
          intro z hz
          obtain ⟨hzy,hzX⟩ := mem_erase.mp (show z ∈ (s.erase x).erase (f x) from hz)
          obtain ⟨hzx,hzs⟩ := mem_erase.mp hzX
          obtain ⟨hfs,hff,hne⟩ := hf z hzs
          have hfx : f z ≠ x := fun e => hzy (by rw [← hff,e])
          have hfy : f z ≠ f x := fun e => hzx (by rw [← hff,e,hyx])
          exact ⟨mem_erase.mpr ⟨hfy,mem_erase.mpr ⟨hfx,hfs⟩⟩,hff,hne⟩
        have := (ih S.card (by omega) S rfl).mpr ⟨f,hS⟩
        omega
  exact go _ s rfl

private def portCode (c p : ℕ) := 4*c+p

private theorem code_div (c p : ℕ) (hp : p < 4) : portCode c p / 4 = c := by unfold portCode; omega
private theorem code_mod (c p : ℕ) (hp : p < 4) : portCode c p % 4 = p := by unfold portCode; omega
private theorem code_self (x : ℕ) : portCode (x/4) (x % 4) = x := by unfold portCode; omega

private theorem patch_match {g : Type*} (B : g → Finset ℕ) (P : ℕ → Prop) (A : ℕ → ℕ → Prop)
    (hcover : ∀ x, P x → ∃ i, x ∈ B i) (hP : ∀ i x, x ∈ B i → P x)
    (uniq : ∀ i j x, x ∈ B i → x ∈ B j → i = j)
    (hlocal : ∀ i, ∃ f : ℕ → ℕ, ∀ x ∈ B i, f x ∈ B i ∧ f (f x) = x ∧ A x (f x)) :
    ∃ f : ℕ → ℕ, ∀ x, P x → P (f x) ∧ f (f x) = x ∧ A x (f x) := by
  classical
  choose f hf using hlocal
  let b (x : ℕ) (hx : P x) := Classical.choose (hcover x hx)
  let M (x : ℕ) := if hx : P x then f (b x hx) x else 0
  refine ⟨M,?_⟩
  intro x hx
  have hm : x ∈ B (b x hx) := Classical.choose_spec (hcover x hx)
  obtain ⟨hfm,hinv,hadj⟩ := hf _ x hm
  have hpres := hP _ _ hfm
  have he : b (f (b x hx) x) hpres = b x hx :=
    uniq _ _ _ (Classical.choose_spec (hcover _ hpres)) hfm
  simp only [M,dif_pos hx,dif_pos hpres,he]
  exact ⟨hpres,hinv,hadj⟩

end PEqualNP.Outside.L_lib_25775_aux

theorem PEqualNP.Outside.L_lib_25775 :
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
  let xtra : ℕ → Prop := fun a =>
    ((∑ t ∈ Finset.range (fl a), (if len (fk a t) = 3 then (1 : ℕ) else 0)) + same a) % 2 = 1
  let onf : ℕ → ℕ → Prop := fun a x => ∃ t : ℕ, t < fl a ∧ fk a t = x / 4 ∧ fi a t = x % 4
  let pres : ℕ → Prop := fun x =>
    (x < 4 * m ∧ len (x / 4) = 3) ∨ (4 * m ≤ x ∧ x - 4 * m < Fa.length ∧ xtra (x - 4 * m))
  let adj : ℕ → ℕ → Prop := fun x y =>
    (x < 4 * m ∧ y < 4 * m ∧ x / 4 = y / 4 ∧ ((x % 4 = 3 ∧ y % 4 < 3) ∨ (y % 4 = 3 ∧ x % 4 < 3))) ∨
    (x < 4 * m ∧ y < 4 * m ∧ x % 4 < 3 ∧ y % 4 < 3 ∧ x ≠ y ∧ (∃ a : ℕ, a < Fa.length ∧ onf a x ∧ onf a y)) ∨
    (x < 4 * m ∧ x % 4 < 3 ∧ 4 * m ≤ y ∧ y - 4 * m < Fa.length ∧ onf (y - 4 * m) x) ∨
    (y < 4 * m ∧ y % 4 < 3 ∧ 4 * m ≤ x ∧ x - 4 * m < Fa.length ∧ onf (x - 4 * m) y)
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
  open L_lib_25775_aux Finset in
  classical
  intro Cl Fa m len lit fl fk fi fj same xtra onf pres adj hlen hcorner hcover huniq
  let cen (c : ℕ) := portCode c 3
  let face (a : ℕ) := 4*m+a
  let ports (a : ℕ) := ((range (fl a)).filter (fun t => len (fk a t) = 3)).image (fun t => portCode (fk a t) (fi a t))
  let Rem (a : ℕ) (p : ℕ → ℕ) := (ports a).filter (fun x => p (x/4) ≠ x % 4)
  let Part (a : ℕ) (p : ℕ → ℕ) := if xtra a then insert (face a) (Rem a p) else Rem a p
  have port_spec (a x : ℕ) (ha : a < Fa.length) :
      x ∈ ports a ↔ x < 4*m ∧ x % 4 < 3 ∧ len (x/4) = 3 ∧ onf a x := by
    constructor
    · intro hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨ht,h3⟩ := mem_filter.mp hu
      obtain ⟨hc,hp,_⟩ := hcorner a ha u (mem_range.mp ht)
      have hp' : fi a u < 4 := by omega
      refine ⟨by unfold portCode; omega,?_,?_,?_⟩
      · rw [code_mod _ _ hp']; omega
      · rwa [code_div _ _ hp']
      · exact ⟨u,mem_range.mp ht,(code_div _ _ hp').symm,(code_mod _ _ hp').symm⟩
    · rintro ⟨_,_,h3,⟨t,ht,hk,hi⟩⟩
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,hk ▸ h3⟩,by rw [hk,hi,code_self]⟩
  have owner (a b x : ℕ) (ha : a < Fa.length) (hb : b < Fa.length) (hx : onf a x) (hy : onf b x) :
      a = b := by
    obtain ⟨t,ht,hk,hi⟩ := hx
    obtain ⟨u,hu,hk',hi'⟩ := hy
    exact (huniq a ha t ht b hb u hu (hk.trans hk'.symm) (hi.trans hi'.symm)).1
  have allFace (x : ℕ) (hx : x < 4*m) (hp : x % 4 < len (x/4)) :
      ∃ a, a < Fa.length ∧ onf a x := hcover (x/4) (by omega) (x % 4) hp
  have rmem (a x : ℕ) (p : ℕ → ℕ) (ha : a < Fa.length) :
      x ∈ Rem a p ↔ (x < 4*m ∧ x % 4 < 3 ∧ len (x/4) = 3 ∧ onf a x ∧ p (x/4) ≠ x % 4) := by
    simp only [Rem,mem_filter,port_spec _ _ ha,and_assoc]
  have pmem (a x : ℕ) (p : ℕ → ℕ) :
      x ∈ Part a p ↔ x ∈ Rem a p ∨ (x = face a ∧ xtra a) := by
    by_cases hx : xtra a <;> simp [Part,hx,or_comm]
  have face_diff (a : ℕ) : face a - 4*m = a := by simp [face]
  have face_hi (a : ℕ) : 4*m ≤ face a := by dsimp [face]; omega
  have adj_sym (x y : ℕ) (h : adj x y) : adj y x := by
    rcases h with ⟨hx,hy,he,hp⟩ | ⟨hx,hy,hp,hq,hn,a,ha,hu,hv⟩ | h | h
    · exact Or.inl ⟨hy,hx,he.symm,hp.symm⟩
    · exact Or.inr (Or.inl ⟨hy,hx,hq,hp,Ne.symm hn,a,ha,hv,hu⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  have rem_count (a : ℕ) (ha : a < Fa.length) (p : ℕ → ℕ) :
      (Part a p).card % 2 = 0 ↔
      (∑ t ∈ range (fl a), (if len (fk a t) = 3 ∧ p (fk a t) = fi a t then (1 : ℕ) else 0)) % 2 = same a % 2 := by
    let Q := (range (fl a)).filter (fun t => len (fk a t) = 3)
    let J := fun t => portCode (fk a t) (fi a t)
    have inj : ∀ t ∈ Q, ∀ u ∈ Q, J t = J u → t = u := by
      intro t ht u hu he
      obtain ⟨htr,hT⟩ := mem_filter.mp ht
      obtain ⟨hur,hU⟩ := mem_filter.mp hu
      have hp := (hcorner a ha t (mem_range.mp htr)).2.1
      have hq := (hcorner a ha u (mem_range.mp hur)).2.1
      have ht4 : fi a t < 4 := by omega
      have hu4 : fi a u < 4 := by omega
      have hd := congrArg (fun z : ℕ => z/4) he
      have hm := congrArg (fun z : ℕ => z % 4) he
      dsimp [J] at hd hm
      rw [code_div _ _ ht4, code_div _ _ hu4] at hd
      rw [code_mod _ _ ht4, code_mod _ _ hu4] at hm
      exact (huniq a ha t (mem_range.mp htr) a ha u (mem_range.mp hur) hd hm).2
    let H := (ports a).filter (fun x => p (x/4) = x % 4)
    have heH : H = (((range (fl a)).filter (fun t => len (fk a t) = 3 ∧ p (fk a t) = fi a t)).image J) := by
      ext x
      simp only [H,ports,mem_filter,mem_image]
      constructor
      · rintro ⟨⟨t,⟨ht,hT⟩,rfl⟩,hx⟩
        have hp := (hcorner a ha t (mem_range.mp ht)).2.1
        have hp' : fi a t < 4 := by omega
        change p (J t / 4) = J t % 4 at hx
        dsimp only [J] at hx
        rw [code_div _ _ hp',code_mod _ _ hp'] at hx
        exact ⟨t,⟨ht,hT,hx⟩,rfl⟩
      · rintro ⟨t,⟨ht,hT,he⟩,rfl⟩
        have hp := (hcorner a ha t (mem_range.mp ht)).2.1
        have hp' : fi a t < 4 := by omega
        refine ⟨⟨t,⟨ht,hT⟩,rfl⟩,?_⟩
        dsimp only [J]
        rw [code_div _ _ hp',code_mod _ _ hp']
        exact he
    let num := ∑ t ∈ range (fl a), (if len (fk a t) = 3 then (1 : ℕ) else 0)
    let sel := ∑ t ∈ range (fl a), (if len (fk a t) = 3 ∧ p (fk a t) = fi a t then (1 : ℕ) else 0)
    have hn : (ports a).card = num := by
      change (Q.image J).card = _
      rw [card_image_of_injOn inj]
      exact Finset.card_filter _ _
    have hs : H.card = sel := by
      rw [heH,card_image_of_injOn]
      · exact Finset.card_filter _ _
      · intro x hx y hy
        have hx' := mem_filter.mp hx
        have hy' := mem_filter.mp hy
        exact inj x (mem_filter.mpr ⟨hx'.1,hx'.2.1⟩) y (mem_filter.mpr ⟨hy'.1,hy'.2.1⟩)
    have hadd := card_filter_add_card_filter_not (s := ports a) (fun x => p (x/4) = x % 4)
    change H.card + (Rem a p).card = (ports a).card at hadd
    rw [hn,hs] at hadd
    have hx : xtra a ↔ (num + same a) % 2 = 1 := Iff.rfl
    have hnot : face a ∉ Rem a p := fun h => (not_lt_of_ge (face_hi a)) ((rmem a (face a) p ha).mp h).1
    change (Part a p).card % 2 = 0 ↔ sel % 2 = same a % 2
    by_cases hp' : xtra a
    · have h := hx.mp hp'
      simp only [Part,if_pos hp',card_insert_of_notMem hnot]
      omega
    · have h := not_congr hx |>.mp hp'
      simp only [Part,if_neg hp']
      omega
  constructor
  · rintro ⟨p,hp,hpar⟩
    let B (k : ℕ ⊕ ℕ) : Finset ℕ := match k with
      | .inl c => if c < m ∧ len c = 3 then {cen c,portCode c (p c)} else ∅
      | .inr a => if a < Fa.length then Part a p else ∅
    have cmem (c x : ℕ) : x ∈ B (.inl c) ↔
        c < m ∧ len c = 3 ∧ (x = cen c ∨ x = portCode c (p c)) := by
      by_cases h : c < m ∧ len c = 3
      · simp [B,h,h.1,h.2]
      · simp [B,h,show ¬(c < m ∧ len c = 3 ∧ (x = cen c ∨ x = portCode c (p c))) from fun h' => h ⟨h'.1,h'.2.1⟩]
    have fmem (a x : ℕ) : x ∈ B (.inr a) ↔ a < Fa.length ∧ x ∈ Part a p := by
      by_cases h : a < Fa.length <;> simp [B,h]
    have chars (c x : ℕ) (hx : x ∈ B (.inl c)) :
        x < 4*m ∧ x/4 = c ∧ (x % 4 = 3 ∨ x % 4 = p (x/4)) ∧ len (x/4) = 3 := by
      obtain ⟨hc,h3,h | h⟩ := (cmem c x).mp hx <;> subst x
      · have hd : cen c / 4 = c := code_div c 3 (by decide)
        exact ⟨by unfold cen portCode; omega,hd,Or.inl (code_mod c 3 (by decide)),by rwa [hd]⟩
      · have hpc := hp c hc
        have h4 : p c < 4 := by omega
        refine ⟨by unfold portCode; omega,code_div _ _ h4,Or.inr ?_,?_⟩
        · rw [code_mod _ _ h4,code_div _ _ h4]
        · rwa [code_div _ _ h4]
    have hP (k : ℕ ⊕ ℕ) (x : ℕ) (hx : x ∈ B k) : pres x := by
      cases k with
      | inl c => exact Or.inl ⟨(chars c x hx).1,(chars c x hx).2.2.2⟩
      | inr a =>
        obtain ⟨ha,hm⟩ := (fmem a x).mp hx
        rcases (pmem a x p).mp hm with hm | ⟨rfl,ht⟩
        · let q := (rmem a x p ha).mp hm
          exact Or.inl ⟨q.1,q.2.2.1⟩
        · exact Or.inr ⟨face_hi a,by rwa [face_diff],by rwa [face_diff]⟩
    have hcvr (x : ℕ) (hx : pres x) : ∃ k, x ∈ B k := by
      rcases hx with ⟨hl,h3⟩ | ⟨hl,ha,he⟩
      · have hc : x/4 < m := by omega
        by_cases h : x % 4 = 3 ∨ x % 4 = p (x/4)
        · refine ⟨.inl (x/4),(cmem _ _).mpr ⟨hc,h3,?_⟩⟩
          rcases h with h | h
          · exact Or.inl (by simpa only [cen,h] using (code_self x).symm)
          · exact Or.inr (by simpa only [h] using (code_self x).symm)
        · have ht : x % 4 < 3 := by omega
          obtain ⟨a,ha,ho⟩ := allFace x hl (by omega)
          exact ⟨.inr a,(fmem _ _).mpr ⟨ha,(pmem _ _ _).mpr (Or.inl
            ((rmem _ _ _ ha).mpr ⟨hl,ht,h3,ho,by omega⟩))⟩⟩
      · refine ⟨.inr (x-4*m),(fmem _ _).mpr ⟨ha,(pmem _ _ _).mpr (Or.inr ⟨?_,he⟩)⟩⟩
        dsimp [face]; omega
    have disj (c a x : ℕ) (hc : x ∈ B (.inl c)) (ha : x ∈ B (.inr a)) : False := by
      obtain ⟨hx,_,hsel,_⟩ := chars c x hc
      obtain ⟨hFa,hPart⟩ := (fmem a x).mp ha
      rcases (pmem _ _ _).mp hPart with hh | ⟨rfl,_⟩
      · obtain ⟨_,hp,_,_,hns⟩ := (rmem _ _ _ hFa).mp hh
        omega
      · exact (not_lt_of_ge (face_hi a)) hx
    have unique (a b : ℕ ⊕ ℕ) (x : ℕ) (ha : x ∈ B a) (hb : x ∈ B b) : a = b := by
      cases a with
      | inl c =>
        cases b with
        | inl d => exact congrArg Sum.inl ((chars c x ha).2.1.symm.trans (chars d x hb).2.1)
        | inr d => exact (disj c d x ha hb).elim
      | inr c =>
        cases b with
        | inl d => exact (disj d c x hb ha).elim
        | inr d =>
          obtain ⟨hc,hc'⟩ := (fmem c x).mp ha
          obtain ⟨hd,hd'⟩ := (fmem d x).mp hb
          rcases (pmem _ _ _).mp hc' with hc' | ⟨he,_⟩ <;>
            rcases (pmem _ _ _).mp hd' with hd' | ⟨hf,_⟩
          · exact congrArg Sum.inr (owner _ _ _ hc hd ((rmem _ _ _ hc).mp hc').2.2.2.1
              ((rmem _ _ _ hd).mp hd').2.2.2.1)
          · exact (not_lt_of_ge (hf ▸ face_hi d)) ((rmem _ _ _ hc).mp hc').1 |>.elim
          · exact (not_lt_of_ge (he ▸ face_hi c)) ((rmem _ _ _ hd).mp hd').1 |>.elim
          · exact congrArg Sum.inr (by dsimp [face] at he hf; omega)
    apply patch_match B pres adj hcvr hP unique
    intro k
    cases k with
    | inl c =>
      by_cases hc : c < m ∧ len c = 3
      · have hpc := hp c hc.1
        have hw : adj (cen c) (portCode c (p c)) := by
          apply Or.inl
          have hcp : p c < 4 := by omega
          dsimp only [cen]
          refine ⟨by unfold portCode; omega,by unfold portCode; omega,?_,?_⟩
          · simp [code_div _ _ (by decide : 3 < 4),code_div _ _ hcp]
          · exact Or.inl ⟨code_mod _ _ (by decide),by rwa [code_mod _ _ hcp]⟩
        have hd : portCode c (p c) ≠ cen c := by unfold cen portCode; omega
        refine ⟨fun x => if x = cen c then portCode c (p c) else cen c,?_⟩
        intro x hx
        rcases (cmem c x).mp hx with ⟨_,_,rfl | rfl⟩
        · simp [hd,(cmem c _).mpr ⟨hc.1,hc.2,Or.inr rfl⟩,hw]
        · simp [hd,(cmem c _).mpr ⟨hc.1,hc.2,Or.inl rfl⟩,adj_sym _ _ hw]
      · exact ⟨id,by simp [B,hc]⟩
    | inr a =>
      by_cases ha : a < Fa.length
      · obtain ⟨F,hF⟩ := (parity_iff_pair (Part a p)).mp ((rem_count a ha p).mpr (hpar a ha))
        refine ⟨F,?_⟩
        intro x hx
        have hx' := ((fmem a x).mp hx).2
        obtain ⟨hy,hi,hn⟩ := hF x hx'
        refine ⟨(fmem a _).mpr ⟨ha,hy⟩,hi,?_⟩
        rcases (pmem _ _ _).mp hx' with hR | ⟨he,_⟩ <;> rcases (pmem _ _ _).mp hy with hR' | ⟨he',_⟩
        · obtain ⟨hl,hp,_,ho,_⟩ := (rmem _ _ _ ha).mp hR
          obtain ⟨hl',hp',_,ho',_⟩ := (rmem _ _ _ ha).mp hR'
          exact Or.inr (Or.inl ⟨hl,hl',hp,hp',Ne.symm hn,a,ha,ho,ho'⟩)
        · obtain ⟨hl,hp,_,ho,_⟩ := (rmem _ _ _ ha).mp hR
          have hsub : F x - 4*m = a := he'.symm ▸ face_diff a
          exact Or.inr (Or.inr (Or.inl ⟨hl,hp,he' ▸ face_hi a,by rwa [hsub],by rwa [hsub]⟩))
        · obtain ⟨hl,hp,_,ho,_⟩ := (rmem _ _ _ ha).mp hR'
          have hsub : x - 4*m = a := he.symm ▸ face_diff a
          exact Or.inr (Or.inr (Or.inr ⟨hl,hp,he ▸ face_hi a,by rwa [hsub],by rwa [hsub]⟩))
        · exact (hn (he'.trans he.symm)).elim
      · exact ⟨id,by simp [B,ha]⟩
  · rintro ⟨M,hM⟩
    let p (c : ℕ) := if len c = 3 then M (cen c) % 4 else 0
    have center (c : ℕ) (hc : c < m) (h3 : len c = 3) :
        p c < 3 ∧ M (cen c) = portCode c (p c) := by
      have hdiv : cen c / 4 = c := code_div _ _ (by decide)
      have hmod : cen c % 4 = 3 := code_mod _ _ (by decide)
      have hlo : cen c < 4*m := by unfold cen portCode; omega
      obtain ⟨_,_,ha⟩ := hM (cen c) (Or.inl ⟨hlo,by rwa [hdiv]⟩)
      rcases ha with ⟨_,_,hcd,hh | hh⟩ | ⟨_,_,hbad,_,_,_⟩ | ⟨_,hbad,_,_,_⟩ | ⟨_,_,hbad,_,_⟩
      · rw [hdiv] at hcd
        have hss : p c = M (cen c) % 4 := by simp [p,h3]
        refine ⟨hss ▸ hh.2,?_⟩
        calc
          M (cen c) = portCode (M (cen c) / 4) (M (cen c) % 4) := (code_self _).symm
          _ = _ := by rw [← hcd,← hss]
      all_goals omega
    have picked (x : ℕ) (hx : x < 4*m) (h3 : len (x/4) = 3) (hsel : p (x/4) = x % 4) :
        M x = cen (x/4) := by
      have he := (center (x/4) (by omega) h3).2
      rw [hsel,code_self] at he
      have hpres : pres (cen (x/4)) := Or.inl ⟨by unfold cen portCode; omega,
        by simpa only [cen,code_div _ _ (by decide : 3 < 4)] using h3⟩
      simpa only [he] using (hM _ hpres).2.1
    refine ⟨p,fun c hc => ?_,fun a ha => ?_⟩
    · by_cases h3 : len c = 3
      · exact (center _ hc h3).1
      · simp [p,h3]
    apply (rem_count a ha p).mp
    apply (parity_iff_pair (Part a p)).mpr
    refine ⟨M,?_⟩
    intro x hx
    rcases (pmem _ _ _).mp hx with hx | ⟨rfl,hxt⟩
    · obtain ⟨hx,hxp,hx3,hon,hns⟩ := (rmem _ _ _ ha).mp hx
      obtain ⟨hpres,hinv,hadj⟩ := hM x (Or.inl ⟨hx,hx3⟩)
      have hneq (y : ℕ) (h : adj x y) : y ≠ x := by
        intro hxy
        subst y
        rcases h with ⟨_,_,_,h | h⟩ | ⟨_,_,_,_,h,_⟩ | ⟨_,_,h,_,_⟩ | ⟨_,_,h,_,_⟩ <;> omega
      refine ⟨?_,hinv,hneq _ hadj⟩
      rcases hadj with ⟨_,hyl,hcd,hh | hh⟩ | ⟨_,hyl,_,hyp,_,b,hb,hob,hoy⟩ | ⟨_,_,hyl,hyf,ho⟩ | ⟨_,_,hbad,_,_⟩
      · omega
      · have he := (center (x/4) (by omega) hx3).2
        have hy : M x = cen (x/4) := by
          calc
            M x = portCode (M x / 4) (M x % 4) := (code_self _).symm
            _ = _ := by simp only [cen,← hcd,hh.1]
        rw [← hy,hinv] at he
        have hc := congrArg (fun z : ℕ => z % 4) he
        rw [code_mod (x/4) (p (x/4)) (by have := (center (x/4) (by omega) hx3).1; omega)] at hc
        exact (hns hc.symm).elim
      · have h3 : len (M x / 4) = 3 := by rcases hpres with h | h; exact h.2; omega
        have hb' := owner a b x ha hb hon hob
        subst b
        have hno : p (M x / 4) ≠ M x % 4 := by
          intro hz
          have hh := picked (M x) hyl h3 hz
          rw [hinv] at hh
          have h := congrArg (fun z : ℕ => z % 4) hh
          simp only [cen,code_mod _ _ (by decide : 3 < 4)] at h
          omega
        exact (pmem _ _ _).mpr (Or.inl ((rmem _ _ _ ha).mpr ⟨hyl,hyp,h3,hoy,hno⟩))
      · have hb := owner a (M x - 4*m) x ha hyf hon ho
        have hy : M x = face a := by unfold face; omega
        have ht : xtra a := by
          rcases hpres with ⟨h,_⟩ | ⟨_,_,h⟩
          · omega
          · exact hb.symm ▸ h
        exact (pmem _ _ _).mpr (Or.inr ⟨hy,ht⟩)
      · omega
    · obtain ⟨hy,hinv,hadj⟩ := hM (face a) (Or.inr ⟨face_hi a,by rwa [face_diff],by rwa [face_diff]⟩)
      rcases hadj with ⟨hbad,_,_,_⟩ | ⟨hbad,_,_,_,_,_⟩ | ⟨hbad,_,_,_,_⟩ | ⟨hyl,hyp,_,_,hon⟩
      · exact (not_lt_of_ge (face_hi a) hbad).elim
      · exact (not_lt_of_ge (face_hi a) hbad).elim
      · exact (not_lt_of_ge (face_hi a) hbad).elim
      · have h3 : len (M (face a) / 4) = 3 := by rcases hy with h | h; exact h.2; omega
        have hns : p (M (face a) / 4) ≠ M (face a) % 4 := by
          intro hp'
          have he := picked _ hyl h3 hp'
          rw [hinv] at he
          have hh : cen (M (face a) / 4) < 4*m := by unfold cen portCode; omega
          exact (not_lt_of_ge (face_hi a)) (he ▸ hh)
        rw [face_diff] at hon
        exact ⟨(pmem _ _ _).mpr (Or.inl ((rmem _ _ _ ha).mpr ⟨hyl,hyp,h3,hon,hns⟩)),
          hinv,ne_of_lt (hyl.trans_le (face_hi a))⟩
