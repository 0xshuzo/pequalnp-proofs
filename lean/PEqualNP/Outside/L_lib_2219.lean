import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2219_aux

open scoped Classical

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def avail (U : Finset α) (L : List (Finset α)) (S : Finset α) : Prop :=
  S ∈ L ∨ ∃ x ∈ U, S = {x}

lemma avail_input {U : Finset α} {L : List (Finset α)} {x : α} (hx : x ∈ U) :
    avail U L {x} := Or.inr ⟨x,hx,rfl⟩

lemma avail_cons {U : Finset α} {L : List (Finset α)} {S T : Finset α} :
    avail U (T::L) S ↔ S = T ∨ avail U L S := by
  simp only [avail,List.mem_cons,or_assoc]

lemma avail_append {U : Finset α} {L T : List (Finset α)} {S : Finset α}
    (h : avail U T S) : avail U (L++T) S :=
  h.imp (List.mem_append_right L) id

lemma avail_append_left {U : Finset α} {L T : List (Finset α)} {S : Finset α}
    (h : avail U L S) : avail U (L++T) S :=
  h.imp (List.mem_append_left T) id

inductive Build (U : Finset α) : List (Finset α) → Prop
  | nil : Build U []
  | join {L : List (Finset α)} {P Q : Finset α} :
      Build U L → avail U L P → avail U L Q → Build U ((P ∪ Q)::L)

lemma map_build {U : Finset α} {V : Finset β} (f : Finset α → Finset β)
    (hf : ∀ P Q, f (P ∪ Q) = f P ∪ f Q) {L : List (Finset α)} {B : List (Finset β)}
    (hL : Build U L) (hB : Build V B) (hi : ∀ x ∈ U, avail V B (f {x})) :
    Build V (L.map f ++ B) ∧ ∀ S, avail U L S → avail V (L.map f ++ B) (f S) := by
  induction hL with
  | nil =>
    refine ⟨hB,fun S hS => ?_⟩
    obtain h | ⟨x,hx,rfl⟩ := hS
    · exact (List.not_mem_nil h).elim
    · exact hi x hx
  | @join L P Q hL hp hq ih =>
    have hnew := Build.join ih.1 (ih.2 _ hp) (ih.2 _ hq)
    simp only [List.map_cons,List.cons_append,hf]
    refine ⟨hnew,?_⟩
    intro S hS
    rcases avail_cons.mp hS with rfl | he
    · exact avail_cons.mpr (Or.inl (hf _ _))
    · exact avail_cons.mpr (Or.inr (ih.2 _ he))

lemma avail_sub {U : Finset α} {L : List (Finset α)} (h : Build U L) :
    ∀ S, avail U L S → S ⊆ U := by
  induction h with
  | nil =>
    intro S hS
    rcases hS with h | ⟨x,hx,rfl⟩
    · exact (List.not_mem_nil h).elim
    · exact Finset.singleton_subset_iff.mpr hx
  | @join L P Q hL hp hq ih =>
    intro S hS
    rcases avail_cons.mp hS with rfl | he
    · exact Finset.union_subset (ih _ hp) (ih _ hq)
    · exact ih _ he

lemma erase_union {P Q : Finset α} (x : α) :
    (P ∪ Q).erase x = P.erase x ∪ Q.erase x := by
  ext y
  simp only [Finset.mem_erase,Finset.mem_union]
  tauto

def discard (U : Finset α) (x : α) (L : List (Finset α)) (S : Finset α) : Prop :=
  S.erase x = U.erase x ∨ ∃ T, avail U L T ∧ S.erase x = T.erase x

noncomputable def saved (U : Finset α) (x : α) : List (Finset α) → Finset (Finset α)
  | [] => ∅
  | S::L => if discard U x L S then insert S (saved U x L) else saved U x L

lemma saved_tail (U : Finset α) (x : α) (L : List (Finset α)) (S : Finset α) :
    saved U x L ⊆ saved U x (S::L) := by
  intro T ht
  by_cases h : discard U x L S <;> simp [saved,h,ht]

lemma save_full {U : Finset α} {x : α} {L : List (Finset α)}
    (h : U.erase x ∈ L) : U.erase x ∈ saved U x L := by
  induction L with
  | nil => exact (List.not_mem_nil h).elim
  | cons S L ih =>
    rcases List.mem_cons.mp h with h | h
    · subst S
      have he : discard U x L (U.erase x) := Or.inl Finset.erase_idem
      simp [saved,he]
    · exact saved_tail _ _ _ _ (ih h)

lemma save_first {U : Finset α} {x : α} {L : List (Finset α)} (h : Build U L) :
    ∀ S, avail U L S → x ∈ S → S ≠ {x} →
      ∃ T ∈ saved U x L, x ∈ T ∧ T ≠ {x} ∧ T ⊆ S := by
  induction h with
  | nil =>
    intro S hS hx hn
    rcases hS with h | ⟨y,hy,rfl⟩
    · exact (List.not_mem_nil h).elim
    · exact (hn (congrArg (fun z => ({z} : Finset α)) (Finset.mem_singleton.mp hx).symm)).elim
  | @join L P Q hL hp hq ih =>
    intro S hS hx hn
    have lift_old (R : Finset α) (hr : avail U L R) (hxr : x ∈ R) (hnr : R ≠ {x}) (hrs : R ⊆ S) :
        ∃ T ∈ saved U x ((P ∪ Q)::L), x ∈ T ∧ T ≠ {x} ∧ T ⊆ S := by
      obtain ⟨T,ht,hxt,hnt,hs⟩ := ih R hr hxr hnr
      exact ⟨T, saved_tail _ _ _ _ ht, hxt,hnt,hs.trans hrs⟩
    rcases avail_cons.mp hS with rfl | hs
    · have hx' : x ∈ P ∨ x ∈ Q := Finset.mem_union.mp hx
      rcases hx' with hxP | hxQ
      · by_cases he : P = {x}
        · have hskip : discard U x L (P ∪ Q) := Or.inr ⟨Q,hq,by rw [erase_union,he]; simp⟩
          exact ⟨_, by simp [saved,hskip], hx, hn, Finset.Subset.refl _⟩
        · exact lift_old P hp hxP he Finset.subset_union_left
      · by_cases he : Q = {x}
        · have hskip : discard U x L (P ∪ Q) := Or.inr ⟨P,hp,by rw [erase_union,he]; simp⟩
          exact ⟨_, by simp [saved,hskip], hx, hn, Finset.Subset.refl _⟩
        · exact lift_old Q hq hxQ he Finset.subset_union_right
    · exact lift_old S hs hx hn (Finset.Subset.refl _)

lemma compress {U : Finset α} {x : α} {L : List (Finset α)} (h : Build U L) :
    ∃ B, Build (U.erase x) B ∧ B.length + (saved U x L).card ≤ L.length ∧
      ∀ S, avail U L S → (S.erase x).Nonempty → S.erase x ≠ U.erase x →
        avail (U.erase x) B (S.erase x) := by
  classical
  induction h with
  | nil =>
    refine ⟨[], Build.nil, by simp [saved], ?_⟩
    intro S hS hne _
    rcases hS with h | ⟨y,hy,rfl⟩
    · exact (List.not_mem_nil h).elim
    · by_cases he : y = x
      · subst y
        simp at hne
      · have hsingle : ({y} : Finset α).erase x = {y} := by
          ext z
          simp only [Finset.mem_erase,Finset.mem_singleton]
          exact ⟨And.right, fun hz => ⟨fun h => he (hz.symm.trans h),hz⟩⟩
        rw [hsingle]
        exact avail_input (Finset.mem_erase.mpr ⟨he,hy⟩)
  | @join L P Q hL hp hq ih =>
    obtain ⟨B,hB,hcnt,havail⟩ := ih
    let S := P ∪ Q
    have hEr : S.erase x = P.erase x ∪ Q.erase x := erase_union x
    by_cases hskip : discard U x L S
    · have hc := Finset.card_insert_le (P∪Q) (saved U x L)
      refine ⟨B,hB,?_,?_⟩
      · simp only [saved, show discard U x L (P∪Q) from hskip, if_true, List.length_cons]
        omega
      · intro T hT ht hf
        rcases avail_cons.mp hT with he | he
        · have he' : T = S := he
          subst T
          rcases hskip with hs | ⟨R,hr,hR⟩
          · exact (hf hs).elim
          · rw [hR] at ht hf ⊢
            exact havail R hr ht hf
        · exact havail T he ht hf
    · have hPne : (P.erase x).Nonempty := by
        by_contra he
        apply hskip
        refine Or.inr ⟨Q,hq,?_⟩
        rw [hEr, Finset.not_nonempty_iff_eq_empty.mp he, Finset.empty_union]
      have hQne : (Q.erase x).Nonempty := by
        by_contra he
        apply hskip
        refine Or.inr ⟨P,hp,?_⟩
        rw [hEr, Finset.not_nonempty_iff_eq_empty.mp he, Finset.union_empty]
      have hSN : S.erase x ≠ U.erase x := fun he => hskip (Or.inl he)
      have hinc (R : Finset α) (hR : R ⊆ S) : R.erase x ⊆ S.erase x := by
        intro y hy
        obtain ⟨hne,hyR⟩ := Finset.mem_erase.mp hy
        exact Finset.mem_erase.mpr ⟨hne,hR hyR⟩
      have hbound : S.erase x ⊆ U.erase x := by
        intro y hy
        obtain ⟨hne,hyS⟩ := Finset.mem_erase.mp hy
        exact Finset.mem_erase.mpr ⟨hne,avail_sub (Build.join hL hp hq) S
          (avail_cons.mpr (Or.inl rfl)) hyS⟩
      have hproper (R : Finset α) (hR : R ⊆ S) : R.erase x ≠ U.erase x := by
        intro he
        have hin := hinc R hR
        rw [he] at hin
        exact hSN (hbound.antisymm hin)
      have hP := havail P hp hPne (hproper P Finset.subset_union_left)
      have hQ := havail Q hq hQne (hproper Q Finset.subset_union_right)
      refine ⟨S.erase x :: B, ?_, ?_, ?_⟩
      · rw [hEr]
        exact Build.join hB hP hQ
      · simp only [saved, show ¬ discard U x L (P∪Q) from hskip, if_false, List.length_cons]
        omega
      · intro T hT ht hproper
        apply avail_cons.mpr
        rcases avail_cons.mp hT with he | he
        · exact Or.inl (congrArg (fun R => R.erase x) he)
        · exact Or.inr (havail T he ht hproper)

def shore (U : Finset α) (f : α → β) (S : Finset β) (pol : Bool) : Finset α :=
  U.filter (fun x => (decide (f x ∈ S) == pol) = true)

def afits (U : Finset α) (f : α → β) (F : Finset (Finset β)) (s : ℕ) : Prop :=
  ∃ L, Build U L ∧ L.length ≤ s ∧
    (∀ x ∈ U, avail U L (U.erase x)) ∧
    (∀ S ∈ F, ∀ pol, avail U L (shore U f S pol))

lemma afits_mono {U : Finset α} {f : α → β} {F : Finset (Finset β)} {s t : ℕ}
    (h : afits U f F s) (hst : s ≤ t) : afits U f F t := by
  obtain ⟨L,hL,hl,hone,hS⟩ := h
  exact ⟨L,hL,hl.trans hst,hone,hS⟩

lemma shore_erase (U : Finset α) (f : α → β) (S : Finset β) (pol : Bool) (x : α) :
    (shore U f S pol).erase x = shore (U.erase x) f S pol := by
  rw [shore,shore,Finset.filter_erase]

lemma shore_proper [Fintype β] {U : Finset α} {f : α → β} {S : Finset β} {pol : Bool}
    (hf : ∀ b, ∃ x ∈ U, f x = b) (hS : S.Nonempty) (hS' : S ≠ Finset.univ) :
    (shore U f S pol).Nonempty ∧ shore U f S pol ≠ U := by
  obtain ⟨b,hb⟩ := hS
  have hsome : ∃ b', b' ∉ S := by
    by_contra! hn
    exact hS' (Finset.eq_univ_of_forall hn)
  obtain ⟨b',hb'⟩ := hsome
  obtain ⟨x,hx,hfx⟩ := hf b
  obtain ⟨y,hy,hfy⟩ := hf b'
  cases pol
  · exact ⟨⟨y, by simp [shore,hy,hfy,hb']⟩, fun h =>
      (by simpa [shore,hx,hfx,hb] using ((h.symm ▸ hx) : x ∈ shore U f S false))⟩
  · exact ⟨⟨x, by simp [shore,hx,hfx,hb]⟩, fun h =>
      (by simpa [shore,hy,hfy,hb'] using ((h.symm ▸ hy) : y ∈ shore U f S true))⟩

lemma erase_complement {U : Finset α} {x : α} (hx : x ∈ U) (h : 2 ≤ U.card) :
    (U.erase x).Nonempty ∧ U.erase x ≠ U := by
  have hc := Finset.card_erase_add_one hx
  exact ⟨Finset.card_pos.mp (by omega),fun he => Finset.notMem_erase x U (he.symm ▸ hx)⟩

lemma lower_one [Fintype β] {U : Finset α} {x : α} {f : α → β} {F : Finset (Finset β)} {t : ℕ}
    (hx : x ∈ U) (hc : 2 ≤ (U.erase x).card)
    (hf : ∀ z, ∃ u ∈ U.erase x, f u = z) (hF : ∀ S ∈ F, S.Nonempty ∧ S ≠ Finset.univ)
    (ht : afits U f F t) :
    ∃ s, afits (U.erase x) f F s ∧ s+3 ≤ t := by
  classical
  obtain ⟨L,hL,hlen,hout,hshore⟩ := ht
  have alt (y : α) (hy : y ∈ U) (hxy : y ≠ x) :
      ∃ S ∈ saved U x L, x ∈ S ∧ S ≠ {x} ∧ S ⊆ U.erase y := by
    apply save_first hL _ (hout y hy) (Finset.mem_erase.mpr ⟨hxy.symm,hx⟩)
    intro he
    have h₁ := Finset.card_erase_add_one hx
    have h₂ := Finset.card_erase_add_one hy
    simp only [he,Finset.card_singleton] at h₂
    omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (U.erase x).card by omega)
  obtain ⟨hyn,hyU⟩ := Finset.mem_erase.mp hy
  obtain ⟨S,hS,hxS,hSn,hsubS⟩ := alt y hyU hyn
  have hnot : ∃ z ∈ S, z ≠ x := by
    by_contra! hn
    exact hSn (Finset.Subset.antisymm
      (fun z hz => Finset.mem_singleton.mpr (hn z hz))
      (Finset.singleton_subset_iff.mpr hxS))
  obtain ⟨z,hz,hzn⟩ := hnot
  have hzU := (Finset.mem_erase.mp (hsubS hz)).2
  obtain ⟨T,hT,hxT,_,hsubT⟩ := alt z hzU hzn
  have hd : S ≠ T := fun he => Finset.notMem_erase z U (hsubT (he ▸ hz))
  have hSV : S ≠ U.erase x := fun he => Finset.notMem_erase x U (he ▸ hxS)
  have hTV : T ≠ U.erase x := fun he => Finset.notMem_erase x U (he ▸ hxT)
  have hfull : U.erase x ∈ L := by
    rcases hout x hx with h | ⟨z,hz,he⟩
    · exact h
    · simp only [he,Finset.card_singleton] at hc
      omega
  have hthree : 3 ≤ (saved U x L).card := by
    have hsub : ({S,T,U.erase x} : Finset (Finset α)) ⊆ saved U x L := by
      intro Q hQ
      simp only [Finset.mem_insert,Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl
      · exact hS
      · exact hT
      · exact save_full hfull
    simpa [hd,hSV,hTV] using Finset.card_le_card hsub
  obtain ⟨B,hB,hcnt,hpres⟩ := compress (x := x) hL
  refine ⟨B.length,⟨B,hB,le_rfl,?_,?_⟩,by omega⟩
  · intro v hv
    have he : (U.erase v).erase x = (U.erase x).erase v := by
      ext z
      simp only [Finset.mem_erase]
      tauto
    obtain ⟨hn,hp⟩ := erase_complement hv hc
    rw [← he]
    exact hpres _ (hout v (Finset.mem_erase.mp hv).2) (he.symm ▸ hn) (he.symm ▸ hp)
  · intro S hs pol
    have he := shore_erase U f S pol x
    obtain ⟨hn,hp⟩ := shore_proper (pol := pol) hf (hF S hs).1 (hF S hs).2
    rw [← he]
    exact hpres _ (hshore S hs pol) (he.symm ▸ hn) (he.symm ▸ hp)

def inflate (x y : α) (R : Finset α) : Finset α :=
  if y ∈ R then insert x R else R

lemma inflate_union (x y : α) (P Q : Finset α) :
    inflate x y (P ∪ Q) = inflate x y P ∪ inflate x y Q := by
  ext z
  by_cases hp : y ∈ P <;> by_cases hq : y ∈ Q <;>
    simp [inflate,hp,hq,Finset.mem_union,Finset.mem_insert] <;> tauto

lemma inflate_shore {U : Finset α} {x y : α} {f : α → β} (hx : x ∈ U) (hy : y ∈ U.erase x)
    (hxy : f x = f y) (S : Finset β) (pol : Bool) :
    inflate x y (shore (U.erase x) f S pol) = shore U f S pol := by
  by_cases ht : (decide (f y ∈ S) == pol) = true
  · have hm : y ∈ shore (U.erase x) f S pol := Finset.mem_filter.mpr ⟨hy,ht⟩
    rw [inflate,if_pos hm]
    ext v
    by_cases he : v = x
    · subst v
      simp only [Finset.mem_insert,eq_self,true_or,true_iff]
      exact Finset.mem_filter.mpr ⟨hx,by simpa only [hxy] using ht⟩
    · simp only [Finset.mem_insert,he,false_or,shore,Finset.mem_filter,Finset.mem_erase,ne_eq,not_false_eq_true,true_and]
  · have hn : y ∉ shore (U.erase x) f S pol := fun h => ht (Finset.mem_filter.mp h).2
    rw [inflate,if_neg hn]
    ext v
    by_cases he : v = x
    · subst v
      have hx' : x ∉ shore U f S pol := fun h => ht (by simpa only [hxy] using (Finset.mem_filter.mp h).2)
      have hx'' : x ∉ shore (U.erase x) f S pol := fun h => Finset.notMem_erase x U (Finset.mem_filter.mp h).1
      simp only [hx',hx'']
    · simp only [shore,Finset.mem_filter,Finset.mem_erase,ne_eq,he,not_false_eq_true,true_and]

lemma upper_one {U : Finset α} {x y : α} {f : α → β} {F : Finset (Finset β)} {s : ℕ}
    (hx : x ∈ U) (hy : y ∈ U.erase x) (hxy : f x = f y)
    (hs : afits (U.erase x) f F s) : afits U f F (s+3) := by
  obtain ⟨L,hL,hlen,hout,hshore⟩ := hs
  let pair : Finset α := {x} ∪ {y}
  have hbase : Build U [pair] := Build.join Build.nil (avail_input hx)
    (avail_input (Finset.mem_erase.mp hy).2)
  have hinput (v : α) (hv : v ∈ U.erase x) : avail U [pair] (inflate x y {v}) := by
    by_cases he : v = y
    · subst v
      exact avail_cons.mpr (Or.inl (by ext w; simp [inflate,pair]))
    · have hne : y ∉ ({v} : Finset α) := by simpa using Ne.symm he
      simpa [inflate,hne] using (avail_input (L := [pair]) (Finset.mem_erase.mp hv).2)
  obtain ⟨hB,hmap⟩ := map_build (inflate x y) (inflate_union x y) hL hbase hinput
  let B := L.map (inflate x y) ++ [pair]
  let R := (U.erase x).erase y
  have hR : avail U B R := by
    have he : inflate x y R = R := by rw [inflate,if_neg (Finset.notMem_erase y (U.erase x))]
    exact he ▸ hmap R (hout y hy)
  have hC := Build.join hB hR (avail_input hx)
  have hC' := Build.join hC (avail_cons.mpr (Or.inr hR))
    (avail_input (Finset.mem_erase.mp hy).2)
  have he₁ : R ∪ {x} = U.erase y := by
    ext v
    have hh := (Finset.mem_erase.mp hy).1
    by_cases he : v = x
    · subst v
      simp [R, hx,hh.symm]
    · simp [R,he]
  have he₂ : R ∪ {y} = U.erase x := by
    ext v
    by_cases he : v = y
    · subst v
      simp [R,hy]
    · simp [R,he]
  refine ⟨_,hC',?_,?_,?_⟩
  · simp only [List.length_cons,List.length_append,List.length_map,List.length_nil]
    omega
  · intro v hv
    by_cases hvx : v = x
    · subst v
      exact avail_cons.mpr (Or.inl he₂.symm)
    · by_cases hvy : v = y
      · subst v
        exact avail_cons.mpr (Or.inr (avail_cons.mpr (Or.inl he₁.symm)))
      · have hv' := Finset.mem_erase.mpr ⟨hvx,hv⟩
        have he : inflate x y ((U.erase x).erase v) = U.erase v := by
          have hy' : y ∈ (U.erase x).erase v := Finset.mem_erase.mpr ⟨Ne.symm hvy,hy⟩
          ext w
          by_cases he : w = x
          · subst w
            simp [inflate,hy',hx,Ne.symm hvx]
          · simp [inflate,hy',he]
        exact avail_cons.mpr (Or.inr (avail_cons.mpr (Or.inr (he ▸ hmap _ (hout v hv')))))
  · intro S hS pol
    exact avail_cons.mpr (Or.inr (avail_cons.mpr (Or.inr
      ((inflate_shore hx hy hxy S pol) ▸ hmap _ (hshore S hS pol)))))

lemma iterate [Fintype β] {U T : Finset α} {f : α → β} {F : Finset (Finset β)}
    (hc : 2 ≤ T.card) (hsurj : ∀ z, ∃ u ∈ T, f u = z)
    (hF : ∀ S ∈ F, S.Nonempty ∧ S ≠ Finset.univ) :
    T ⊆ U → ∀ t, afits U f F t ↔ ∃ s, afits T f F s ∧ s+3*(U.card-T.card) ≤ t := by
  classical
  refine Finset.strongInductionOn U ?_
  intro U ih hsub t
  by_cases he : U = T
  · subst U
    simp only [Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    exact ⟨fun ht => ⟨t,ht,le_rfl⟩,fun ⟨s,hs,hst⟩ => afits_mono hs hst⟩
  · obtain ⟨x,hx,hxT⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne hsub (Ne.symm he))
    have hT' : T ⊆ U.erase x := fun y hy =>
      Finset.mem_erase.mpr ⟨fun h => hxT (h ▸ hy), hsub hy⟩
    have hcard := Finset.card_le_card hT'
    have hcards := Finset.card_erase_add_one hx
    have hrec := ih _ (Finset.erase_ssubset hx) hT'
    constructor
    · intro ht
      obtain ⟨s,hs,hst⟩ := lower_one hx (hc.trans hcard)
        (fun z => by obtain ⟨y,hy,he⟩ := hsurj z; exact ⟨y,hT' hy,he⟩) hF ht
      obtain ⟨v,hv,hvs⟩ := (hrec s).mp hs
      exact ⟨v,hv,by omega⟩
    · rintro ⟨s,hs,hst⟩
      obtain ⟨y,hy,he⟩ := hsurj (f x)
      have h := (hrec (s+3*((U.erase x).card-T.card))).mpr ⟨s,hs,le_rfl⟩
      exact afits_mono (upper_one hx (hT' hy) he.symm h) (by omega)

lemma map_fits {U : Finset α} {V : Finset γ} {f : α → β} {g : γ → β} {F : Finset (Finset β)}
    {t : ℕ} (e : α → γ) (he : U.image e = V) (hi : Set.InjOn e U)
    (hlabel : ∀ x ∈ U, g (e x) = f x) (ht : afits U f F t) : afits V g F t := by
  classical
  obtain ⟨L,hL,hc,hout,hshore⟩ := ht
  let tr (S : Finset α) := S.image e
  obtain ⟨hm,hav⟩ := map_build tr (fun P Q => Finset.image_union P Q) hL Build.nil
    (fun v hv => by
      have he' : e v ∈ V := he ▸ Finset.mem_image.mpr ⟨v,hv,rfl⟩
      simpa [tr] using (avail_input (L := []) he'))
  refine ⟨_,hm,by simpa using hc,?_,?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (he.symm ▸ hv)
    have htr : tr (U.erase x) = V.erase (e x) := by
      ext w
      constructor
      · intro hw
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hne,hzU⟩ := Finset.mem_erase.mp hz
        exact Finset.mem_erase.mpr ⟨fun h => hne (hi hzU hx h),he ▸ Finset.mem_image.mpr ⟨z,hzU,rfl⟩⟩
      · intro hw
        obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hw
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (he.symm ▸ hw)
        exact Finset.mem_image.mpr ⟨z,Finset.mem_erase.mpr ⟨fun h => hne (congrArg e h),hz⟩,rfl⟩
    exact htr ▸ hav _ (hout x hx)
  · intro S hS pol
    have htr : tr (shore U f S pol) = shore V g S pol := by
      ext w
      constructor
      · intro hw
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨hz,htest⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨he ▸ Finset.mem_image.mpr ⟨z,hz,rfl⟩,
          by simpa only [hlabel z hz] using htest⟩
      · intro hw
        obtain ⟨hw,htest⟩ := Finset.mem_filter.mp hw
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (he.symm ▸ hw)
        exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,
          by simpa only [hlabel z hz] using htest⟩,rfl⟩
    exact htr ▸ hav _ (hshore S hS pol)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def orGate (i j : ℕ) : Gate := ⟨GateOp.or,[i,j]⟩

def atGate (L : List Gate) (j : ℕ) : Gate := L.getD j ⟨GateOp.or,[]⟩

def code (n : ℕ) (L : List Gate) : Prop :=
  ∀ j < L.length, ∃ i k, atGate L j = orGate i k ∧ i < n+j ∧ k < n+j

lemma code_iff {n : ℕ} (C : Circuit) :
    code n C.gates ↔
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧ ReadsBack n C := by
  constructor
  · intro h
    constructor
    · intro g hg
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hg
      obtain ⟨i,k,hi,_,_⟩ := h j hj
      rw [atGate, List.getD_eq_getElem _ _ hj, he] at hi
      rw [hi]
      exact ⟨rfl,rfl⟩
    · intro j hj i hi
      obtain ⟨a,b,he,ha,hb⟩ := h j hj
      change i ∈ (atGate C.gates j).inputs at hi
      rw [he] at hi
      change i ∈ [a,b] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ha
      · exact (List.mem_singleton.mp hi).symm ▸ hb
  · rintro ⟨hh,hr⟩ j hj
    have hm : atGate C.gates j ∈ C.gates := by
      rw [atGate,List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    obtain ⟨hop,hlen⟩ := hh _ hm
    obtain ⟨i,k,hik⟩ := List.length_eq_two.mp hlen
    have he : atGate C.gates j = orGate i k := by
      cases he' : atGate C.gates j with
      | mk op inp =>
        simp only [he'] at hop hik
        rw [hop,hik]
        rfl
    refine ⟨i,k,he,hr j hj i ?_,hr j hj k ?_⟩
    · change i ∈ (atGate C.gates j).inputs
      simp [he,orGate]
    · change k ∈ (atGate C.gates j).inputs
      simp [he,orGate]

lemma atGate_old {L : List Gate} (g : Gate) {i : ℕ} (hi : i < L.length) :
    atGate (L++[g]) i = atGate L i := List.getD_append _ _ _ _ hi

lemma atGate_new (L : List Gate) (g : Gate) :
    atGate (L++[g]) L.length = g := by
  unfold atGate
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

lemma append_code {n : ℕ} {L : List Gate} {i k : ℕ} (h : code n L) (hi : i < n+L.length)
    (hk : k < n+L.length) : code n (L++[orGate i k]) := by
  intro j hj
  by_cases hj' : j < L.length
  · rw [atGate_old _ hj']
    exact h j hj'
  · have he : j = L.length := by simp only [List.length_append,List.length_singleton] at hj; omega
    subst j
    exact ⟨i,k,atGate_new _ _,hi,hk⟩

def wires {n : ℕ} (L : List Gate) (x : Fin n → Bool) : List Bool :=
  (Circuit.mk L 0).wires (List.ofFn x)

def wire {n : ℕ} (L : List Gate) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (wires L x).getD w false

lemma wires_len (L : List Gate) {n : ℕ} (x : Fin n → Bool) :
    (wires L x).length = n+L.length := by
  have h (L : List Gate) (w : List Bool) :
      ((Circuit.mk L 0).wires w).length = w.length+L.length := by
    induction L generalizing w with
    | nil => simp [Circuit.wires]
    | cons g gs ih =>
      change ((Circuit.mk gs 0).wires
        (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).length = w.length+(g::gs).length
      rw [ih]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  simpa [wires] using h L (List.ofFn x)

lemma wires_append {n : ℕ} (L : List Gate) (x : Fin n → Bool) (i j : ℕ) :
    wires (L++[orGate i j]) x = wires L x ++ [wire L x i || wire L x j] := by
  simp only [wires,wire,orGate,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil,
    List.map_cons,List.map_nil,GateOp.eval,List.any_cons,List.any_nil,id_eq,Bool.or_false]

lemma wire_old {n : ℕ} (L : List Gate) (x : Fin n → Bool) (i k : ℕ) {w : ℕ}
    (h : w < n+L.length) : wire (L++[orGate i k]) x w = wire L x w := by
  unfold wire
  rw [wires_append,List.getD_append _ _ _ _ (by simpa only [wires_len] using h)]

lemma wire_new {n : ℕ} (L : List Gate) (x : Fin n → Bool) (i k : ℕ) :
    wire (L++[orGate i k]) x (n+L.length) = (wire L x i || wire L x k) := by
  unfold wire
  rw [wires_append,List.getD_append_right _ _ _ _ (by simp only [wires_len,Nat.le_refl])]
  simp only [wires_len,Nat.sub_self]
  rfl

lemma wire_input {n : ℕ} (x : Fin n → Bool) (i : Fin n) : wire [] x i.val = x i := by
  unfold wire wires Circuit.wires
  simp only [List.foldl_nil]
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,i.isLt]),List.getElem_ofFn]

def value {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : Bool :=
  decide (∃ j ∈ S, x j = true)

lemma value_input {n : ℕ} (i : Fin n) (x : Fin n → Bool) : value {i} x = x i := by
  cases hx : x i <;> simp [value,hx]

lemma value_or {n : ℕ} (P Q : Finset (Fin n)) (x : Fin n → Bool) :
    value (P∪Q) x = (value P x || value Q x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [value,decide_eq_true_eq,Bool.or_eq_true,Finset.mem_union]
  constructor
  · rintro ⟨j,(h|h),hj⟩
    · exact Or.inl ⟨j,h,hj⟩
    · exact Or.inr ⟨j,h,hj⟩
  · rintro (⟨j,h,hj⟩|⟨j,h,hj⟩)
    · exact ⟨j,Or.inl h,hj⟩
    · exact ⟨j,Or.inr h,hj⟩

lemma value_inj {n : ℕ} {P Q : Finset (Fin n)} (he : ∀ x, value P x = value Q x) : P = Q := by
  ext i
  have hf := he (fun j => decide (j = i))
  have h (S : Finset (Fin n)) : value S (fun j => decide (j = i)) = decide (i ∈ S) := by
    apply Bool.eq_iff_iff.mpr
    simp [value]
  rw [h,h] at hf
  exact decide_eq_decide.mp hf

lemma read_support {n : ℕ} (gs : List Gate) :
    code n gs → ∃ L : List (Finset (Fin n)), Build Finset.univ L ∧ L.length = gs.length ∧
      ∀ w < n+gs.length, ∃ S, avail Finset.univ L S ∧ ∀ x : Fin n → Bool, wire gs x w = value S x := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨[],Build.nil,rfl,?_⟩
    intro w hw
    have hw' : w < n := by simpa using hw
    let i : Fin n := ⟨w,hw'⟩
    exact ⟨{i},avail_input (Finset.mem_univ _),fun x =>
      (wire_input x i).trans (value_input i x).symm⟩
  | append_singleton gs g ih =>
    intro hgs
    have h₀ : code n gs := by
      intro j hj
      obtain ⟨i,k,he,hi,hk⟩ := hgs j (by simp only [List.length_append,List.length_singleton]; omega)
      rw [atGate_old _ hj] at he
      exact ⟨i,k,he,hi,hk⟩
    obtain ⟨i,k,he,hi,hk⟩ := hgs gs.length (by simp)
    rw [atGate_new] at he
    subst g
    obtain ⟨L,hL,hlen,hw⟩ := ih h₀
    obtain ⟨P,hP,hPi⟩ := hw i hi
    obtain ⟨Q,hQ,hQk⟩ := hw k hk
    refine ⟨(P∪Q)::L,Build.join hL hP hQ,by simp [hlen],?_⟩
    intro w hw'
    by_cases hprev : w < n+gs.length
    · obtain ⟨S,hS,hval⟩ := hw w hprev
      exact ⟨S,avail_cons.mpr (Or.inr hS),fun x => (wire_old gs x i k hprev).trans (hval x)⟩
    · have hlast : w = n+gs.length := by simp only [List.length_append,List.length_singleton] at hw'; omega
      subst w
      refine ⟨P∪Q,avail_cons.mpr (Or.inl rfl),?_⟩
      intro x
      rw [wire_new,hPi,hQk,value_or]

lemma write_support {n : ℕ} {L : List (Finset (Fin n))} (hL : Build Finset.univ L) :
    ∃ gs : List Gate, code n gs ∧ gs.length = L.length ∧
      ∀ S, avail Finset.univ L S → ∃ w < n+gs.length, ∀ x : Fin n → Bool, wire gs x w = value S x := by
  induction hL with
  | nil =>
    refine ⟨[],by simp [code],rfl,?_⟩
    intro S hS
    rcases hS with he | ⟨i,_,rfl⟩
    · exact (List.not_mem_nil he).elim
    · exact ⟨i.val,by simpa using i.isLt,fun x =>
        (wire_input x i).trans (value_input i x).symm⟩
  | @join L P Q hL hp hq ih =>
    obtain ⟨gs,hg,hlen,hs⟩ := ih
    obtain ⟨i,hi,hPi⟩ := hs P hp
    obtain ⟨k,hk,hQk⟩ := hs Q hq
    refine ⟨gs++[orGate i k],append_code hg hi hk,by simp [hlen],?_⟩
    intro S hS
    rcases avail_cons.mp hS with rfl | hS
    · refine ⟨n+gs.length,by simp only [List.length_append,List.length_singleton]; omega,?_⟩
      intro x
      rw [wire_new,hPi,hQk,value_or]
    · obtain ⟨w,hw,hval⟩ := hs S hS
      exact ⟨w,by simp only [List.length_append,List.length_singleton]; omega,
        fun x => (wire_old gs x i k hw).trans (hval x)⟩

def bfits (a m : ℕ) (label : Fin a → Fin m) (F : Finset (Finset (Fin m))) (s : ℕ) : Prop :=
  ∃ C : Circuit,
    (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
    ReadsBack a C ∧ C.size ≤ s ∧
    (∀ i : Fin a, ∃ w < a+C.size, ∀ x : Fin a → Bool,
      (C.wires (List.ofFn x)).getD w false = decide (∃ j : Fin a, j ≠ i ∧ x j = true)) ∧
    (∀ S ∈ F, ∀ pol : Bool, ∃ w < a+C.size, ∀ x : Fin a → Bool,
      (C.wires (List.ofFn x)).getD w false =
        decide (∃ j : Fin a, (decide (label j ∈ S) == pol) = true ∧ x j = true))

lemma semantics {a m s : ℕ} (label : Fin a → Fin m) (F : Finset (Finset (Fin m))) :
    bfits a m label F s ↔ afits Finset.univ label F s := by
  have hv (i : Fin a) (x : Fin a → Bool) :
      value (Finset.univ.erase i) x = decide (∃ j : Fin a, j ≠ i ∧ x j = true) := by
    simp only [value,Finset.mem_erase,Finset.mem_univ,and_true]
  have hS (S : Finset (Fin m)) (b : Bool) (x : Fin a → Bool) :
      value (shore Finset.univ label S b) x =
        decide (∃ j : Fin a, (decide (label j ∈ S) == b) = true ∧ x j = true) := by
    simp only [value,shore,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨C,hop,hr,hsize,hout,hshore⟩
    obtain ⟨L,hL,hl,hw⟩ := read_support C.gates ((code_iff C).mpr ⟨hop,hr⟩)
    refine ⟨L,hL,hl ▸ hsize,?_,?_⟩
    · intro i _
      obtain ⟨w,hw',hval⟩ := hout i
      obtain ⟨S,hav,he⟩ := hw w hw'
      have hs : S = Finset.univ.erase i := value_inj (fun x => (he x).symm.trans ((hval x).trans (hv i x).symm))
      exact hs ▸ hav
    · intro S hs b
      obtain ⟨w,hw',hval⟩ := hshore S hs b
      obtain ⟨R,hav,he⟩ := hw w hw'
      have hs' : R = shore Finset.univ label S b :=
        value_inj (fun x => (he x).symm.trans ((hval x).trans (hS S b x).symm))
      exact hs' ▸ hav
  · rintro ⟨L,hL,hl,hout,hshore⟩
    obtain ⟨gs,hcode,hgs,hout'⟩ := write_support hL
    let C : Circuit := ⟨gs,0⟩
    obtain ⟨hop,hread⟩ := (code_iff C).mp hcode
    refine ⟨C,hop,hread, by simpa only [C,Circuit.size,hgs] using hl, ?_,?_⟩
    · intro i
      obtain ⟨w,hw,he⟩ := hout' _ (hout i (Finset.mem_univ _))
      exact ⟨w,hw,fun x => (he x).trans (hv i x)⟩
    · intro S hs b
      obtain ⟨w,hw,he⟩ := hout' _ (hshore S hs b)
      exact ⟨w,hw,fun x => (he x).trans (hS S b x)⟩

lemma duplicate {n m : ℕ} (π : Fin n → Fin m) (F : Finset (Finset (Fin m))) (hm : 2 ≤ m)
    (hsurj : Function.Surjective π) (hF : ∀ S ∈ F, S.Nonempty ∧ S ≠ Finset.univ) (t : ℕ) :
    bfits n m π F t ↔ ∃ s, bfits m m (fun j => j) F s ∧ s+3*(n-m) ≤ t := by
  classical
  choose rep hrep using hsurj
  let T := Finset.univ.image rep
  have hrep' : Function.Injective rep := fun i j he => (hrep i).symm.trans ((congrArg π he).trans (hrep j))
  have hcard : T.card = m := by simp [T,Finset.card_image_of_injective _ hrep']
  have honto (i : Fin m) : ∃ x ∈ T, π x = i := ⟨rep i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hrep i⟩
  have hproj : T.image π = Finset.univ := Finset.eq_univ_of_forall fun i =>
    by obtain ⟨x,hx,he⟩ := honto i; exact Finset.mem_image.mpr ⟨x,hx,he⟩
  have hπ : Set.InjOn π T := by
    intro x hx y hy he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show x∈T from hx)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (show y∈T from hy)
    rw [hrep,hrep] at he
    exact congrArg rep he
  have hi := iterate (show 2 ≤ T.card by simpa only [hcard] using hm) honto hF
    (Finset.subset_univ T) t
  simp only [Finset.card_univ,Fintype.card_fin,hcard] at hi
  rw [semantics, hi]
  constructor
  · rintro ⟨s,hs,hst⟩
    refine ⟨s,(semantics _ _).mpr ?_,hst⟩
    exact map_fits π hproj hπ (fun x _ => rfl) hs
  · rintro ⟨s,hs,hst⟩
    refine ⟨s,?_ ,hst⟩
    exact map_fits rep rfl hrep'.injOn (fun i _ => hrep i) ((semantics _ _).mp hs)

end PEqualNP.Outside.L_lib_2219_aux

theorem PEqualNP.Outside.L_lib_2219 :
    ∀ (n m : Nat) (π : Fin n → Fin m) (F : Finset (Finset (Fin m))),
  2 ≤ m → Function.Surjective π → (∀ S ∈ F, S.Nonempty ∧ S ≠ Finset.univ) →
  let fits := fun (a : Nat) (label : Fin a → Fin m) (s : Nat) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack a C ∧ C.size ≤ s ∧
      (∀ i : Fin a, ∃ w < a+C.size, ∀ x : Fin a → Bool,
        (C.wires (List.ofFn x)).getD w false = decide (∃ j : Fin a, j ≠ i ∧ x j = true)) ∧
      (∀ S ∈ F, ∀ pol : Bool, ∃ w < a+C.size, ∀ x : Fin a → Bool,
        (C.wires (List.ofFn x)).getD w false =
          decide (∃ j : Fin a, (decide (label j ∈ S) == pol) = true ∧ x j = true))
  ∀ t : Nat, fits n π t ↔ ∃ s : Nat, fits m (fun j => j) s ∧ s+3*(n-m) ≤ t := by
  intro n m π F hm hπ hF
  dsimp only
  intro t
  exact L_lib_2219_aux.duplicate π F hm hπ hF t
