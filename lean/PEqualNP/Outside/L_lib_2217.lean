import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2217_aux

abbrev Edge (a b : Nat) := Fin a × Fin b
abbrev Board (a b : Nat) := Finset (Edge a b)
abbrev Site (a b : Nat) := Fin a ⊕ Fin b
abbrev Mask (a b : Nat) := Finset (Site a b)
abbrev Pin (a b : Nat) := Site a b → Option Bool
abbrev Reply (a b : Nat) := Option (Mask a b × Mask a b)

def good {a b : Nat} (G : Board a b) (u : Pin a b) (W : Mask a b) : Prop :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
    ∀ i j, (i,j) ∈ G → Sum.inl i ∈ W → Sum.inr j ∈ W

theorem pins (q : Option Bool) (p : Prop) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (q = none ∨ q = some (decide p)) ↔
      (q = some true → p) ∧ (q = some false → ¬p) := by
  rcases q with _ | r
  · simp
  · cases r <;> by_cases h : p <;> simp [h]

def sees {a b : Nat} (u : Pin a b) : Option (Site a b) → Edge a b → Prop
  | none, e => u (.inl e.1) = some true ∧ u (.inr e.2) = some false
  | some (.inl i), e => u (.inl i) = none ∧ e.1 = i ∧ u (.inr e.2) = some false
  | some (.inr j), e => u (.inr j) = none ∧ e.2 = j ∧ u (.inl e.1) = some true

def read {a b : Nat} (G : Board a b) (u : Pin a b) (v : Option (Site a b)) :=
  ∃ e ∈ G, sees u v e

theorem read_mono {a b : Nat} {G H : Board a b} (h : G ⊆ H)
    {u : Pin a b} {v : Option (Site a b)} : read G u v → read H u v := by
  rintro ⟨e,he,hv⟩
  exact ⟨e,h he,hv⟩

theorem unpinned {a b : Nat} {G : Board a b} {u : Pin a b} {v : Site a b}
    (h : read G u (some v)) : u v = none := by
  obtain ⟨e,he,hv⟩ := h
  cases v <;> exact hv.1

noncomputable def lo {a b : Nat} (G : Board a b) (u : Pin a b) : Mask a b := by
  classical
  exact Finset.univ.filter (fun v => u v = some true ∨ match v with
    | .inl _ => False
    | .inr _ => read G u (some v))

noncomputable def hi {a b : Nat} (G : Board a b) (u : Pin a b) : Mask a b := by
  classical
  exact Finset.univ.filter (fun v => u v ≠ some false ∧ match v with
    | .inl _ => ¬read G u (some v)
    | .inr _ => True)

theorem loL {a b : Nat} (G : Board a b) (u : Pin a b) (i : Fin a) :
    Sum.inl i ∈ lo G u ↔ u (.inl i) = some true := by simp [lo]

theorem loR {a b : Nat} (G : Board a b) (u : Pin a b) (j : Fin b) :
    Sum.inr j ∈ lo G u ↔ u (.inr j) = some true ∨ read G u (some (.inr j)) := by simp [lo]

theorem hiL {a b : Nat} (G : Board a b) (u : Pin a b) (i : Fin a) :
    Sum.inl i ∈ hi G u ↔ u (.inl i) ≠ some false ∧ ¬read G u (some (.inl i)) := by simp [hi]

theorem hiR {a b : Nat} (G : Board a b) (u : Pin a b) (j : Fin b) :
    Sum.inr j ∈ hi G u ↔ u (.inr j) ≠ some false := by simp [hi]

theorem none_of {q : Option Bool} (h₀ : q ≠ some false) (h₁ : q ≠ some true) : q = none := by
  rcases q with _ | r
  · rfl
  · cases r <;> simp_all

theorem lo_good {a b : Nat} {G : Board a b} {u : Pin a b} (hf : ¬read G u none) :
    good G u (lo G u) := by
  refine ⟨fun v => (pins _ _).mpr ?_,?_⟩
  · cases v with
    | inl i =>
      simp [loL]; intro h; simp [h]
    | inr j =>
      rw [loR]
      refine ⟨Or.inl, fun h ht => ?_⟩
      rcases ht with ht|ht
      · simp [h] at ht
      · simpa [h] using unpinned ht
  · intro i j he hi
    have ht := (loL G u i).mp hi
    apply (loR G u j).mpr
    by_cases hj : u (.inr j) = some true
    · exact Or.inl hj
    · have hnf : u (.inr j) ≠ some false := fun h => hf ⟨(i,j),he,ht,h⟩
      exact Or.inr ⟨(i,j),he,none_of hnf hj,rfl,ht⟩

theorem hi_good {a b : Nat} {G : Board a b} {u : Pin a b} (hf : ¬read G u none) :
    good G u (hi G u) := by
  refine ⟨fun v => (pins _ _).mpr ?_,?_⟩
  · cases v with
    | inl i =>
      rw [hiL]
      exact ⟨fun ht => ⟨by simp [ht],fun hr => by simpa [ht] using unpinned hr⟩,
        fun h t => t.1 h⟩
    | inr j =>
      rw [hiR]
      exact ⟨fun ht => by simp [ht], fun h hn => hn h⟩
  · intro i j he hI
    obtain ⟨hn,hs⟩ := (hiL G u i).mp hI
    apply (hiR G u j).mpr
    intro hj
    have ht : u (.inl i) ≠ some true := fun h => hf ⟨(i,j),he,h,hj⟩
    exact hs ⟨(i,j),he,none_of hn ht,rfl,hj⟩

theorem good_extreme {a b : Nat} {G : Board a b} {u : Pin a b} {W : Mask a b}
    (hW : good G u W) : ¬read G u none ∧ lo G u ⊆ W ∧ W ⊆ hi G u := by
  have ht (v : Site a b) := ((pins _ _).mp (hW.1 v)).1
  have hf (v : Site a b) := ((pins _ _).mp (hW.1 v)).2
  refine ⟨?_,?_,?_⟩
  · rintro ⟨⟨i,j⟩,he,hI,hJ⟩
    exact hf _ hJ (hW.2 _ _ he (ht _ hI))
  · rintro (i|j) hv
    · exact ht _ ((loL G u i).mp hv)
    · rcases (loR G u j).mp hv with h|⟨⟨i,j'⟩,he,_,hj',hI⟩
      · exact ht _ h
      · have heq : j' = j := hj'
        subst j'
        exact hW.2 _ _ he (ht _ hI)
  · rintro (i|j) hv
    · refine (hiL G u i).mpr ⟨fun h => hf _ h hv,?_⟩
      rintro ⟨⟨i',j⟩,he,_,hi',hJ⟩
      have heq : i' = i := hi'
      subst i'
      exact hf _ hJ (hW.2 _ _ he hv)
    · exact (hiR G u j).mpr (fun h => hf _ h hv)

noncomputable def fam {a b : Nat} (G : Board a b) (u : Pin a b) : Finset (Mask a b) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (good G u)

noncomputable def ans {a b : Nat} (G : Board a b) (u : Pin a b) : Reply a b :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  if (fam G u).Nonempty then some (
    Finset.univ.filter (fun v => ∀ W ∈ fam G u, v ∈ W),
    Finset.univ.filter (fun v => ∃ W ∈ fam G u, v ∈ W))
  else none

theorem mem_fam {a b : Nat} (G : Board a b) (u : Pin a b) (W : Mask a b) :
    W ∈ fam G u ↔ good G u W := by simp [fam]

theorem ans_no {a b : Nat} {G : Board a b} {u : Pin a b} (h : read G u none) :
    ans G u = none := by
  unfold ans
  apply ite_eq_right
  rintro ⟨W,hW⟩
  exact (good_extreme ((mem_fam G u W).mp hW)).1 h

theorem ans_yes {a b : Nat} {G : Board a b} {u : Pin a b} (h : ¬read G u none) :
    ans G u = some (lo G u, hi G u) := by
  have hl := (mem_fam G u _).mpr (lo_good h)
  have hh := (mem_fam G u _).mpr (hi_good h)
  unfold ans
  rw [ite_eq_left (show (fam G u).Nonempty from ⟨_,hl⟩)]
  congr 1
  apply Prod.ext
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun HV => HV _ hl, fun hv _ hW => (good_extreme ((mem_fam G u _).mp hW)).2.1 hv⟩
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨W,hW,hv⟩ => (good_extreme ((mem_fam G u W).mp hW)).2.2 hv, fun hv => ⟨_,hh,hv⟩⟩

theorem ans_iff {a b : Nat} (G H : Board a b) (u : Pin a b) :
    ans G u = ans H u ↔ (read G u none ↔ read H u none) ∧
      (¬read G u none → ∀ v, read G u (some v) ↔ read H u (some v)) := by
  classical
  by_cases hG : read G u none <;> by_cases hH : read H u none
  · simp [ans_no hG, ans_no hH, hG, hH]
  · simp [ans_no hG, ans_yes hH, hG, hH]
  · simp [ans_yes hG, ans_no hH, hG, hH]
  · rw [ans_yes hG,ans_yes hH,Option.some.injEq]
    constructor
    · intro he
      refine ⟨by simp [hG,hH], fun _ v => ?_⟩
      by_cases hv : u v = none
      · cases v with
        | inl i =>
          have hh : hi G u = hi H u := congrArg Prod.snd he
          have hx : Sum.inl i ∈ hi G u ↔ Sum.inl i ∈ hi H u := by rw [hh]
          rw [hiL, hiL] at hx
          simp only [hv] at hx
          tauto
        | inr j =>
          have hh : lo G u = lo H u := congrArg Prod.fst he
          have hx : Sum.inr j ∈ lo G u ↔ Sum.inr j ∈ lo H u := by rw [hh]
          rw [loR, loR] at hx
          simpa [hv] using hx
      · exact ⟨fun hh => False.elim (hv (unpinned hh)), fun hh => False.elim (hv (unpinned hh))⟩
    · rintro ⟨_,hh⟩
      apply Prod.ext
      · ext v
        cases v with
        | inl i => simp [loL]
        | inr j => simp only [loR, hh hG (.inr j)]
      · ext v
        cases v with
        | inl i => simp only [hiL, hh hG (.inl i)]
        | inr j => simp [hiR]

theorem ans_between {a b : Nat} {G P Q : Board a b} {u : Pin a b}
    (hG : G ⊆ Q) (hQ : Q ⊆ P) (he : ans G u = ans P u) : ans Q u = ans P u := by
  obtain ⟨hf,hs⟩ := (ans_iff G P u).mp he
  refine (ans_iff Q P u).mpr ⟨⟨read_mono hQ, fun h => read_mono hG (hf.mpr h)⟩,?_⟩
  intro hn v
  have hg := fun hx => hn (read_mono hG hx)
  exact ⟨read_mono hQ, fun h => read_mono hG ((hs hg v).mpr h)⟩

theorem read_drop {a b : Nat} [DecidableEq (Edge a b)]
    {P : Board a b} {x : Edge a b} {u : Pin a b} {v : Option (Site a b)}
    (hr : read P u v) (hn : ¬read (P.erase x) u v) :
    ∀ G ⊆ P, read G u v ↔ x ∈ G := by
  have only_x (e : Edge a b) (he : e ∈ P) (hv : sees u v e) : e = x := by
    by_contra hne
    exact hn ⟨e,Finset.mem_erase.mpr ⟨hne,he⟩,hv⟩
  obtain ⟨y,hy,hyv⟩ := hr
  have hyx := only_x y hy hyv
  subst y
  exact fun G hG => ⟨fun ⟨e,he,hv⟩ => (only_x e (hG he) hv) ▸ he, fun hx => ⟨x,hx,hyv⟩⟩

theorem separates {a b : Nat} [DecidableEq (Edge a b)]
    {P G H : Board a b} {x : Edge a b} {u : Pin a b}
    (hG : G ⊆ P) (hH : H ⊆ P) (hx : x ∈ G) (hn : x ∉ H)
    (h : ans P u ≠ ans (P.erase x) u) : ans G u ≠ ans H u := by
  classical
  have hsub := Finset.erase_subset x P
  by_cases hp : read P u none
  · have hd : ¬read (P.erase x) u none := fun hf => h ((ans_no hp).trans (ans_no hf).symm)
    have hread := read_drop hp hd
    intro hh
    have hobs := (ans_iff G H u).mp hh
    exact hn ((hread H hH).mp (hobs.1.mp ((hread G hG).mpr hx)))
  · have hd : ¬read (P.erase x) u none := fun h => hp (read_mono hsub h)
    have hv : ∃ v : Site a b, read P u (some v) ∧ ¬ read (P.erase x) u (some v) := by
      by_contra! hn'
      apply h
      exact (ans_iff P (P.erase x) u).mpr
        ⟨⟨fun he => False.elim (hp he),fun he => False.elim (hd he)⟩,
          fun _ v => ⟨hn' v, read_mono hsub⟩⟩
    obtain ⟨v,hvp,hvd⟩ := hv
    have hread := read_drop hvp hvd
    intro hh
    have hobs := (ans_iff G H u).mp hh
    exact hn ((hread H hH).mp ((hobs.2 (fun hg => hp (read_mono hG hg)) v).mp ((hread G hG).mpr hx)))

noncomputable def diff {I A : Type} [Fintype I] (a b : I → A) : Finset I :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun i => a i ≠ b i)

noncomputable def gone {I A : Type} [Fintype I] (t : I → Option A) : Finset I :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun i => (t i).isNone)

noncomputable def wrong {I A : Type} [Fintype I] (a : I → A) (t : I → Option A) : Finset I :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun i => (t i).isSome ∧ t i ≠ some (a i))

def okay {I A : Type} [Fintype I] (a : I → A) (t : I → Option A) (e z : Nat) :=
  (gone t).card ≤ z ∧ (wrong a t).card ≤ e

theorem close_iff {I A : Type} [Fintype I] (a b : I → A) (e z : Nat) :
    (∃ t, okay a t e z ∧ okay b t e z) ↔ (diff a b).card ≤ 2*e+z := by
  classical
  constructor
  · rintro ⟨t,⟨hg,ha⟩,⟨_,hb⟩⟩
    have hD : diff a b ⊆ (gone t ∪ wrong a t) ∪ wrong b t := by
      intro i hi
      have hne : a i ≠ b i := by simpa [diff] using hi
      cases ht : t i with
      | none => simp [gone,ht]
      | some c =>
        by_cases hca : c = a i
        · have hcb : c ≠ b i := by simpa [hca] using hne
          simp [wrong,ht,hcb]
        · simp [wrong,ht,hca]
    have h₁ := Finset.card_le_card hD
    have h₂ := Finset.card_union_le (gone t ∪ wrong a t) (wrong b t)
    have h₃ := Finset.card_union_le (gone t) (wrong a t)
    omega
  · intro h
    let D := diff a b
    obtain ⟨Z,hZD,hZcard⟩ := Finset.exists_subset_card_eq (min_le_right z D.card)
    let R := D \ Z
    have hRc : R.card = D.card - min z D.card := by
      dsimp only [R]
      rw [Finset.card_sdiff_of_subset hZD,hZcard]
    have hR : R.card ≤ 2*e := by
      change D.card ≤ 2*e+z at h
      omega
    obtain ⟨C,hCR,hCcard⟩ := Finset.exists_subset_card_eq (min_le_right e R.card)
    let t i := if i ∈ Z then none else if i ∈ C then some (b i) else some (a i)
    have hz : gone t ⊆ Z := by
      intro i hi
      by_contra hn
      by_cases hc : i ∈ C <;> simp [gone,t,hn,hc] at hi
    have ha : wrong a t ⊆ C := by
      intro i hi
      by_contra hn
      by_cases hZ : i ∈ Z <;> simp [wrong,t,hZ,hn] at hi
    have hb : wrong b t ⊆ R \ C := by
      intro i hi
      by_cases hZ : i ∈ Z
      · simp [wrong,t,hZ] at hi
      by_cases hC : i ∈ C
      · simp [wrong,t,hZ,hC] at hi
      have hD : i ∈ D := by
        simpa [wrong,t,hZ,hC,D,diff] using hi
      simp [R,hD,hZ,hC]
    have hlast : (R \ C).card ≤ e := by
      rw [Finset.card_sdiff_of_subset hCR, hCcard]
      omega
    have hZb : Z.card ≤ z := hZcard ▸ min_le_left _ _
    have hCb : C.card ≤ e := hCcard ▸ min_le_left _ _
    exact ⟨t,⟨(Finset.card_le_card hz).trans hZb, (Finset.card_le_card ha).trans hCb⟩,
      ⟨(Finset.card_le_card hz).trans hZb, (Finset.card_le_card hb).trans hlast⟩⟩

theorem decode_iff {I A X : Type} [Fintype I] (f : X → I → A) (fits : X → Prop)
    (d : X) (e z : Nat) :
    (∃ g : (I → Option A) → X, ∀ x, fits x → ∀ t, okay (f x) t e z → g t = x) ↔
      ∀ x y, fits x → fits y → x ≠ y → 2*e+z < (diff (f x) (f y)).card := by
  classical
  constructor
  · rintro ⟨g,hg⟩ x y hx hy hn
    by_contra! hle
    obtain ⟨t,ha,hb⟩ := (close_iff (f x) (f y) e z).mpr hle
    exact hn ((hg x hx t ha).symm.trans (hg y hy t hb))
  · intro hd
    let g (t : I → Option A) :=
      if h : ∃ x, fits x ∧ okay (f x) t e z then Classical.choose h else d
    refine ⟨g,fun x hx t ht => ?_⟩
    have he : ∃ y, fits y ∧ okay (f y) t e z := ⟨x,hx,ht⟩
    dsimp only [g]
    rw [dite_eq_left he]
    obtain ⟨hy,hty⟩ := Classical.choose_spec he
    by_contra hn
    exact (not_lt_of_ge ((close_iff (f (Classical.choose he)) (f x) e z).mp ⟨t,hty,ht⟩))
      (hd _ x hy hx hn)

def Fits {a b h : Nat} (U : Board a b) (old : Fin h → Pin a b) (log : Fin h → Reply a b)
    (G : Board a b) := G ⊆ U ∧ ∀ i, ans G (old i) = log i

theorem solve {a b h n : Nat} (e z : Nat)
    (U : Board a b) (old : Fin h → Pin a b) (log : Fin h → Reply a b) (bank : Fin n → Pin a b)
    (P : Board a b) (hmem : ∀ x, x ∈ P ↔ x ∈ U ∧ ∃ G, Fits U old log G ∧ x ∈ G)
    (hex : ∃ G, Fits U old log G) :
    letI : ∀ q : Prop, Decidable q := Classical.propDecidable
    Fits U old log P ∧
      (∀ x ∈ P, (∃ G, Fits U old log G ∧ x ∉ G) ↔ Fits U old log (P.erase x)) ∧
      ((∃ g : (Fin n → Option (Reply a b)) → Board a b, ∀ G, Fits U old log G →
          ∀ t, okay (fun i => ans G (bank i)) t e z → g t = G) ↔
        ∀ x ∈ P, Fits U old log (P.erase x) →
          2*e+z < (diff (fun i => ans P (bank i)) (fun i => ans (P.erase x) (bank i))).card) := by
  letI : ∀ q : Prop, Decidable q := Classical.propDecidable
  have sub (G : Board a b) (hG : Fits U old log G) : G ⊆ P :=
    fun _ hx => (hmem _).mpr ⟨hG.1 hx,G,hG,hx⟩
  obtain ⟨G₀,h₀⟩ := hex
  have hP : Fits U old log P := by
    refine ⟨fun _ hx => ((hmem _).mp hx).1, fun i => ?_⟩
    let u := old i
    have eqG (G : Board a b) (hG : Fits U old log G) : ans G u = ans G₀ u :=
      (hG.2 i).trans (h₀.2 i).symm
    have hObs (v : Option (Site a b)) (he : v = none ∨ ¬read G₀ u none) :
        read P u v ↔ read G₀ u v := by
      refine ⟨?_,read_mono (sub G₀ h₀)⟩
      rintro ⟨x,hx,hv⟩
      obtain ⟨_,G,hG,hxG⟩ := (hmem x).mp hx
      have hE := (ans_iff G₀ G u).mp (eqG G hG).symm
      cases v with
      | none => exact hE.1.mpr ⟨x,hxG,hv⟩
      | some v =>
        exact (hE.2 (he.resolve_left (by simp)) v).mpr ⟨x,hxG,hv⟩
    exact ((ans_iff G₀ P u).mpr
      ⟨(hObs none (Or.inl rfl)).symm,fun hn v => (hObs (some v) (Or.inr hn)).symm⟩).symm.trans (h₀.2 i)
  have hErase (x : Edge a b) :
      (∃ G, Fits U old log G ∧ x ∉ G) ↔ Fits U old log (P.erase x) := by
    refine ⟨?_,fun h => ⟨P.erase x,h,by simp⟩⟩
    rintro ⟨G,hG,hx⟩
    refine ⟨(Finset.erase_subset _ _).trans hP.1, fun i => ?_⟩
    have hsub : G ⊆ P.erase x :=
      fun v hv => Finset.mem_erase.mpr ⟨fun h => hx (h ▸ hv),sub G hG hv⟩
    exact (ans_between hsub (Finset.erase_subset _ _) ((hG.2 i).trans (hP.2 i).symm)).trans (hP.2 i)
  refine ⟨hP, fun x _ => hErase x,?_⟩
  rw [decode_iff (fun G i => ans G (bank i)) (Fits U old log) ∅ e z]
  constructor
  · intro hd x hx he
    refine hd P (P.erase x) hP he (fun h => ?_)
    have hm : x ∈ P.erase x := h ▸ hx
    exact Finset.notMem_erase _ _ hm
  · intro hd G H hG hH hn
    suffices hsep : ∀ X Y, Fits U old log X → Fits U old log Y →
        (∃ x ∈ X, x ∉ Y) → 2*e+z <
          (diff (fun i : Fin n => ans X (bank i)) (fun i => ans Y (bank i))).card by
      by_cases hGH : G ⊆ H
      · have hn' : ¬H ⊆ G := fun le => hn (Finset.Subset.antisymm hGH le)
        have hs := hsep H G hH hG (Finset.not_subset.mp hn')
        have hD : diff (fun i : Fin n => ans H (bank i)) (fun i => ans G (bank i)) =
            diff (fun i : Fin n => ans G (bank i)) (fun i => ans H (bank i)) := by
          ext i
          simp [diff, ne_comm]
        rwa [hD] at hs
      · exact hsep G H hG hH (Finset.not_subset.mp hGH)
    rintro X Y hX hY ⟨x,hx,hny⟩
    have hxp := sub X hX hx
    have he := (hErase x).mp ⟨Y,hY,hny⟩
    apply (hd x hxp he).trans_le
    apply Finset.card_le_card
    intro i hi
    simp only [diff,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact separates (sub X hX) (sub Y hY) hx hny hi

end PEqualNP.Outside.L_lib_2217_aux

theorem PEqualNP.Outside.L_lib_2217 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a b h n e z : Nat,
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
  ∀ (U : Board) (old : Fin h → Pin) (log : Fin h → Reply) (bank : Fin n → Pin),
let fits := fun G : Board => G ⊆ U ∧ ∀ t, ans G (old t) = log t
  let P := U.filter (fun x => ∃ G : Board, fits G ∧ x ∈ G)
  let T := Fin n → Option Reply
  let decode := ∃ g : T → Board, ∀ G : Board, fits G → ∀ t : T,
  ((Finset.univ : Finset (Fin n)).filter (fun i => (t i).isNone)).card ≤ z →
  ((Finset.univ : Finset (Fin n)).filter (fun i => (t i).isSome ∧ t i ≠ some (ans G (bank i)))).card ≤ e →
  g t = G
  (∃ G : Board, fits G) →
  fits P ∧
  (∀ x ∈ P, (∃ G : Board, fits G ∧ x ∉ G) ↔ fits (P.erase x)) ∧
  (decode ↔ ∀ x ∈ P, fits (P.erase x) →
    2*e+z < ((Finset.univ : Finset (Fin n)).filter
      (fun i => ans P (bank i) ≠ ans (P.erase x) (bank i))).card) := by
  open PEqualNP.Outside.L_lib_2217_aux in
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro a b h n e z
  dsimp only
  intro U old log bank
  intro hex
  let P := U.filter (fun x => ∃ G, Fits U old log G ∧ x ∈ G)
  have hmem (x : Edge a b) : x ∈ P ↔ x ∈ U ∧ ∃ G, Fits U old log G ∧ x ∈ G :=
    Finset.mem_filter
  have hf := solve e z U old log bank P hmem hex
  refine ⟨hf.1,hf.2.1,?_⟩
  change (∃ g : (Fin n → Option (Reply a b)) → Board a b, ∀ G, Fits U old log G →
      ∀ t, (gone t).card ≤ z → (wrong (fun i => ans G (bank i)) t).card ≤ e → g t = G) ↔
    ∀ x ∈ P, Fits U old log (P.erase x) →
      2*e+z < (diff (fun i => ans P (bank i)) (fun i => ans (P.erase x) (bank i))).card
  rw [← hf.2.2]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,fun G hG t ht => hg G hG t ht.1 ht.2⟩
  · rintro ⟨g,hg⟩
    exact ⟨g,fun G hG t h₁ h₂ => hg G hG t ⟨h₁,h₂⟩⟩
