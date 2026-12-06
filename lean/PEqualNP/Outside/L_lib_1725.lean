import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1725

private abbrev Mask (p : Nat) := Finset (Fin p)

private theorem principal {p} (P : Mask p → Prop) (hne : ∃ X, P X)
    (hup : ∀ X Y, P X → X ⊆ Y → P Y)
    (hcap : ∀ X Y, P X → P Y → P (X ∩ Y)) :
    ∃ A, ∀ X, P X ↔ A ⊆ X := by
  classical
  have hex : ∃ k, ∃ X, P X ∧ X.card = k := by
    obtain ⟨X, hX⟩ := hne
    exact ⟨X.card, X, hX, rfl⟩
  obtain ⟨A, hA, hmin⟩ := Nat.find_spec hex
  exact ⟨A, fun X => ⟨fun hX => by
    have h := hcap A X hA hX
    exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (hmin ▸ Nat.find_min' hex ⟨_, h, rfl⟩)), hup A X hA⟩⟩

private theorem coordinate {p n} (R : Mask p → Mask n → Prop) (v : Fin n)
    (total : ∀ X, ∃ C, R X C)
    (join : ∀ {X Y C D}, R X C → R Y D → R (X ∪ Y) (C ∪ D))
    (meet : ∀ {X Y C D}, R X C → R Y D → R (X ∩ Y) (C ∩ D))
    {X₀ C₀ D₀} (hc : R X₀ C₀) (hd : R X₀ D₀) (hv : v ∈ C₀) (hw : v ∉ D₀) :
    (∃ A : Mask p, ∀ X, ((∃ C, R X C ∧ v ∈ C) ∧ (∃ D, R X D ∧ v ∉ D)) ↔ A ⊆ X) ∨
    (∃ B : Mask p, ∀ X, ((∃ C, R X C ∧ v ∈ C) ∧ (∃ D, R X D ∧ v ∉ D)) ↔ Disjoint B X) := by
  classical
  obtain ⟨A,hA⟩ := principal (fun X => ∃ C, R X C ∧ v ∈ C) ⟨X₀,C₀,hc,hv⟩ (by
    rintro X Y ⟨C,hC,h⟩ hXY
    obtain ⟨D,hD⟩ := total Y
    exact ⟨_, Finset.union_eq_right.mpr hXY ▸ join hC hD, Finset.mem_union_left _ h⟩) (by
    rintro X Y ⟨C,hC,h⟩ ⟨D,hD,k⟩
    exact ⟨_,meet hC hD,Finset.mem_inter.mpr ⟨h,k⟩⟩)
  obtain ⟨B,hB⟩ := principal (fun X => ∃ D, R Xᶜ D ∧ v ∉ D)
    ⟨X₀ᶜ,D₀,by simpa using hd,hw⟩ (by
      rintro X Y ⟨C,hC,h⟩ hXY
      obtain ⟨D,hD⟩ := total Yᶜ
      refine ⟨C ∩ D,?_,fun hi => h (Finset.mem_inter.mp hi).1⟩
      simpa [Finset.inter_eq_right.mpr (compl_le_compl hXY)] using meet hC hD) (by
      rintro X Y ⟨C,hC,h⟩ ⟨D,hD,k⟩
      exact ⟨C ∪ D,by simpa using join hC hD,by simpa using And.intro h k⟩)
  have neg (X : Mask p) : (∃ D, R X D ∧ v ∉ D) ↔ Disjoint B X := by
    simpa [Finset.disjoint_left,Finset.subset_iff] using hB Xᶜ
  have allX (X : Mask p) : A ⊆ X ∨ Disjoint B X := by
    obtain ⟨C,hC⟩ := total X
    by_cases h : v ∈ C
    · exact Or.inl ((hA X).mp ⟨C,hC,h⟩)
    · exact Or.inr ((neg X).mp ⟨C,hC,h⟩)
  by_cases ha : A = ∅
  · right; refine ⟨B, fun X => ?_⟩; simp [hA,neg,ha]
  left
  have hb : B = ∅ := by
    by_contra hBne
    obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr hBne
    obtain ⟨a,ha'⟩ := Finset.nonempty_iff_ne_empty.mpr ha
    have haX := (hA X₀).mp ⟨C₀,hc,hv⟩ ha'
    have hbX := Finset.disjoint_left.mp ((neg X₀).mp ⟨D₀,hd,hw⟩) hb
    rcases allX {b} with h | h
    · have : a = b := Finset.mem_singleton.mp (h ha')
      exact hbX (this ▸ haX)
    · exact Finset.disjoint_left.mp h hb (by simp)
  refine ⟨A, fun X => ?_⟩; simp [hA,neg,hb]

private def Varies {p n} (R : Mask p → Mask n → Prop) (v : Fin n) (X : Mask p) :=
  (∃ C, R X C ∧ v ∈ C) ∧ (∃ D, R X D ∧ v ∉ D)

private theorem correlate {p n} {R : Mask p → Mask n → Prop}
    (join : ∀ {X Y C D}, R X C → R Y D → R (X ∪ Y) (C ∪ D))
    (meet : ∀ {X Y C D}, R X C → R Y D → R (X ∩ Y) (C ∩ D))
    (two : ∀ X C D E, R X C → R X D → R X E → C = D ∨ E = C ∨ E = D)
    {v w X} (hv : Varies R v X) (hw : Varies R w X) :
    ∀ Y, Varies R v Y ↔ Varies R w Y := by
  obtain ⟨⟨C,hC,hvC⟩,⟨D,hD,hvD⟩⟩ := hv
  obtain ⟨⟨E,hE,hwE⟩,⟨F,hF,hwF⟩⟩ := hw
  have ne : C ≠ D := fun h => hvD (h ▸ hvC)
  have only (T) (hT : R X T) : T = C ∨ T = D := (two X C D T hC hD hT).resolve_left ne
  have hun : C ∪ D = C := by
    rcases only _ (by simpa using join hC hD) with h | h
    · exact h
    · exact (hvD (h ▸ Finset.mem_union_left D hvC)).elim
  have hwC : w ∈ C := by
    rcases only E hE with rfl | rfl
    · exact hwE
    · exact hun ▸ Finset.mem_union_right C hwE
  have hwD : w ∉ D := by
    rcases only F hF with rfl | rfl
    · contradiction
    · exact hwF
  have eq (Y T) (hT : R Y T) : v ∈ T ↔ w ∈ T := by
    let U := (T ∪ D) ∩ C
    have hU : R X U := by simpa [U] using meet (join hT hD) hC
    have same : v ∈ U ↔ w ∈ U := by
      rcases only U hU with h | h <;> simp [h,hvC,hvD,hwC,hwD]
    simpa [U,hvC,hvD,hwC,hwD] using same
  intro Y
  simp only [Varies]
  constructor
  · rintro ⟨⟨T,hT,ht⟩,U,hU,hu⟩
    exact ⟨⟨T,hT,(eq Y T hT).mp ht⟩,U,hU,mt (eq Y U hU).mpr hu⟩
  · rintro ⟨⟨T,hT,ht⟩,U,hU,hu⟩
    exact ⟨⟨T,hT,(eq Y T hT).mpr ht⟩,U,hU,mt (eq Y U hU).mp hu⟩

private theorem selectFace {p} (P : Mask p → Prop) (test : Mask p → Mask p → Prop)
    (unique : ∀ {A B}, P A → P B → ∀ X, test A X ↔ test B X) :
    ∃ q : Option (Mask p), ∀ X, q.elim False (fun A => test A X) ↔ ∃ A, P A ∧ test A X := by
  classical
  by_cases h : ∃ A, P A
  · obtain ⟨A,hA⟩ := h
    exact ⟨some A,fun X => ⟨fun h => ⟨A,hA,h⟩,fun ⟨B,hB,h⟩ => (unique hB hA X).mp h⟩⟩
  · exact ⟨none,fun _ => ⟨False.elim,fun ⟨A,hA,_⟩ => h ⟨A,hA⟩⟩⟩

private theorem latticeFaces {p n} (R : Mask p → Mask n → Prop)
    (total : ∀ X, ∃ C, R X C)
    (join : ∀ {X Y C D}, R X C → R Y D → R (X ∪ Y) (C ∪ D))
    (meet : ∀ {X Y C D}, R X C → R Y D → R (X ∩ Y) (C ∩ D))
    (two : ∀ X C D E, R X C → R X D → R X E → C = D ∨ E = C ∨ E = D) :
    ∃ up down : Option (Mask p), ∀ X,
      let U := up.elim False (fun A => A ⊆ X)
      let L := down.elim False (fun B => Disjoint B X)
      ((∃ v, Varies R v X) ↔ U ∨ L) ∧ ¬ (U ∧ L) := by
  classical
  let Hi := fun (A : Mask p) => ∃ v, ∀ X, Varies R v X ↔ A ⊆ X
  let Lo := fun (B : Mask p) => B.Nonempty ∧ ∃ v, ∀ X, Varies R v X ↔ Disjoint B X
  obtain ⟨up,hu⟩ := selectFace Hi (fun A X => A ⊆ X) (by
    rintro A B ⟨v,hv⟩ ⟨w,hw⟩ X
    have h := correlate join meet two ((hv _).mpr (Finset.subset_univ A))
      ((hw _).mpr (Finset.subset_univ B)) X
    simpa [hv,hw] using h)
  obtain ⟨down,hl⟩ := selectFace Lo Disjoint (by
    rintro A B ⟨_,v,hv⟩ ⟨_,w,hw⟩ X
    have h := correlate join meet two ((hv ∅).mpr (by simp)) ((hw ∅).mpr (by simp)) X
    simpa [hv,hw] using h)
  refine ⟨up,down,fun X => ?_⟩
  dsimp only
  rw [hu,hl]
  constructor
  · constructor
    · rintro ⟨v,⟨C,hC,hv⟩,D,hD,hw⟩
      rcases coordinate R v total join meet hC hD hv hw with ⟨A,hA⟩ | ⟨B,hB⟩
      · exact Or.inl ⟨A,⟨v,hA⟩,(hA X).mp ⟨⟨C,hC,hv⟩,D,hD,hw⟩⟩
      · by_cases h : B = ∅
        · subst B; exact Or.inl ⟨∅,⟨v,fun Y => by simp [Varies,hB]⟩,by simp⟩
        · exact Or.inr ⟨B,⟨Finset.nonempty_iff_ne_empty.mpr h,v,hB⟩,
            (hB X).mp ⟨⟨C,hC,hv⟩,D,hD,hw⟩⟩
    · rintro (⟨A,⟨v,hv⟩,h⟩ | ⟨B,⟨_,v,hv⟩,h⟩) <;> exact ⟨v,(hv X).mpr h⟩
  · rintro ⟨⟨A,⟨v,hv⟩,hA⟩,B,⟨⟨b,hb⟩,w,hw⟩,hB⟩
    have ht := (correlate join meet two ((hv X).mpr hA) ((hw X).mpr hB) Finset.univ).mp
      ((hv _).mpr (Finset.subset_univ A))
    exact Finset.disjoint_left.mp ((hw _).mp ht) hb (Finset.mem_univ _)

private def diff {n} (C S : Mask n) := (C \ S) ∪ (S \ C)

private theorem mem_diff {n} {i : Fin n} {C S : Mask n} :
    i ∈ diff C S ↔ (i ∈ C ∧ i ∉ S) ∨ (i ∈ S ∧ i ∉ C) := by simp [diff]

private theorem cancel {n} (C S : Mask n) : diff (diff C S) S = C := by
  ext i; simp only [mem_diff]; tauto

private def Hit {n} (G : Finset (Fin n × Fin n)) (C : Mask n) :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

private def Opt {n} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (C : Mask n) :=
  Hit G C ∧ ∀ T, Hit G T → C.sum w ≤ T.sum w

private def miss {p n} (s : Fin p → Fin n) (C : Mask n) := Finset.univ.filter fun i => s i ∉ C

private noncomputable def fiber {p n} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (X : Mask p) : Finset (Mask n) := by
  classical
  exact Finset.univ.filter fun C => Hit G C ∧ miss s C = X ∧ ∀ T, Hit G T → C.sum w ≤ T.sum w

private theorem mem_fiber {p n G} {s : Fin p → Fin n} {w X C} :
    C ∈ fiber G s w X ↔ Opt G w C ∧ miss s C = X := by
  classical
  simp [fiber,Opt,and_left_comm,and_comm]

private def Host {p} (a : Fin p → Nat) (Doubled : Finset (Mask p)) (budget : Nat) :=
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
    Function.Injective s ∧ (∀ i, w (s i) = a i) ∧ (∀ e ∈ G, e.1 < e.2) ∧
    (∃ D S : Mask n, D.card ≤ budget ∧ ∀ e ∈ G,
      e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ X, (fiber G s w X).card = if X ∈ Doubled then 2 else 1

private def Faces {p} (Doubled : Finset (Mask p)) :=
  ∃ (flip : Mask p) (up down : Option (Mask p)), ∀ X,
    let Y := diff X flip
    let U := up.elim False (fun A => A ⊆ Y)
    let L := down.elim False (fun B => Disjoint B Y)
    (X ∈ Doubled ↔ U ∨ L) ∧ ¬ (U ∧ L)

private theorem uncross {n G w} {S C D : Mask n}
    (shore : ∀ e ∈ G, e.1 ∈ S ↔ e.2 ∉ S)
    (hc : Opt G w (diff C S)) (hd : Opt G w (diff D S)) :
    Opt G w (diff (C ∪ D) S) ∧ Opt G w (diff (C ∩ D) S) := by
  classical
  have hits : Hit G (diff (C ∪ D) S) ∧ Hit G (diff (C ∩ D) S) := by
    constructor <;> intro e he <;> have hs := shore e he <;>
      have h := hc.1 e he <;> have k := hd.1 e he <;>
      simp only [mem_diff,Finset.mem_union,Finset.mem_inter] at * <;> tauto
  have weight (T : Mask n) : T.sum w = ∑ i : Fin n, if i ∈ T then w i else 0 := by
    classical
    simp [Finset.sum_ite_mem]
  have eq : (diff (C ∪ D) S).sum w + (diff (C ∩ D) S).sum w =
      (diff C S).sum w + (diff D S).sum w := by
    simp only [weight,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ S <;> by_cases a : i ∈ C <;> by_cases b : i ∈ D <;>
      simp [mem_diff,h,a,b]
  have h₁ := hc.2 _ hits.1
  have h₂ := hd.2 _ hits.2
  exact ⟨⟨hits.1,fun T h => by have := hc.2 T h; omega⟩,
         hits.2,fun T h => by have := hd.2 T h; omega⟩

private theorem hostFaces {p a} {Doubled : Finset (Mask p)} (host : Host a Doubled 0) :
    Faces Doubled := by
  classical
  obtain ⟨n,G,s,w,_,_,_,⟨D,S,hn,hs⟩,cnt⟩ := host
  have hD : D = ∅ := Finset.card_eq_zero.mp (by omega)
  subst D
  have shore : ∀ e ∈ G, e.1 ∈ S ↔ e.2 ∉ S := by simpa using hs
  let port (C : Mask n) : Mask p := Finset.univ.filter fun i => s i ∈ C
  let flip := miss s S
  have pat (C : Mask n) : miss s (diff C S) = diff (port C) flip := by
    ext i; simp only [miss,flip,port,mem_diff,Finset.mem_filter,Finset.mem_univ,true_and]; tauto
  let R (X : Mask p) (C : Mask n) := Opt G w (diff C S) ∧ port C = X
  have repr (X C) : R X C ↔ diff C S ∈ fiber G s w (diff X flip) := by
    rw [mem_fiber,pat]
    exact and_congr_right fun _ => ⟨fun e => congrArg (fun z => diff z flip) e,
      fun e => by simpa only [cancel] using congrArg (fun z => diff z flip) e⟩
  have cnt' (X) : 0 < (fiber G s w X).card ∧ (fiber G s w X).card ≤ 2 := by
    rw [cnt]; split <;> decide
  obtain ⟨up,down,hfaces⟩ := latticeFaces R (by
    intro X
    obtain ⟨T,hT⟩ := Finset.card_pos.mp (cnt' (diff X flip)).1
    exact ⟨diff T S,(repr _ _).mpr (by simpa only [cancel] using hT)⟩) (by
    rintro X Y C T ⟨hC,rfl⟩ ⟨hT,rfl⟩
    exact ⟨(uncross shore hC hT).1,by ext; simp [port]⟩) (by
    rintro X Y C T ⟨hC,rfl⟩ ⟨hT,rfl⟩
    exact ⟨(uncross shore hC hT).2,by ext; simp [port]⟩) (by
    intro X C T E hC hT hE
    have inj : Function.Injective (fun Z => diff Z S) := fun _ _ h => by
      simpa only [cancel] using congrArg (fun Z => diff Z S) h
    by_contra! h
    have := Finset.two_lt_card_iff.mpr ⟨_,_,_,(repr _ _).mp hC,(repr _ _).mp hT,
      (repr _ _).mp hE,inj.ne h.1,inj.ne (Ne.symm h.2.1),inj.ne (Ne.symm h.2.2)⟩
    have := (cnt' (diff X flip)).2
    omega)
  refine ⟨flip,up,down,fun X => ?_⟩
  have doubles : (∃ v, Varies R v (diff X flip)) ↔ X ∈ Doubled := by
    have hr (C) : R (diff X flip) C ↔ diff C S ∈ fiber G s w X := by
      simpa only [cancel] using repr (diff X flip) C
    have hh : 1 < (fiber G s w X).card ↔ X ∈ Doubled := by rw [cnt]; split <;> simp_all
    rw [← hh,Finset.one_lt_card]
    constructor
    · rintro ⟨v,⟨C,hC,hv⟩,T,hT,hw⟩
      refine ⟨_,(hr _).mp hC,_,(hr _).mp hT,fun eq => ?_⟩
      have eq' : C = T := by simpa only [cancel] using congrArg (fun Z => diff Z S) eq
      exact hw (eq' ▸ hv)
    · rintro ⟨C,hC,T,hT,hn⟩
      have ne : diff C S ≠ diff T S := fun e => hn (by
        simpa only [cancel] using congrArg (fun Z => diff Z S) e)
      have obt (Z) (hZ : Z ∈ fiber G s w X) := (hr (diff Z S)).mpr (by simpa only [cancel] using hZ)
      obtain ⟨v,hv⟩ : ∃ v, ¬ (v ∈ diff C S ↔ v ∈ diff T S) := by
        by_contra! h; exact ne (Finset.ext h)
      by_cases h : v ∈ diff C S
      · exact ⟨v,⟨_,obt C hC,h⟩,_,obt T hT,fun t => hv (iff_of_true h t)⟩
      · exact ⟨v,⟨_,obt T hT,by tauto⟩,_,obt C hC,h⟩
  exact ⟨doubles.symm.trans (hfaces _).1,(hfaces _).2⟩

private abbrev Vertex (p : Nat) := (Fin p × Bool) ⊕ (Bool × Bool)
private abbrev size (p : Nat) := Fintype.card (Vertex p)
private noncomputable abbrev idx {p} : Vertex p ≃ Fin (size p) := Fintype.equivFin _
private abbrev portV {p} (i : Fin p) (k : Bool) : Vertex p := .inl (i,k)
private abbrev flagV (p) (b : Bool) : Vertex p := .inr (b,false)
private abbrev anchorV (p) (b : Bool) : Vertex p := .inr (b,true)

private inductive Edge {p} (on : Bool → Prop) (req : Bool → Fin p → Bool → Prop) :
    Vertex p → Vertex p → Prop where
  | pair (i) : Edge on req (portV i false) (portV i true)
  | flags : Edge on req (flagV p false) (flagV p true)
  | anchor (b) : ¬ on b → Edge on req (flagV p b) (anchorV p b)
  | literal (b i k) : req b i k → Edge on req (flagV p b) (portV i k)

private noncomputable def graph {p} (on : Bool → Prop) (req : Bool → Fin p → Bool → Prop) :
    Finset (Fin (size p) × Fin (size p)) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧
    (Edge on req (idx.symm e.1) (idx.symm e.2) ∨ Edge on req (idx.symm e.2) (idx.symm e.1))

private theorem edgeHit {p on req} {C : Mask (size p)} :
    Hit (graph on req) C ↔ ∀ u v, Edge on req u v → idx u ∈ C ∨ idx v ∈ C := by
  classical
  constructor
  · intro h u v he
    have ne : idx u ≠ idx v := idx.injective.ne (by cases he <;> simp)
    rcases lt_or_gt_of_ne ne with hl | hl
    · exact h (idx u,idx v) (by simp [graph,hl,he])
    · exact (h (idx v,idx u) (by simp [graph,hl,he])).symm
  · intro h e he
    rcases (Finset.mem_filter.mp he).2.2 with he | he
    · simpa using h _ _ he
    · simpa using (h _ _ he).symm

private def Good {p} (on : Bool → Prop) (req : Bool → Fin p → Bool → Prop) (X : Mask p) (b : Bool) :=
  on b ∧ ∀ i k, req b i k → (i ∈ X ↔ k = true)

private noncomputable def buildC {p} (X : Mask p) (t : Option Bool) : Mask (size p) := by
  classical
  exact Finset.univ.filter fun v => match idx.symm v with
    | .inl (i,k) => i ∈ X ↔ k = true
    | .inr (b,k) => k = false ∧ t ≠ some b

private theorem build_port {p} (X : Mask p) (t i k) :
    idx (portV i k) ∈ buildC X t ↔ (i ∈ X ↔ k = true) := by simp [buildC]
private theorem build_flag {p} (X : Mask p) (t b) :
    idx (flagV p b) ∈ buildC X t ↔ t ≠ some b := by simp [buildC]
private theorem build_anchor {p} (X : Mask p) (t b) :
    idx (anchorV p b) ∉ buildC X t := by simp [buildC]

private theorem build_hit {p on req} (X : Mask p) (t : Option Bool) :
    Hit (graph on req) (buildC X t) ↔ ∀ b, t = some b → Good on req X b := by
  classical
  rw [edgeHit]
  constructor
  · intro h b ht; subst t
    constructor
    · by_contra hn
      simpa [build_flag,build_anchor] using h _ _ (.anchor b hn)
    · intro i k hk
      simpa [build_flag,build_port] using h _ _ (.literal b i k hk)
  · intro h u v he
    cases he with
    | pair i => by_cases hi : i ∈ X <;> simp [build_port,hi]
    | flags => cases t with
      | none => simp [build_flag]
      | some k => cases k <;> simp [build_flag]
    | anchor b hn => exact Or.inl ((build_flag ..).mpr (fun ht => hn (h b ht).1))
    | literal b i k hk =>
      by_cases ht : t = some b
      · exact Or.inr ((build_port ..).mpr ((h b ht).2 i k hk))
      · exact Or.inl ((build_flag ..).mpr ht)

private noncomputable def weight {p} (a : Fin p → Nat) (v : Fin (size p)) : Nat :=
  match idx.symm v with
  | .inl (i,_) => a i
  | .inr (_,k) => if k then 1 else 0

private def Clean {p} (C : Mask (size p)) := (∀ i : Fin p,
  ¬ (idx (portV i false) ∈ C ∧ idx (portV i true) ∈ C)) ∧ ∀ b, idx (anchorV p b) ∉ C

private theorem build_clean {p} (X : Mask p) (t) : Clean (buildC X t) := by
  exact ⟨fun i => by simp [build_port],build_anchor X t⟩

private theorem cost {p} {on req} (a : Fin p → Nat) (ha : ∀ i, 0 < a i) {C : Mask (size p)}
    (h : Hit (graph on req) C) :
    (∑ i, a i) ≤ C.sum (weight a) ∧ ((C.sum (weight a) = ∑ i, a i) ↔
      Clean C) := by
  classical
  let extra (i : Fin p) := if idx (portV i false) ∈ C ∧ idx (portV i true) ∈ C then a i else 0
  let anc (b : Bool) := if idx (anchorV p b) ∈ C then 1 else 0
  have sum : C.sum (weight a) = (∑ i, a i) + (∑ i, extra i) + ∑ b, anc b := by
    calc
      _ = ∑ v : Fin (size p), if v ∈ C then weight a v else 0 := by simp [Finset.sum_ite_mem]
      _ = ∑ v : Vertex p, if idx v ∈ C then weight a (idx v) else 0 := (Equiv.sum_comp idx _).symm
      _ = _ := by
        rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_add_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro i _
          have he := edgeHit.mp h _ _ (.pair i)
          by_cases h₁ : idx (portV i false) ∈ C <;> by_cases h₂ : idx (portV i true) ∈ C <;>
            simp_all [weight,extra,portV]
        · apply Finset.sum_congr rfl; intro b _
          simp [weight,anc,anchorV]
  have e0 : (∑ i, extra i) = 0 ↔ ∀ i, ¬ (idx (portV i false) ∈ C ∧ idx (portV i true) ∈ C) := by
    simp [Finset.sum_eq_zero_iff,extra, Nat.ne_of_gt (ha _)]
  have a0 : (∑ b, anc b) = 0 ↔ ∀ b, idx (anchorV p b) ∉ C := by simp [anc]
  rw [Clean,← e0,← a0,sum]
  omega

private noncomputable abbrev ports (p) (i : Fin p) := idx (portV i false)

private theorem build_miss {p} (X : Mask p) (t) : miss (ports p) (buildC X t) = X := by
  ext i; simp [miss,ports,build_port]

private theorem clean_rep {p on req} {C : Mask (size p)} (hit : Hit (graph on req) C)
    (cl : Clean C) : ∃ t, C = buildC (miss (ports p) C) t := by
  classical
  let t : Option Bool := if idx (flagV p false) ∉ C then some false else
    if idx (flagV p true) ∉ C then some true else none
  refine ⟨t,?_⟩
  ext v
  obtain ⟨z,rfl⟩ := idx.surjective v
  rcases z with ⟨i,k⟩ | ⟨b,k⟩
  · change idx (portV i k) ∈ C ↔ idx (portV i k) ∈ _
    have h := edgeHit.mp hit _ _ (.pair i)
    have hh := cl.1 i
    cases k <;> simp only [build_port,miss,ports,Finset.mem_filter,Finset.mem_univ,true_and,
      iff_true] <;> tauto
  · cases k
    · change idx (flagV p b) ∈ C ↔ idx (flagV p b) ∈ _
      have h := edgeHit.mp hit _ _ .flags
      cases b <;> by_cases hf : idx (flagV p false) ∈ C <;>
        by_cases ht : idx (flagV p true) ∈ C <;> simp_all [build_flag,t]
    · exact iff_of_false (cl.2 b) (build_anchor _ t b)

private theorem gadget_fiber {p on req} (a : Fin p → Nat) (ha : ∀ i, 0 < a i)
    (X : Mask p) (C : Mask (size p)) :
    C ∈ fiber (graph on req) (ports p) (weight a) X ↔
      C = buildC X none ∨ ∃ b, Good on req X b ∧ C = buildC X (some b) := by
  classical
  rw [mem_fiber]
  have base : Hit (graph on req) (buildC X none) := (build_hit X none).mpr (by simp)
  have baseSum := (cost a ha base).2.mpr (build_clean X none)
  constructor
  · rintro ⟨⟨hit,hm⟩,pat⟩
    have cl : Clean C := (cost a ha hit).2.mp (le_antisymm (baseSum ▸ hm _ base) (cost a ha hit).1)
    obtain ⟨t,ht⟩ := clean_rep hit cl
    rw [pat] at ht
    cases t with
    | none => exact Or.inl ht
    | some b => exact Or.inr ⟨b,(build_hit X (some b)).mp (ht ▸ hit) b rfl,ht⟩
  · have aux t (h : Hit (graph on req) (buildC X t)) :
        Opt (graph on req) (weight a) (buildC X t) ∧ miss (ports p) (buildC X t) = X :=
      ⟨⟨h,fun T hT => ((cost a ha h).2.mpr (build_clean X t)).le.trans (cost a ha hT).1⟩,
        build_miss X t⟩
    rintro (rfl | ⟨b,h,rfl⟩)
    · exact aux _ base
    · exact aux _ ((build_hit X _).mpr (by simpa using h))

open scoped Classical

private theorem gadget_count {p on req} (a : Fin p → Nat) (ha : ∀ i, 0 < a i)
    (X : Mask p) (sep : ¬ (Good on req X false ∧ Good on req X true)) :
    (fiber (graph on req) (ports p) (weight a) X).card =
      if ∃ b, Good on req X b then 2 else 1 := by
  classical
  let f := fiber (graph on req) (ports p) (weight a) X
  by_cases h : ∃ b, Good on req X b
  · simp only [h,↓reduceIte]
    obtain ⟨b,hb⟩ := h
    have unique (j) (hj : Good on req X j) : j = b := by
      cases b <;> cases j <;> simp_all
    have pair : f = {buildC X none, buildC X (some b)} := by
      ext T
      rw [Finset.mem_insert,Finset.mem_singleton]
      change T ∈ fiber _ _ _ _ ↔ _
      rw [gadget_fiber a ha]
      exact or_congr_right ⟨fun ⟨j,hj,ht⟩ => unique j hj ▸ ht,fun ht => ⟨b,hb,ht⟩⟩
    change f.card = 2
    rw [pair]
    apply Finset.card_pair
    intro e
    have hf : idx (flagV p b) ∈ buildC X none := (build_flag ..).mpr (by simp)
    rw [e] at hf
    simp [build_flag] at hf
  · simp only [h,↓reduceIte]
    apply Finset.card_eq_one.mpr
    exact ⟨_,Finset.ext fun T => by
      rw [gadget_fiber a ha,Finset.mem_singleton]; exact ⟨fun z => z.elim id
        (fun ⟨b,hb,_⟩ => (h ⟨b,hb⟩).elim),Or.inl⟩⟩

private theorem gadget_host {p on req} {Doubled : Finset (Mask p)} {d} (a : Fin p → Nat)
    (ha : ∀ i, 0 < a i) (side : Fin p → Bool)
    (cross : ∀ b i k, req b i k → (d = 0 ∨ b = false) → (k = side i ↔ b = true))
    (pat : ∀ X, (X ∈ Doubled ↔ ∃ b, Good on req X b) ∧ ¬ (Good on req X false ∧ Good on req X true)) :
    Host a Doubled d := by
  classical
  let D : Mask (size p) := if d = 0 then ∅ else {idx (flagV p true)}
  let colour : Vertex p → Prop := fun z => match z with
    | .inl (i,k) => k = side i
    | .inr (b,k) => b = k
  let S := Finset.univ.filter fun v => colour (idx.symm v)
  have hh (u v) (h : Edge on req u v) (hu : idx u ∉ D) :
      colour u ↔ ¬ colour v := by
    cases h with
    | pair i => cases hk : side i <;> simp [colour,portV,hk]
    | flags => simp [colour,flagV]
    | anchor b _ => cases b <;> simp [colour,flagV,anchorV]
    | literal b i k h =>
      have ok : d = 0 ∨ b = false := by
        cases b <;> by_cases hd : d = 0 <;> simp_all [D]
      change b = false ↔ k ≠ side i
      rw [ne_eq,cross b i k h ok]; cases b <;> decide
  refine ⟨_,graph on req,ports p,weight a,fun i j h => ?_,fun i => ?_,
    fun e he => (Finset.mem_filter.mp he).2.1,⟨D,S,?_,?_⟩,?_⟩
  · simpa [ports] using idx.injective h
  · simp [ports,weight]
  · by_cases hd : d = 0 <;> simp [D,hd]; omega
  · intro e he h₁ h₂
    rcases (Finset.mem_filter.mp he).2.2 with he | he
    · simpa [S] using hh _ _ he (by simpa using h₁)
    · have h := hh _ _ he (by simpa using h₂)
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]; tauto
  · intro X
    simp only [gadget_count a ha X (pat X).2,← (pat X).1]

private theorem facesHost {p} {Doubled : Finset (Mask p)} {a : Fin p → Nat} (ha : ∀ i, 0 < a i)
    (faces : Faces Doubled) : Host a Doubled 0 := by
  classical
  obtain ⟨flip,up,down,h⟩ := faces
  let q : Bool → Option (Mask p) := fun b => if b then down else up
  let on := fun b => (q b).isSome = true
  let side := fun i => decide (i ∈ flip)
  let bit := fun (b : Bool) (i : Fin p) => if b then side i else !(side i)
  let req := fun b i k => (∃ A, q b = some A ∧ i ∈ A) ∧ k = bit b i
  have char (X : Mask p) (b) : Good on req X b ↔
      (q b).elim False (fun A => ∀ i ∈ A, i ∈ X ↔ bit b i = true) := by
    cases eq : q b with
    | none => simp [Good,on,eq]
    | some A => simp [Good,on,req,eq]
  have hi (X) : Good on req X false ↔ up.elim False (fun A => A ⊆ diff X flip) := by
    rw [char]; cases up <;> simp [q,bit,side,Finset.subset_iff,mem_diff]
    constructor
    · intro hh i hi; specialize hh i hi; tauto
    · intro hh i hi; specialize hh hi; tauto
  have lo (X) : Good on req X true ↔ down.elim False (fun B => Disjoint B (diff X flip)) := by
    rw [char]; cases down <;> simp [q,bit,side,Finset.disjoint_left,mem_diff]
    constructor
    · intro hh i hi; exact ⟨(hh i hi).mp,(hh i hi).mpr⟩
    · intro hh i hi; exact ⟨(hh hi).1,(hh hi).2⟩
  apply gadget_host (on := on) (req := req) a ha side
  · rintro b i k ⟨_,rfl⟩ _
    cases b <;> cases eq : side i <;> simp [bit,eq]
  · intro X
    have e : (∃ b, Good on req X b) ↔ Good on req X false ∨ Good on req X true := by simp
    rw [e,hi,lo]
    exact h X

private theorem pairHost {p} (X Y : Mask p) (hne : X ≠ Y) {a : Fin p → Nat}
    (ha : ∀ i, 0 < a i) {d} (hd : 0 < d) : Host a {X,Y} d := by
  classical
  let target := fun (b : Bool) => if b then Y else X
  let req := fun b (i : Fin p) (k : Bool) => k = decide (i ∈ target b)
  have good (Z b) : Good (fun _ => True) req Z b ↔ Z = target b := by
    constructor
    · intro h
      ext i
      simpa using h.2 i _ rfl
    · rintro rfl; exact ⟨trivial,fun i k hk => by simp [req] at hk; simp [hk]⟩
  apply gadget_host (on := fun _ => True) (req := req) a ha (fun i => !decide (i ∈ X))
  · intro b i k hk hb
    have bf := hb.resolve_left (by omega)
    subst b
    simp [req,target] at hk
    simp [hk]
  · intro Z
    simp [Bool.exists_bool,good,target]
    rintro rfl; exact hne

private theorem diff_comm {p} (X Y : Mask p) : diff X Y = diff Y X := Finset.union_comm ..

private theorem pairGeom {p} (X Y : Mask p) (hne : X ≠ Y) :
    Faces {X,Y} ↔ (diff X Y).card = 1 ∨ (diff X Y).card = p := by
  classical
  constructor
  · rintro ⟨F,up,down,h⟩
    let P := diff X F
    let Q := diff Y F
    have neq : P ≠ Q := fun e => hne (by simpa only [P,Q,cancel] using congrArg (fun Z => diff Z F) e)
    have dist : diff X Y = diff P Q := by
      ext i; simp only [P,Q,mem_diff]; tauto
    have norm (Z : Mask p) : (Z = P ∨ Z = Q) ↔
        up.elim False (fun A => A ⊆ Z) ∨ down.elim False (fun B => Disjoint B Z) := by
      have e (W : Mask p) : diff Z F = W ↔ Z = diff W F :=
        ⟨fun eq => by simpa only [cancel] using congrArg (fun U => diff U F) eq,
         fun eq => by rw [eq,cancel]⟩
      simpa only [Finset.mem_insert,Finset.mem_singleton,cancel,e,P,Q] using (h (diff Z F)).1
    have get {A B : Mask p} (hA : A = P ∨ A = Q) (hB : B = P ∨ B = Q) (hn : A ≠ B) :
        diff X Y = diff A B := by
      rw [dist]; rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
        first | rfl | exact diff_comm .. | contradiction
    cases up with
    | none =>
      cases down with
      | none => simpa using (norm P).mp (Or.inl rfl)
      | some B =>
        have low (Z) : (Z = P ∨ Z = Q) ↔ Disjoint B Z := by simpa using norm Z
        have z₀ := (low ∅).mpr (by simp)
        have nz : ∃ Z : Mask p, (Z = P ∨ Z = Q) ∧ Z.Nonempty := by
          by_cases hp : P = ∅
          · exact ⟨Q,Or.inr rfl,Finset.nonempty_iff_ne_empty.mpr (fun eq => neq (hp.trans eq.symm))⟩
          · exact ⟨P,Or.inl rfl,Finset.nonempty_iff_ne_empty.mpr hp⟩
        obtain ⟨Z,hZ,i,hi⟩ := nz
        have zi := (low {i}).mpr ((low Z).mp hZ |>.mono_right (Finset.singleton_subset_iff.mpr hi))
        left
        rw [get z₀ zi (by simp)]
        simp [diff]
    | some A =>
      have top := (norm Finset.univ).mpr (Or.inl (Finset.subset_univ A))
      cases down with
      | some B =>
        have bot := (norm ∅).mpr (Or.inr (by simp))
        have n : (∅ : Mask p) ≠ Finset.univ := by
          intro e
          have no (i : Fin p) : False := Finset.notMem_empty i (e.symm ▸ Finset.mem_univ i)
          exact neq (Finset.ext fun i => (no i).elim)
        right
        rw [get bot top n]; simp [diff]
      | none =>
        have high (Z) : (Z = P ∨ Z = Q) ↔ A ⊆ Z := by simpa using norm Z
        have nonTop : ∃ Z : Mask p, (Z = P ∨ Z = Q) ∧ Z ≠ Finset.univ := by
          by_cases hp : P = Finset.univ
          · exact ⟨Q,Or.inr rfl,fun eq => neq (hp.trans eq.symm)⟩
          · exact ⟨P,Or.inl rfl,hp⟩
        obtain ⟨Z,hZ,hne'⟩ := nonTop
        obtain ⟨i,hi⟩ : ∃ i, i ∉ Z := by
          by_contra! hh; exact hne' (Finset.eq_univ_of_forall hh)
        have zi := (high (Finset.univ.erase i)).mpr (fun j hj => Finset.mem_erase.mpr
          ⟨fun eq => hi (eq ▸ (high Z).mp hZ hj),Finset.mem_univ _⟩)
        left
        rw [get top zi (fun e => (Finset.notMem_erase i Finset.univ) (e ▸ Finset.mem_univ i))]
        have eq : diff Finset.univ (Finset.univ.erase i) = {i} := by ext j; simp [mem_diff]
        simp [eq]
  · intro h
    have trans (Z W : Mask p) : diff Z X = diff W X ↔ Z = W :=
      ⟨fun e => by simpa only [cancel] using congrArg (fun V => diff V X) e,congrArg (fun V => diff V X)⟩
    have self : diff X X = ∅ := by simp [diff]
    have zero (Z) : diff Z X = ∅ ↔ Z = X := by rw [← self]; exact trans Z X
    rcases h with h | h
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
      have other (Z) : diff Z X = {i} ↔ Z = Y := by
        rw [← hi,diff_comm X Y]; exact trans Z Y
      refine ⟨X,none,some (Finset.univ.erase i),fun Z => ?_⟩
      have sub (U : Mask p) : Disjoint (Finset.univ.erase i) U ↔ U ⊆ {i} := by
        simp only [Finset.disjoint_left,Finset.mem_erase,Finset.mem_univ,and_true,
          Finset.subset_iff,Finset.mem_singleton]
        constructor <;> intro hh j hj <;> specialize @hh j <;> tauto
      simp [sub,Finset.subset_singleton_iff,zero,other]
    · have hu : diff Y X = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        simp [diff_comm Y X,h]
      have other (Z) : diff Z X = Finset.univ ↔ Z = Y := by rw [← hu]; exact trans Z Y
      refine ⟨X,some Finset.univ,some Finset.univ,fun Z => ?_⟩
      simp [Finset.disjoint_iff_inter_eq_empty,zero,other,or_comm]
      rintro rfl; exact Ne.symm hne

private theorem finish {p} (a : Fin p → Nat) (ha : ∀ i, 0 < a i) :
    (∀ D, Host a D 0 ↔ Faces D) ∧ ∀ X Y, X ≠ Y → ∀ d, Host a {X,Y} d ↔
      (diff X Y).card = 1 ∨ (diff X Y).card = p ∨ 0 < d := by
  constructor
  · exact fun _ => ⟨hostFaces,facesHost ha⟩
  · intro X Y hn d
    cases d with
    | zero =>
      simp only [lt_self_iff_false,or_false]
      exact (Iff.intro hostFaces (facesHost ha)).trans (pairGeom X Y hn)
    | succ d => exact iff_of_true (pairHost X Y hn ha (Nat.succ_pos _)) (Or.inr (Or.inr (Nat.succ_pos _)))

private theorem filter_eq {α : Type} {P Q : α → Prop} {d : DecidablePred P} {e : DecidablePred Q}
    (h : P = Q) : @Finset.filter α P d = @Finset.filter α Q e := by
  subst Q
  rw [Subsingleton.elim d e]

end PEqualNP.Outside.L_lib_1725

open PEqualNP.Outside.L_lib_1725

theorem PEqualNP.Outside.L_lib_1725 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
let Mask := Finset (Fin p)
let diff := fun (X Y : Mask) => (X \ Y) ∪ (Y \ X)
let host := fun (Doubled : Finset Mask) (budget : Nat) =>
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
    Function.Injective s ∧ (∀ i, w (s i) = a i) ∧ (∀ e ∈ G, e.1 < e.2) ∧
    (∃ D S : Finset (Fin n), D.card ≤ budget ∧ ∀ e ∈ G,
      e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ X : Mask,
      let hit := fun (C : Finset (Fin n)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      (Finset.univ.filter (fun C : Finset (Fin n) =>
        hit C ∧ Finset.univ.filter (fun i => s i ∉ C) = X ∧
        ∀ T, hit T → C.sum w ≤ T.sum w)).card = if X ∈ Doubled then 2 else 1
let faces := fun (Doubled : Finset Mask) =>
  ∃ (flip : Mask) (up down : Option Mask), ∀ X : Mask,
    let Y := diff X flip
    let U := up.elim False (fun A => A ⊆ Y)
    let L := down.elim False (fun B => Disjoint B Y)
    (X ∈ Doubled ↔ U ∨ L) ∧ ¬ (U ∧ L)
(∀ Doubled, host Doubled 0 ↔ faces Doubled) ∧
(∀ X Y : Mask, X ≠ Y → ∀ d : Nat,
  host {X,Y} d ↔ (diff X Y).card = 1 ∨ (diff X Y).card = p ∨ 0 < d)) := by
  classical
  intro p a ha
  convert! finish a ha using 0
  dsimp [Host,Faces,fiber,miss,Hit,diff]
  congr!
  all_goals
    apply filter_eq
    funext C
    congr!
