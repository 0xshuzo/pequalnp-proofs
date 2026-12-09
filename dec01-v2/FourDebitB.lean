import Mathlib
namespace MatchingRectangleFloor.FourDebit
open Finset
abbrev V := Fin 4
abbrev R := Fin 24
abbrev Q := Fin 6
abbrev C := V × Q
def images : R → V → V := ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 3, 2, 1], ![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 2, 3, 0], ![1, 3, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 3], ![2, 1, 3, 0], ![2, 3, 0, 1], ![2, 3, 1, 0], ![3, 0, 1, 2], ![3, 0, 2, 1], ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]]
def pair : Q → Finset V := ![{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}]

def weight (r : R) (c : C) : ℤ := if images r c.1∈pair c.2 then 5 else -2
def safe (r : R) (c : C) (j : V) : Prop := j≠c.1 ∧ images r j∈pair c.2
theorem parameterize {I K : Type} [Fintype I] [DecidableEq K]
    (f : I → K) (T : Finset K) (hit : ∀ x∈T,∃ i,f i=x) :
    ∃ B : Finset I, B.image f=T := by
  classical
  refine ⟨univ.filter (fun i => f i∈T),?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2
  · intro h
    obtain ⟨i,rfl⟩ := hit x h
    exact mem_image.mpr ⟨i,by simp [h],rfl⟩

def sr : V → V → Fin 6 → R := ![![![0, 1, 2, 3, 4, 5], ![6, 7, 8, 9, 10, 11], ![12, 13, 14, 15, 16, 17], ![18, 19, 20, 21, 22, 23]], ![![6, 7, 12, 13, 18, 19], ![0, 1, 14, 15, 20, 21], ![2, 3, 8, 9, 22, 23], ![4, 5, 10, 11, 16, 17]], ![![8, 10, 14, 16, 20, 22], ![2, 4, 12, 17, 18, 23], ![0, 5, 6, 11, 19, 21], ![1, 3, 7, 9, 13, 15]], ![![9, 11, 15, 17, 21, 23], ![3, 5, 13, 16, 19, 22], ![1, 4, 7, 10, 18, 20], ![0, 2, 6, 8, 12, 14]]]
def sc0 : V → V → Fin 3 → Fin 3 → C := ![![![![(1,0), (1,1), (1,2)], ![(2,0), (2,1), (2,2)], ![(3,0), (3,1), (3,2)]], ![![(1,0), (1,3), (1,4)], ![(2,0), (2,3), (2,4)], ![(3,0), (3,3), (3,4)]], ![![(1,1), (1,3), (1,5)], ![(2,1), (2,3), (2,5)], ![(3,1), (3,3), (3,5)]], ![![(1,2), (1,4), (1,5)], ![(2,2), (2,4), (2,5)], ![(3,2), (3,4), (3,5)]]], ![![![(0,0), (0,1), (0,2)], ![(2,0), (2,1), (2,2)], ![(3,0), (3,1), (3,2)]], ![![(0,0), (0,3), (0,4)], ![(2,0), (2,3), (2,4)], ![(3,0), (3,3), (3,4)]], ![![(0,1), (0,3), (0,5)], ![(2,1), (2,3), (2,5)], ![(3,1), (3,3), (3,5)]], ![![(0,2), (0,4), (0,5)], ![(2,2), (2,4), (2,5)], ![(3,2), (3,4), (3,5)]]], ![![![(0,0), (0,1), (0,2)], ![(1,0), (1,1), (1,2)], ![(3,0), (3,1), (3,2)]], ![![(0,0), (0,3), (0,4)], ![(1,0), (1,3), (1,4)], ![(3,0), (3,3), (3,4)]], ![![(0,1), (0,3), (0,5)], ![(1,1), (1,3), (1,5)], ![(3,1), (3,3), (3,5)]], ![![(0,2), (0,4), (0,5)], ![(1,2), (1,4), (1,5)], ![(3,2), (3,4), (3,5)]]], ![![![(0,0), (0,1), (0,2)], ![(1,0), (1,1), (1,2)], ![(2,0), (2,1), (2,2)]], ![![(0,0), (0,3), (0,4)], ![(1,0), (1,3), (1,4)], ![(2,0), (2,3), (2,4)]], ![![(0,1), (0,3), (0,5)], ![(1,1), (1,3), (1,5)], ![(2,1), (2,3), (2,5)]], ![![(0,2), (0,4), (0,5)], ![(1,2), (1,4), (1,5)], ![(2,2), (2,4), (2,5)]]]]
def sc (j w : V) (p : Fin 3 × Fin 3) := sc0 j w p.1 p.2
def dr : V → Q → Fin 12 → R := ![![![0, 1, 6, 7, 2, 4, 8, 10, 3, 5, 9, 11], ![2, 3, 12, 13, 0, 5, 14, 16, 1, 4, 15, 17], ![4, 5, 18, 19, 1, 3, 20, 22, 0, 2, 21, 23], ![8, 9, 14, 15, 6, 11, 12, 17, 7, 10, 13, 16], ![10, 11, 20, 21, 7, 9, 18, 23, 6, 8, 19, 22], ![16, 17, 22, 23, 13, 15, 19, 21, 12, 14, 18, 20]], ![![0, 1, 6, 7, 12, 14, 18, 20, 13, 15, 19, 21], ![2, 3, 12, 13, 6, 8, 19, 22, 7, 9, 18, 23], ![4, 5, 18, 19, 7, 10, 13, 16, 6, 11, 12, 17], ![8, 9, 14, 15, 0, 2, 21, 23, 1, 3, 20, 22], ![10, 11, 20, 21, 1, 4, 15, 17, 0, 5, 14, 16], ![16, 17, 22, 23, 3, 5, 9, 11, 2, 4, 8, 10]], ![![2, 4, 8, 10, 12, 14, 18, 20, 16, 17, 22, 23], ![0, 5, 14, 16, 6, 8, 19, 22, 10, 11, 20, 21], ![1, 3, 20, 22, 7, 10, 13, 16, 8, 9, 14, 15], ![6, 11, 12, 17, 0, 2, 21, 23, 4, 5, 18, 19], ![7, 9, 18, 23, 1, 4, 15, 17, 2, 3, 12, 13], ![13, 15, 19, 21, 3, 5, 9, 11, 0, 1, 6, 7]], ![![3, 5, 9, 11, 13, 15, 19, 21, 16, 17, 22, 23], ![1, 4, 15, 17, 7, 9, 18, 23, 10, 11, 20, 21], ![0, 2, 21, 23, 6, 11, 12, 17, 8, 9, 14, 15], ![7, 10, 13, 16, 1, 3, 20, 22, 4, 5, 18, 19], ![6, 8, 19, 22, 0, 5, 14, 16, 2, 3, 12, 13], ![12, 14, 18, 20, 2, 4, 8, 10, 0, 1, 6, 7]]]
def dc0 : V → Fin 3 → V := ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]]
def dc (j : V) (q : Q) (d : Fin 3) : C := (dc0 j d, q)
def per3 : Fin 6 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

def sw (r : Fin 6) (c : Fin 3 × Fin 3) : ℤ := if per3 r c.1=c.2 then 5 else -2
def dw (r : Fin 12) (c : Fin 3) : ℤ := if r.val/4 = c.val then 5 else -2
theorem single_table : ∀ B : Finset (Fin 6),
    (∑ c : Fin 3 × Fin 3,max (∑ r∈B,sw r c) 0) ≤ if B.card=4 ∨ B.card=5 then 24 else 22 := by decide
theorem double_table : ∀ T : Finset (Fin 3),
    (∑ r : Fin 12,max (∑ c∈T,dw r c) 0) ≤ 24 := by decide

theorem sr_complete : ∀ j w : V, ∀ r : R,images r j=w → ∃ i,sr j w i=r := by decide
theorem sc_complete : ∀ j w : V, ∀ c : C, j≠c.1 → w∈pair c.2 → ∃ i,sc j w i=c := by decide
theorem dr_complete : ∀ (j : V) (q : Q) (r : R),images r j∈pair q → ∃ i,dr j q i=r := by decide
theorem dc_complete : ∀ (j : V) (q : Q) (c : C), j≠c.1 → c.2=q → ∃ i,dc j q i=c := by decide
theorem sr_inj : ∀ j w i k,sr j w i=sr j w k → i=k := by decide
theorem sc_inj : ∀ j w i k,sc j w i=sc j w k → i=k := by decide
theorem dr_inj : ∀ j q i k,dr j q i=dr j q k → i=k := by decide
theorem dc_inj : ∀ j q i k,dc j q i=dc j q k → i=k := by decide
theorem sw_correct : ∀ j w r c,weight (sr j w r) (sc j w c)=sw r c := by decide
theorem dw_correct : ∀ j q r c,weight (dr j q r) (dc j q c)=dw r c := by decide
theorem pair_unique : ∀ x y : V, x ≠ y → ∀ a b : Q,
    x∈pair a → y∈pair a → x∈pair b → y∈pair b → a=b := by decide
theorem total_weight : (∑ c : C,∑ r : R,weight r c)=864 := by decide

theorem restrict_le {I : Type} [Fintype I] [DecidableEq I] (B : Finset I) (f : I → ℤ) :
    (∑ i∈B,f i) ≤ ∑ i,max (f i) 0 := by
  calc
    _ = ∑ i,if i∈B then f i else 0 := by simp
    _ ≤ _ := by apply sum_le_sum;intro i _;split <;> simp

theorem reindex {A B I K : Type} [DecidableEq I] [DecidableEq K]
    (u : A → I) (v : B → K) (inj₁ : Function.Injective u) (inj₂ : Function.Injective v)
    (S : Finset A) (T : Finset B) (g : I → K → ℤ) :
    (∑ c∈T.image v,∑ r∈S.image u,g r c) = ∑ b∈T,∑ a∈S,g (u a) (v b) := by
  rw [sum_image (fun _ _ _ _ e => inj₂ e)]
  apply sum_congr rfl
  intro b _
  exact sum_image (fun _ _ _ _ e => inj₁ e)

theorem single_bound (U : Finset R) (T : Finset C) (j w : V)
    (hU : ∀ r∈U, images r j=w) (hT : ∀ c∈T,j≠c.1 ∧ w∈pair c.2) :
    (∑ c∈T,∑ r∈U,weight r c) ≤ if U.card=4 ∨ U.card=5 then 24 else 22 := by
  obtain ⟨B,rfl⟩ := parameterize (sr j w) U (fun r hr => sr_complete j w r (hU r hr))
  obtain ⟨D,rfl⟩ := parameterize (sc j w) T (fun c hc => sc_complete j w c (hT c hc).1 (hT c hc).2)
  have hinj : Function.Injective (sr j w) := fun _ _ e => sr_inj j w _ _ e
  rw [reindex _ _ hinj (fun _ _ e => sc_inj j w _ _ e),card_image_of_injective _ hinj]
  simp only [sw_correct]
  exact (restrict_le D _).trans (single_table B)

theorem double_bound (U : Finset R) (T : Finset C) (j : V) (q : Q)
    (hU : ∀ r∈U,images r j∈pair q) (hT : ∀ c∈T,j≠c.1 ∧ c.2=q) :
    (∑ c∈T,∑ r∈U,weight r c) ≤ 24 := by
  obtain ⟨B,rfl⟩ := parameterize (dr j q) U (fun r hr => dr_complete j q r (hU r hr))
  obtain ⟨D,rfl⟩ := parameterize (dc j q) T (fun c hc => dc_complete j q c (hT c hc).1 (hT c hc).2)
  rw [reindex _ _ (fun _ _ e => dr_inj j q _ _ e) (fun _ _ e => dc_inj j q _ _ e)]
  simp only [dw_correct]
  rw [sum_comm]
  exact (restrict_le B _).trans (double_table D)

theorem single_safe (U : Finset R) (T : Finset C) (j w : V) (hw : ∀ r∈U,images r j=w)
    (ok : ∀ r∈U,∀ c∈T,safe r c j) :
    (∑ c∈T,∑ r∈U,weight r c) ≤ if U.card=4 ∨ U.card=5 then 24 else 22 := by
  by_cases hu : U.Nonempty
  · obtain ⟨r,hr⟩ := hu
    apply single_bound _ _ _ w hw
    intro c hc
    exact ⟨(ok r hr c hc).1, hw r hr ▸ (ok r hr c hc).2⟩
  · simp [not_nonempty_iff_eq_empty.mp hu]

theorem box (U : Finset R) (T : Finset C) (j : V)
    (ok : ∀ r∈U,∀ c∈T,safe r c j) : (∑ c∈T,∑ r∈U,weight r c) ≤ 24 := by
  by_cases h : ∃ w : V, ∀ r∈U,images r j=w
  · obtain ⟨w,hw⟩ := h
    have b := single_safe U T j w hw ok
    split at b <;> omega
  · by_cases ht : T.Nonempty
    · obtain ⟨c0,h0⟩ := ht
      obtain ⟨r,hr⟩ : U.Nonempty := by
        by_contra! e
        exact h ⟨0,by simp [e]⟩
      have nd : ∃ s∈U,images s j≠images r j := by
        by_contra! same
        exact h ⟨_,same⟩
      obtain ⟨s,hs,ne⟩ := nd
      apply double_bound U T j c0.2 (fun t ht => (ok t ht c0 h0).2)
      intro c hc
      exact ⟨(ok r hr c hc).1,pair_unique _ _ ne _ _ (ok s hs c hc).2
        (ok r hr c hc).2 (ok s hs c0 h0).2 (ok r hr c0 h0).2⟩
    · simp [not_nonempty_iff_eq_empty.mp ht]

end MatchingRectangleFloor.FourDebit
namespace MatchingRectangleFloor.FourDebit
open Finset

theorem irregular {L : Type} [DecidableEq L] (f : Fin 6 → L) :
    ∃ i, (univ.filter (fun t => f t=f i)).card ≠ 4 ∧
         (univ.filter (fun t => f t=f i)).card ≠ 5 := by
  classical
  by_contra! regular
  have h (i : Fin 6) : (univ.filter (fun t => f t=f i)).card=4 ∨
      (univ.filter (fun t => f t=f i)).card=5 := by
    by_cases e : (univ.filter (fun t => f t=f i)).card=4
    · exact Or.inl e
    · exact Or.inr (regular i e)
  have other : ∃ i,f i≠f 0 := by
    by_contra! same
    have all : (univ.filter (fun t => f t=f 0))=univ := by ext i;simp [same]
    have a := h 0
    rw [all,card_univ,Fintype.card_fin] at a
    omega
  obtain ⟨i,hi⟩ := other
  let A := univ.filter (fun t => f t=f 0)
  let B := univ.filter (fun t => f t=f i)
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro t ha hb
    exact hi ((mem_filter.mp hb).2.symm.trans (mem_filter.mp ha).2)
  have bound := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at bound
  have a : A.card=4 ∨ A.card=5 := h 0
  have b : B.card=4 ∨ B.card=5 := h i
  omega

theorem sr_value : ∀ j w i, images (sr j w i) j=w := by decide
theorem images_inj : ∀ r a b,images r a=images r b → a=b := by decide
abbrev DCol := C ⊕ V

theorem marked32 {L : Type} [Fintype L] [DecidableEq L] (S : Finset L) (hs : S.card=16) :
    (∑ l : L,if l∈S then (2:ℤ) else 0)=32 := by
  calc
    _ = ∑ _l∈S,(2:ℤ) := by simp
    _ = _ := by simp [hs]

set_option maxHeartbeats 1500000 in
theorem floor38 {L : Type} [Fintype L] [DecidableEq L]
    (ell : R → DCol → L) (ans : L → V)
    (rect : ∀ r s c d,ell r c=ell s d → ell r d=ell r c)
    (gm : ∀ r c,safe r c (ans (ell r (.inl c))))
    (gs : ∀ r w,images r (ans (ell r (.inr w)))=w) : 38 ≤ Fintype.card L := by
  classical
  let U (l : L) := univ.filter (fun r => ∃ c,ell r c=l)
  let T (l : L) := univ.filter (fun c : C => ∃ r,ell r (.inl c)=l)
  have read (l : L) (r : R) (hr : r∈U l) (d : DCol) (hd : ∃ s,ell s d=l) :
      ell r d=l := by
    obtain ⟨c,hc⟩ := (mem_filter.mp hr).2
    obtain ⟨s,hs⟩ := hd
    exact (rect r s c d (hc.trans hs.symm)).trans hc
  have allowed (l : L) (r : R) (hr : r∈U l) (c : C) (hc : c∈T l) : safe r c (ans l) := by
    rw [←read l r hr (.inl c) (mem_filter.mp hc).2]
    exact gm r c
  let F := fun (j w : V) (i : Fin 6) => ell (sr j w i) (.inr w)
  let idx := fun (j w : V) => (irregular (F j w)).choose
  let owner := fun p : V × V => F p.1 p.2 (idx p.1 p.2)
  have at_owner (p : V × V) : ∃ r,ell r (.inr p.2)=owner p := ⟨sr p.1 p.2 (idx p.1 p.2),rfl⟩
  have ans_owner (p : V × V) : ans (owner p)=p.1 :=
    images_inj _ _ _ ((gs (sr p.1 p.2 (idx p.1 p.2)) p.2).trans (sr_value _ _ _).symm)
  have img_owner (p : V × V) (r : R) (hr : r∈U (owner p)) : images r p.1=p.2 := by
    have e := read _ r hr _ (at_owner p)
    rw [←ans_owner p,←e]
    exact gs _ _
  have inj : Function.Injective owner := by
    intro p q e
    have a := (ans_owner p).symm.trans ((congrArg ans e).trans (ans_owner q))
    obtain ⟨r,hr⟩ := at_owner p
    have rp : r∈U (owner p) := mem_filter.mpr ⟨mem_univ _,_,hr⟩
    have pval := img_owner p r rp
    have qval := img_owner q r (e ▸ rp)
    exact Prod.ext a ((pval.symm.trans (congrArg (images r) a)).trans qval)
  have idx_size (p : V × V) : (U (owner p)).card ≠ 4 ∧ (U (owner p)).card ≠ 5 := by
    let B := univ.filter (fun i => F p.1 p.2 i=owner p)
    have eq : U (owner p)=B.image (sr p.1 p.2) := by
      ext r
      constructor
      · intro hr
        obtain ⟨i,ei⟩ := sr_complete p.1 p.2 r (img_owner p r hr)
        refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,ei⟩
        change ell (sr p.1 p.2 i) (.inr _)=_
        rw [ei]
        exact read _ r hr _ (at_owner p)
      · intro hr
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
        exact mem_filter.mpr ⟨mem_univ _,.inr p.2,(mem_filter.mp hi).2⟩
    rw [eq,card_image_of_injective _ (fun _ _ e => sr_inj _ _ _ _ e)]
    exact (irregular (F p.1 p.2)).choose_spec
  let chosen := univ.image owner
  have count : chosen.card=16 := by
    rw [show chosen=univ.image owner from rfl,card_image_of_injective _ inj,card_univ]
    decide
  let mass (l : L) : ℤ := ∑ c : C,∑ r : R,if ell r (.inl c)=l then weight r c else 0
  have value (l : L) : mass l = ∑ c∈T l,∑ r∈U l,weight r c := by
    unfold mass T U
    rw [sum_filter]
    apply sum_congr rfl
    intro c _
    by_cases active : ∃ s,ell s (.inl c)=l
    · simp only [if_pos active,sum_filter]
      apply sum_congr rfl
      intro r _
      have eq : (∃ d,ell r d=l) ↔ ell r (.inl c)=l := by
        constructor
        · intro h
          exact read l r (mem_filter.mpr ⟨mem_univ _,h⟩) _ active
        · intro h
          exact ⟨_,h⟩
      simp only [eq]
    · simp [active,fun r => show ell r (.inl c)≠l from fun e => active ⟨r,e⟩]
  have budget (l : L) : mass l ≤ 24 - (if l∈chosen then (2:ℤ) else 0) := by
    rw [value]
    by_cases hl : l∈chosen
    · obtain ⟨p,_,rfl⟩ := mem_image.mp hl
      have one := single_safe _ _ _ p.2 (fun r hr =>
        show images r (ans (owner p))=p.2 by rw [ans_owner]; exact img_owner p r hr) (allowed (owner p))
      simpa [hl,(idx_size p).1,(idx_size p).2] using one
    · simpa [hl] using box _ _ _ (allowed l)
  have total : (∑ l,mass l)=864 := by
    unfold mass
    rw [sum_comm]
    convert total_weight using 1
    apply sum_congr rfl
    intro c _
    rw [sum_comm]
    simp
  have marked := marked32 chosen count
  have bill := sum_le_sum (s := (univ : Finset L)) (fun l _ => budget l)
  rw [total,sum_sub_distrib,marked] at bill
  simp only [sum_const,card_univ,nsmul_eq_mul] at bill
  omega

noncomputable def perm (r : R) : Equiv.Perm V :=
  Equiv.ofBijective (images r) (Finite.injective_iff_bijective.mp (fun _ _ eq => images_inj _ _ _ eq))
def board : DCol → Finset V × Finset V
  | .inl c => (univ.erase c.1,pair c.2)
  | .inr w => (univ,{w})
theorem legal : ∀ c : DCol,(board c).1.card+(board c).2.card=5 := by decide

theorem physical38 {L : Type} [Fintype L] [DecidableEq L]
    (leaf : Equiv.Perm V → (Finset V × Finset V) → L) (ans : L → V)
    (rect : ∀ π σ p q,p.1.card+p.2.card=5 → q.1.card+q.2.card=5 →
      leaf π p=leaf σ q → leaf π q=leaf π p)
    (good : ∀ π p,p.1.card+p.2.card=5 →
      ans (leaf π p)∈p.1 ∧ π (ans (leaf π p))∈p.2) : 38 ≤ Fintype.card L := by
  apply floor38 (fun r c => leaf (perm r) (board c)) ans
  · exact fun r s c d e => rect _ _ _ _ (legal c) (legal d) e
  · intro r c
    obtain ⟨a,b⟩ := good (perm r) _ (legal (.inl c))
    exact ⟨(mem_erase.mp a).1,b⟩
  · intro r w
    exact mem_singleton.mp (good (perm r) _ (legal (.inr w))).2

end MatchingRectangleFloor.FourDebit
