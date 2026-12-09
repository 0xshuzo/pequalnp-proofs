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
