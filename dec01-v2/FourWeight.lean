import Mathlib
namespace MatchingRectangleFloor.IntegralRectangles
open Finset
variable {R C A L : Type} [Fintype R] [Fintype C] [Fintype L] [DecidableEq L]

/-- Column-by-column upper bound on the integer weight of a rectangle having
a given row set and public answer. Negative column contributions may be discarded. -/
noncomputable def cap (w : R → C → ℤ) (allow : R → C → A → Bool)
    (U : Finset R) (j : A) (c : C) : ℤ := by
  classical
  exact if ∀ r ∈ U, allow r c j=true then max (∑ r ∈ U,w r c) 0 else 0

theorem transfer (w : R → C → ℤ) (allow : R → C → A → Bool)
    (ell : R → C → L) (ans : L → A)
    (rect : ∀ r s c d,ell r c=ell s d → ell r d=ell r c)
    (ok : ∀ r c,allow r c (ans (ell r c))=true)
    (den : ℤ) (localCap : ∀ U j, (∑ c,cap w allow U j c) ≤ den) :
    (∑ c,∑ r,w r c) ≤ (Fintype.card L : ℤ)*den := by
  classical
  let mass := fun l c => ∑ r : R, if ell r c=l then w r c else 0
  have one (l : L) : (∑ c : C,mass l c) ≤ den := by
    let U : Finset R := univ.filter (fun r => ∃ c,ell r c=l)
    apply le_trans _ (localCap U (ans l))
    apply sum_le_sum
    intro c _
    by_cases active : ∃ s,ell s c=l
    · obtain ⟨s,sc⟩ := active
      have atCol (r : R) (inside : r∈U) : ell r c=l := by
        obtain ⟨d,rd⟩ := (mem_filter.mp inside).2
        exact (rect r s d c (rd.trans sc.symm)).trans rd
      have safe : ∀ r∈U,allow r c (ans l)=true := by
        intro r hr
        simpa [atCol r hr] using ok r c
      have same : mass l c=∑ r ∈ U,w r c := by
        dsimp only [mass,U]
        rw [sum_filter]
        apply sum_congr rfl
        intro r _
        by_cases hit : ell r c=l
        · have some : ∃ z,ell r z=l := ⟨c,hit⟩
          simp [hit,some]
        · have nil : ¬∃ z,ell r z=l := fun h => hit (atCol r (mem_filter.mpr ⟨mem_univ _,h⟩))
          simp [hit,nil]
      rw [same]
      simpa only [cap,if_pos safe] using (le_max_left (∑ r ∈ U,w r c) 0)
    · have nil (r : R) : ell r c≠l := fun hit => active ⟨r,hit⟩
      have zero : mass l c=0 := by simp [mass,nil]
      rw [zero]
      unfold cap
      split <;> simp
  have all := sum_le_sum (s := (univ : Finset L)) (g := fun _ => den) (fun l _ => one l)
  have rearrange : (∑ l : L,∑ c : C,mass l c) = ∑ c,∑ r,w r c := by
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    unfold mass
    rw [sum_comm]
    simp
  rw [rearrange] at all
  simpa [nsmul_eq_mul] using all

end MatchingRectangleFloor.IntegralRectangles
namespace MatchingRectangleFloor.FourWeight
open Finset
abbrev V := Fin 4
abbrev R := Fin 24
abbrev Q := Fin 6
abbrev C := V × Q
def images : R → V → V := ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 3, 2, 1], ![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 2, 3, 0], ![1, 3, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 3], ![2, 1, 3, 0], ![2, 3, 0, 1], ![2, 3, 1, 0], ![3, 0, 1, 2], ![3, 0, 2, 1], ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]]
def pair : Q → Finset V := ![{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}]
def slice : V → V → Fin 6 → R := ![![![0, 1, 2, 3, 4, 5], ![6, 7, 8, 9, 10, 11], ![12, 13, 14, 15, 16, 17], ![18, 19, 20, 21, 22, 23]], ![![6, 7, 12, 13, 18, 19], ![0, 1, 14, 15, 20, 21], ![2, 3, 8, 9, 22, 23], ![4, 5, 10, 11, 16, 17]], ![![8, 10, 14, 16, 20, 22], ![2, 4, 12, 17, 18, 23], ![0, 5, 6, 11, 19, 21], ![1, 3, 7, 9, 13, 15]], ![![9, 11, 15, 17, 21, 23], ![3, 5, 13, 16, 19, 22], ![1, 4, 7, 10, 18, 20], ![0, 2, 6, 8, 12, 14]]]
def weight (r : R) (c : C) : ℤ := if images r c.1∈pair c.2 then 2 else -1
def safe (r : R) (c : C) (j : V) : Bool := decide (j≠c.1 ∧ images r j∈pair c.2)

def score {I K : Type} [Fintype I] [DecidableEq I]
    (w : I → K → ℤ) (allow : I → K → Bool) (U : Finset I) (c : K) : ℤ :=
  if ∀ r∈U,allow r c=true then max (∑ r∈U,w r c) 0 else 0

theorem strip {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (w : I → K → ℤ) (allow : I → K → Bool) (U : Finset I) (T : Finset K)
    (ok : ∀ r∈U,∀ c∈T,allow r c=true) :
    (∑ c∈T,∑ r∈U,w r c) ≤ ∑ c,score w allow U c := by
  calc
    (∑ c∈T,∑ r∈U,w r c) = ∑ c,if c∈T then ∑ r∈U,w r c else 0 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro c _
      by_cases h : c∈T
      · have test : ∀ r∈U,allow r c=true := fun r hr => ok r hr c h
        simp [score,h,test]
      · simp only [if_neg h,score]
        split <;> simp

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

theorem slice_complete : ∀ j w : V, ∀ r : R, images r j = w → ∃ i,slice j w i=r := by decide
theorem pair_unique : ∀ x y : V, x ≠ y → ∀ a b : Q,
    x∈pair a → y∈pair a → x∈pair b → y∈pair b → a=b := by decide
theorem total_weight : (∑ c : C,∑ r : R,weight r c)=288 := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem single_budget (j w : V) :
    ∀ B : Finset (Fin 6),
      (∑ c : C, score weight (fun r c => safe r c j) (B.image (slice j w)) c) ≤ 8 := by
  fin_cases j <;> fin_cases w <;> decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem pair_budget (j : V) (q : Q) :
    ∀ B : Finset V,
      (∑ r : R,score (fun c r => weight r c) (fun c r => safe r c j)
        (B.image (fun d => (d,q))) r) ≤ 8 := by
  fin_cases j <;> fin_cases q <;> decide

theorem box (U : Finset R) (T : Finset C) (j : V)
    (ok : ∀ r∈U,∀ c∈T,safe r c j=true) : (∑ c∈T,∑ r∈U,weight r c) ≤ 8 := by
  by_cases h : ∃ w : V, ∀ r∈U,images r j=w
  · obtain ⟨w,hw⟩ := h
    obtain ⟨B,hB⟩ := parameterize (slice j w) U (fun r hr => slice_complete j w r (hw r hr))
    exact (strip weight _ U T ok).trans (hB ▸ single_budget j w B)
  · by_cases ht : T.Nonempty
    · obtain ⟨c0,h0⟩ := ht
      obtain ⟨r,hr⟩ : U.Nonempty := by
        by_contra! e
        exact h ⟨0,by simp [e]⟩
      have nd : ∃ s∈U,images s j≠images r j := by
        by_contra! same
        exact h ⟨_,same⟩
      obtain ⟨s,hs,ne⟩ := nd
      have mem (t : R) (ht : t∈U) (c : C) (hc : c∈T) : images t j∈pair c.2 := by
        exact (of_decide_eq_true (ok t ht c hc) : j≠c.1 ∧ images t j∈pair c.2).2
      have colset (c : C) (hc : c∈T) : c.2=c0.2 :=
        pair_unique _ _ ne _ _ (mem s hs c hc) (mem r hr c hc) (mem s hs c0 h0) (mem r hr c0 h0)
      obtain ⟨B,hB⟩ := parameterize (fun d : V => (d,c0.2)) T (fun c hc => ⟨c.1,Prod.ext rfl (colset c hc).symm⟩)
      rw [sum_comm]
      exact (strip (fun c r => weight r c) _ T U (fun c hc r hr => ok r hr c hc)).trans
        (hB ▸ pair_budget j c0.2 B)
    · have e := not_nonempty_iff_eq_empty.mp ht
      simp [e]

theorem floor36 {L : Type} [Fintype L] [DecidableEq L]
    (ell : R → C → L) (ans : L → V)
    (rect : ∀ r s c d,ell r c=ell s d → ell r d=ell r c)
    (good : ∀ r c,safe r c (ans (ell r c))=true) : 36 ≤ Fintype.card L := by
  classical
  have cap (U : Finset R) (j : V) : (∑ c,IntegralRectangles.cap weight safe U j c) ≤ 8 := by
    let T := univ.filter (fun c : C => (∀ r∈U,safe r c j=true) ∧ 0 < ∑ r∈U,weight r c)
    have ok (r : R) (hr : r∈U) (c : C) (hc : c∈T) := (mem_filter.mp hc).2.1 r hr
    have bound := box U T j ok
    have eq : (∑ c∈T,∑ r∈U,weight r c) = ∑ c,IntegralRectangles.cap weight safe U j c := by
      unfold T
      rw [sum_filter]
      apply sum_congr rfl
      intro c _
      by_cases t : ∀ r∈U,safe r c j=true
      · by_cases positive : 0 < ∑ r∈U,weight r c
        · simp [IntegralRectangles.cap,t,positive,le_of_lt positive]
        · simp [IntegralRectangles.cap,t,positive,le_of_not_gt positive]
      · simp [IntegralRectangles.cap,t]
    rwa [←eq]
  have b := IntegralRectangles.transfer weight safe ell ans rect good 8 cap
  rw [total_weight] at b
  omega

theorem row_bijective (r : R) : Function.Bijective (images r) := by
  apply Finite.injective_iff_bijective.mp
  have h : ∀ (s : R) (a b : V),images s a=images s b → a=b := by decide
  exact h r

noncomputable def perm (r : R) : Equiv.Perm V := Equiv.ofBijective (images r) (row_bijective r)
def board (c : C) : Finset V × Finset V := (univ.erase c.1,pair c.2)
theorem legal : ∀ c : C, (board c).1.card+(board c).2.card=5 := by decide

theorem physical36 {L : Type} [Fintype L] [DecidableEq L]
    (leaf : Equiv.Perm V → (Finset V × Finset V) → L) (ans : L → V)
    (rect : ∀ π σ p q,p.1.card+p.2.card=5 → q.1.card+q.2.card=5 →
      leaf π p=leaf σ q → leaf π q=leaf π p)
    (good : ∀ π p,p.1.card+p.2.card=5 →
      ans (leaf π p)∈p.1 ∧ π (ans (leaf π p))∈p.2) : 36 ≤ Fintype.card L := by
  apply floor36 (fun r c => leaf (perm r) (board c)) ans
  · exact fun r s c d e => rect _ _ _ _ (legal c) (legal d) e
  · intro r c
    obtain ⟨a,b⟩ := good (perm r) (board c) (legal c)
    apply decide_eq_true
    exact ⟨(mem_erase.mp a).1,b⟩

end MatchingRectangleFloor.FourWeight
