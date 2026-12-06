import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26084_aux

private def eval (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

private def Good (C : List ℕ) (A : ℕ → Bool) : Prop :=
  ∃ l ∈ C, ∃ m ∈ C, eval A l ≠ eval A m

private def indexedGood (C : List ℕ) (A : ℕ → Bool) : Prop :=
  ∃ p : ℕ, p < C.length ∧ ∃ q : ℕ, q < C.length ∧ eval A (C.getD p 0) ≠ eval A (C.getD q 0)

private theorem good_iff (C : List ℕ) (A : ℕ → Bool) : indexedGood C A ↔ Good C A := by
  constructor
  · rintro ⟨p,hp,q,hq,h⟩
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq] at h
    exact ⟨C[p],List.getElem_mem hp,C[q],List.getElem_mem hq,h⟩
  · rintro ⟨l,hl,m,hm,h⟩
    obtain ⟨p,hp,ep⟩ := List.mem_iff_getElem.mp hl
    obtain ⟨q,hq,eq⟩ := List.mem_iff_getElem.mp hm
    exact ⟨p,hp,q,hq,by simpa only [List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hq,ep,eq] using h⟩

private theorem good_pair (A : ℕ → Bool) (x y : ℕ) :
    Good [x,y] A ↔ eval A x ≠ eval A y := by
  constructor
  · rintro ⟨l,hl,m,hm,h⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl hm
    rcases hl with rfl|rfl <;> rcases hm with rfl|rfl
    · exact (h rfl).elim
    · exact h
    · exact h.symm
    · exact (h rfl).elim
  · intro h
    exact ⟨x,by simp,y,by simp,h⟩

private def rep (a b u : ℕ) := if u = b then a else u
private def subLit (a b l : ℕ) := if l / 2 = b then 2 * a + l % 2 else l
private theorem sub_var (a b l : ℕ) : subLit a b l / 2 = rep a b (l / 2) := by
  unfold subLit rep
  split_ifs <;> omega

private theorem sub_bit (a b l : ℕ) : subLit a b l % 2 = l % 2 := by
  unfold subLit
  split <;> omega

private theorem sub_eval (a b l : ℕ) (A : ℕ → Bool) :
    eval A (subLit a b l) = eval (A ∘ rep a b) l := by
  simp only [eval,sub_var,sub_bit,Function.comp_apply]

private theorem good_merge (C : List ℕ) (A : ℕ → Bool) (a b : ℕ) :
    Good (C.map (subLit a b)) A ↔ Good C (A ∘ rep a b) := by
  constructor
  · rintro ⟨l,hl,m,hm,h⟩
    obtain ⟨l',hl',rfl⟩ := List.mem_map.mp hl
    obtain ⟨m',hm',rfl⟩ := List.mem_map.mp hm
    exact ⟨l',hl',m',hm',by simpa only [sub_eval] using h⟩
  · rintro ⟨l,hl,m,hm,h⟩
    exact ⟨subLit a b l,List.mem_map.mpr ⟨l,hl,rfl⟩,subLit a b m,
      List.mem_map.mpr ⟨m,hm,rfl⟩,by simpa only [sub_eval] using h⟩

private theorem map_getD {α β : Type} (C : List α) (g : α → β) (i : ℕ) (h : i < C.length)
    (d : α) (e : β) : (C.map g).getD i e = g (C.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using h),List.getElem_map,
    ← List.getD_eq_getElem _ _ h]

private theorem equality_clause (A : ℕ → Bool) (u v : ℕ) :
    Good [2*u+1,2*v] A ↔ A u = A v := by
  rw [good_pair]
  have hu : (2*u+1)/2=u := by omega
  have hv : (2*v)/2=v := by omega
  have hu' : (2*u+1)%2=1 := by omega
  have hv' : (2*v)%2=0 := by omega
  simp only [eval,hu,hv,hu',hv']
  have tt : ∀ x y : Bool, ((x != (1 == 1 : Bool)) ≠ (y != (0 == 1 : Bool))) ↔ x = y := by decide
  exact tt _ _

private def oldIdx (c j : ℕ) := if j < c then j else j+1

private theorem old_inj (c : ℕ) : Function.Injective (oldIdx c) := by
  intro i j h
  unfold oldIdx at h
  split_ifs at h <;> omega

private theorem index_old (F : List (List ℕ)) (c j : ℕ) (h : j < (F.eraseIdx c).length) :
    (F.eraseIdx c).getD j [] = F.getD (oldIdx c j) [] := by
  have len := List.length_eraseIdx_le F c
  rw [List.getD_eq_getElem _ _ h]
  by_cases hj : j < c
  · rw [List.getElem_eraseIdx_of_lt h hj]
    simp only [oldIdx,if_pos hj,List.getD_eq_getElem _ _ (show j < F.length by omega)]
  · have hb : j+1 < F.length := by
      rw [List.length_eraseIdx] at h
      split at h <;> omega
    rw [List.getElem_eraseIdx_of_ge h (by omega)]
    simp only [oldIdx,if_neg hj,List.getD_eq_getElem _ _ hb]

end PEqualNP.Outside.L_lib_26084_aux

theorem PEqualNP.Outside.L_lib_26084 :
    ∀ (Cl : List (List ℕ)) (c u v : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let R : List (List ℕ) := (Cl.eraseIdx c).map (fun cl => cl.map (fun l => if l / 2 = u then 2 * v + l % 2 else l))
  c < Cl.length → Cl.getD c [] = [2 * u + 1, 2 * v] → u ≠ v →
  bad Cl → minl Cl →
  (bad R ∧ minl R) := by
  open PEqualNP.Outside.L_lib_26084_aux in
  intro Cl c u v naeL bad minl R hc hcode hne hBad hMin
  have Rlen : R.length = Cl.length-1 := by simp only [R,List.length_map,List.length_eraseIdx_of_lt hc]
  have old_ok (j : ℕ) (hj : j < R.length) : oldIdx c j < Cl.length ∧ oldIdx c j ≠ c := by
    rw [Rlen] at hj
    unfold oldIdx
    split <;> omega
  have old_surj (i : ℕ) (hi : i < Cl.length) (hci : i ≠ c) :
      ∃ j : ℕ, j < R.length ∧ oldIdx c j = i := by
    by_cases h : i < c
    · refine ⟨i,by rw [Rlen]; omega,by simp [oldIdx,h]⟩
    · have hj : ¬ i-1 < c := by omega
      refine ⟨i-1,by rw [Rlen]; omega,?_⟩
      simp only [oldIdx,if_neg hj]
      omega
  have good_at (A : ℕ → Bool) (j : ℕ) (hj : j < R.length) :
      naeL R A j ↔ naeL Cl (A ∘ rep v u) (oldIdx c j) := by
    have hErase : j < (Cl.eraseIdx c).length := by simpa only [R,List.length_map] using hj
    have row : R.getD j [] = ((Cl.eraseIdx c).getD j []).map (subLit v u) :=
      map_getD (Cl.eraseIdx c) _ j hErase [] []
    change indexedGood (R.getD j []) A ↔ indexedGood (Cl.getD (oldIdx c j) []) (A ∘ rep v u)
    rw [good_iff,good_iff,row,index_old _ _ _ hErase]
    exact good_merge _ _ _ _
  have equal_at (A : ℕ → Bool) : naeL Cl A c ↔ A u = A v := by
    change indexedGood (Cl.getD c []) A ↔ A u = A v
    rw [good_iff,hcode]
    exact equality_clause A u v
  constructor
  · rintro ⟨A,hA⟩
    refine hBad ⟨A ∘ rep v u,fun i hi => ?_⟩
    by_cases his : i=c
    · subst i
      apply (equal_at _).mpr
      simp [Function.comp_apply,rep,Ne.symm hne]
    · obtain ⟨j,hj,he⟩ := old_surj i hi his
      exact he ▸ (good_at A j hj).mp (hA j hj)
  · intro i hi
    obtain ⟨A,hA⟩ := hMin (oldIdx c i) (old_ok i hi).1
    have eq : A u = A v := (equal_at A).mp (hA c hc (old_ok i hi).2.symm)
    have same : A ∘ rep v u = A := by
      funext x
      by_cases hx : x = u
      · simpa [rep,hx] using eq.symm
      · simp [rep,hx]
    refine ⟨A,fun j hj hne' => ?_⟩
    apply (good_at A j hj).mpr
    rw [same]
    exact hA _ (old_ok j hj).1 (fun he => hne' (old_inj c he))
