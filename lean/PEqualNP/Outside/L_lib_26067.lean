import Mathlib.Data.Fintype.Perm
namespace PEqualNP.Outside.L_lib_26067_aux
-- SPDX-License-Identifier: Apache-2.0
-- bose317. L-lib-26067. Original negative certificate by pairs of assignments
-- forcing two occurrences to have the same preimage variable.
-- Reuses our independent pullback argument from L-lib-25823.
theorem sign (A : Nat → Bool) (u l : Nat) :
    let v := 2*(u/2)+(u%2+l%2)%2
    ((A (u/2) != (u%2 == 1)) != (l%2 == 1)) = (A (v/2) != (v%2 == 1)) := by
  intro v
  have a : v/2 = u/2 := by unfold v;omega
  have b : v%2 = (u%2+l%2)%2 := by unfold v;omega
  rw [a,b]
  rcases (show u%2=0 ∨ u%2=1 by omega) with h|h <;>
    rcases (show l%2=0 ∨ l%2=1 by omega) with e|e <;>
    rw [h,e] <;> cases A (u/2) <;> rfl
theorem shorter : ∀ (Cl Cp : List (List ℕ)) (f : ℕ → ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  minl Cl → bad Cp → onto Cp Cl f →
  Cp.length ≤ Cl.length →
  ∃ e : Fin Cl.length ≃ Fin Cp.length, ∀ i, (Cp.getD (e i).val []).map (img f) = Cl.getD i.val [] := by
  intro Cl Cp f nae bad mi img onto hm hb ho
  classical
  have pick : ∀ c : Fin Cp.length, ∃ d : Fin Cl.length,
      (Cp.getD c.val []).map (img f) = Cl.getD d.val [] := by
    intro c
    obtain ⟨d,hd,e⟩ := ho c.val c.isLt
    exact ⟨⟨d,hd⟩,e⟩
  choose g hg using pick
  have sur : Function.Surjective g := by
    intro d
    by_contra! miss
    obtain ⟨A,hA⟩ := hm _ d.isLt
    let B := fun x => A (f x / 2) != (f x % 2 == 1)
    apply hb
    refine ⟨B,?_⟩
    intro c hc
    let i : Fin Cp.length := ⟨c,hc⟩
    have hh := hA _ (g i).isLt (fun e => miss i (Fin.ext e))
    change nae Cl A (g i).val at hh
    unfold nae at hh
    rw [←hg i] at hh
    simp only [List.length_map] at hh
    obtain ⟨p,hp,q,hq,e⟩ := hh
    let L := Cp.getD i.val []
    have same (t : Nat) (ht : t < L.length) :
        (B (L.getD t 0 / 2) != (L.getD t 0 % 2 == 1)) =
        (A ((L.map (img f)).getD t 0 / 2) != ((L.map (img f)).getD t 0 % 2 == 1)) := by
      have he : (L.map (img f)).getD t 0 = img f (L.getD t 0) := by
        simp [List.getD_eq_getElem?_getD,ht]
      rw [he]
      exact PEqualNP.Outside.L_lib_26067_aux.sign A _ _
    refine ⟨p,hp,q,hq,?_⟩
    exact fun eq => e ((same _ hp).symm.trans (eq.trans (same _ hq)))
  intro le
  have eq : Cp.length = Cl.length := le_antisymm le (by simpa using Fintype.card_le_of_surjective g sur)
  let t := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨sur,by simpa using eq⟩)
  refine ⟨t.symm,?_⟩
  intro i
  have m := hg (t.symm i)
  change _ = Cl.getD (t (t.symm i)).val [] at m
  simpa using m
abbrev Rows := List (List Nat)
def cell (F : Rows) (i k : Nat) := (F.getD i []).getD k 0
def litAt (F : Rows) (j : Nat) := cell F (j/4) (j%4)
def ev (A : Nat → Bool) (l : Nat) := A (l/2) != (l%2==1)
def img (f : Nat → Nat) (l : Nat) := 2*(f (l/2)/2)+(f (l/2)%2+l%2)%2
def good (F : Rows) (A : Nat → Bool) (i : Nat) :=
  ∃ p < (F.getD i []).length, ∃ q < (F.getD i []).length, ev A (cell F i p) ≠ ev A (cell F i q)
def fail (F : Rows) := ¬∃ A, ∀ c < F.length, good F A c
def minimal (F : Rows) := ∀ i < F.length, ∃ A, ∀ j < F.length, j ≠ i → good F A j
def diff (F : Rows) (A : Nat → Bool) (i : Nat) :=
  ev A (cell F i 0) ≠ ev A (cell F i 1) ∨ ev A (cell F i 0) ≠ ev A (cell F i 2) ∨ ev A (cell F i 0) ≠ ev A (cell F i 3)
instance (F A i) : Decidable (diff F A i) := by unfold diff;infer_instance
def shape (F : Rows) := ∀ i < F.length, (F.getD i []).length = 4 ∧
  ∀ k l : Fin 4, cell F i k.val / 2 = cell F i l.val / 2 → k = l
def turn (A : Nat → Bool) (t : Nat) (v : Nat) := if v=t then !(A v) else A v
def binds (F : Rows) (a b : Nat) (A : Nat → Bool) :=
  litAt F a / 2 = litAt F b / 2 ∧
    ∀ i : Fin F.length, (i.val ≠ a/4 → diff F A i.val) ∧
      (i.val ≠ b/4 → diff F (turn A (litAt F a / 2)) i.val)
instance (F a b A) : Decidable (binds F a b A) := by unfold binds;infer_instance
theorem good_of_diff {F A i} (z : diff F A i) (l : (F.getD i []).length = 4) : good F A i := by
  rcases z with h|h|h
  · exact ⟨0,by omega,1,by omega,h⟩
  · exact ⟨0,by omega,2,by omega,h⟩
  · exact ⟨0,by omega,3,by omega,h⟩
theorem varmap (f l) : img f l / 2 = f (l/2)/2 := by unfold img;omega
def pre (f : Nat → Nat) (A : Nat → Bool) (v : Nat) := A (f v / 2) != (f v % 2 == 1)
theorem liftval (f A l) : ev (pre f A) l = ev A (img f l) := sign A _ _
theorem turnval (A t l) : ev (turn A t) l = if l/2=t then !(ev A l) else ev A l := by
  unfold ev turn
  split
  · exact (show ∀ a b : Bool, ((!a) != b) = !(a != b) by decide) _ _
  · rfl
def slot (D : Rows) (J : Nat → Nat) (a : Nat) := cell D (J (a/4)) (a%4) / 2
theorem force {C D : Rows} {J f : Nat → Nat}
    (sh : shape C) (bad : fail D)
    (covers : ∀ i < D.length, ∃ j < C.length, J j = i)
    (wid : ∀ i < C.length, (D.getD (J i) []).length = 4)
    (same : ∀ i < C.length, ∀ p < 4, img f (cell D (J i) p) = cell C i p)
    {a b A} (ha : a < C.length*4) (hb : b < C.length*4) (edge : binds C a b A) :
    slot D J a = slot D J b := by
  classical
  by_contra ne
  let t := litAt C a / 2
  let v := slot D J a
  have vm (i) (hi : i < C.length) (p) (hp : p < 4) :
      f (cell D (J i) p / 2)/2 = cell C i p / 2 := by rw [←varmap,same i hi p hp]
  have vt : f v/2 = t := vm (a/4) (by omega) (a%4) (by omega)
  let B := turn (pre f A) v
  apply bad
  refine ⟨B,?_⟩
  intro c hc
  obtain ⟨i,hi,rfl⟩ := covers _ hc
  have transfer (P) (h : ∀ p < 4, ev B (cell D (J i) p) = ev P (cell C i p))
      (e : diff C P i) : good D B (J i) := by
    apply good_of_diff _ (wid i hi)
    unfold diff
    rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
    exact e
  by_cases move : ∃ k < 4, cell D (J i) k / 2 = v
  · obtain ⟨k,hk,ek⟩ := move
    have kt : cell C i k / 2 = t := by rw [←vm i hi k hk,ek,vt]
    have iff' (p) (hp : p < 4) : cell D (J i) p / 2 = v ↔ cell C i p / 2 = t := by
      constructor
      · intro h;rw [←vm i hi p hp,h,vt]
      · intro h
        have eq := (sh i hi).2 ⟨p,hp⟩ ⟨k,hk⟩ (h.trans kt.symm)
        have pk : p = k := congrArg Fin.val eq
        rwa [pk]
    have ib : i ≠ b/4 := by
      intro m
      have q : cell C i (b%4) / 2 = t := by rw [m];exact edge.1.symm
      have l := (iff' (b%4) (by omega)).mpr q
      rw [m] at l
      exact ne l.symm
    apply transfer (turn A t) _ ((edge.2 ⟨i,hi⟩).2 ib)
    intro p hp
    unfold B
    rw [turnval,turnval,liftval,same i hi p hp]
    simp only [iff' p hp]
  · have ia : i ≠ a/4 := by
      intro m;apply move
      exact ⟨a%4,by omega,by rw [m];rfl⟩
    apply transfer A _ ((edge.2 ⟨i,hi⟩).1 ia)
    intro p hp
    have no : cell D (J i) p / 2 ≠ v := fun e => move ⟨p,hp,e⟩
    unfold B
    rw [turnval,if_neg no,liftval,same i hi p hp]
theorem impossible {C D : Rows} (f : Nat → Nat) (r : Nat) (idx inv prev : Nat → Nat)
    (assign : Nat → Nat → Bool)
    (sh : shape C) (mi : minimal C) (bad : fail D)
    (onto : ∀ c < D.length, ∃ d < C.length, (D.getD c []).map (img f) = C.getD d [])
    (seen : ∀ v < D.length, ∃ c < D.length, ∃ p < (D.getD c []).length, cell D c p / 2 = v)
    (size : D.length ≤ C.length) (small : r = C.length)
    (bound : ∀ j < C.length*4, idx j < C.length*4)
    (left : ∀ j < C.length*4, inv j < C.length*4 ∧ idx (inv j) = j)
    (cert : ∀ j < C.length*4, r ≤ j → prev j < j ∧ binds C (idx j) (idx (prev j)) (assign j))
    (bit : Nat → Bool)
    (agree : ∀ j < C.length*4, r ≤ j → bit (idx j) = bit (idx (prev j)))
    (sat : ∀ j : Fin C.length, ∃ k : Fin 4,
      (bit (4*j.val+0) != (cell C j.val 0 % 2 == 1)) ≠
      (bit (4*j.val+k.val) != (cell C j.val k.val % 2 == 1))) : False := by
  classical
  obtain ⟨e,ee⟩ := shorter C D f mi bad onto size
  have len : C.length = D.length := by simpa using Fintype.card_congr e
  let J := fun i : Nat => if h : i < C.length then (e ⟨i,h⟩).val else 0
  have cover (i) (h : i < D.length) : ∃ j < C.length, J j = i := by
    let v := e.symm ⟨i,h⟩
    exact ⟨v.val,v.isLt,by simp [J,v]⟩
  have mp (i) (h : i < C.length) : (D.getD (J i) []).map (img f) = C.getD i [] := by
    simp only [J,dif_pos h]
    exact ee ⟨i,h⟩
  have wid (i) (hi : i < C.length) : (D.getD (J i) []).length = 4 := by
    have p := congrArg List.length (mp i hi)
    simpa only [List.length_map,(sh _ hi).1] using p
  have same (i) (hi : i < C.length) (k) (hk : k < 4) :
      img f (cell D (J i) k) = cell C i k := by
    unfold cell
    rw [←mp i hi]
    have l : k < (D.getD (J i) []).length := (wid i hi).symm ▸ hk
    generalize D.getD (J i) [] = xs at l ⊢
    simp [List.getD_eq_getElem?_getD,l]
  let g := fun j => slot D J (idx j)
  let S := (Finset.range r).image g
  have mem : ∀ j < C.length*4, g j ∈ S := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      by_cases hjr : j < r
      · exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hjr,rfl⟩
      obtain ⟨a,b⟩ := cert j hj (by omega)
      have eq : g j = g (prev j) := force sh bad cover wid same (bound _ hj) (bound _ (a.trans hj)) b
      rw [eq];exact ih _ a (a.trans hj)
  have sub : Finset.range D.length ⊆ S := by
    intro v hv
    obtain ⟨i,hi,k,hk,h⟩ := seen _ (Finset.mem_range.mp hv)
    obtain ⟨j,hj,rfl⟩ := cover i hi
    rw [wid j hj] at hk
    obtain ⟨u,w⟩ := left (4*j+k) (by omega)
    have b := mem _ u
    simp only [g,w,slot,show (4*j+k)/4 = j by omega,show (4*j+k)%4=k by omega,h] at b
    exact b
  have h1 := Finset.card_le_card sub
  have h2 : S.card ≤ r := by simpa [S] using (Finset.card_image_le (s:=Finset.range r) (f:=g))
  rw [Finset.card_range] at h1
  have inj : Set.InjOn g (↑(Finset.range r) : Set Nat) := by
    apply Finset.card_image_iff.mp
    change S.card = (Finset.range r).card
    rw [Finset.card_range]
    omega
  let A := fun v : Nat => decide (∃ i : Fin r, g i.val = v ∧ bit (idx i.val) = true)
  have eq : ∀ j < C.length*4, A (g j) = bit (idx j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      by_cases h : j < r
      · have E : (∃ i : Fin r, g i.val = g j ∧ bit (idx i.val) = true) ↔ bit (idx j) = true := by
          constructor
          · rintro ⟨i,a,b⟩
            have ij := inj (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr h) a
            rwa [ij] at b
          · exact fun p => ⟨⟨j,h⟩,rfl,p⟩
        simp [A,E]
      obtain ⟨a,b⟩ := cert j hj (by omega)
      have gg : g j = g (prev j) := force sh bad cover wid same (bound _ hj) (bound _ (a.trans hj)) b
      rw [gg,ih _ a (a.trans hj),agree j hj (by omega)]
  let B := fun v => A v != (f v % 2 == 1)
  apply bad
  refine ⟨B,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := cover i hi
  have step (k) (hk : k < 4) : ev B (cell D (J j) k) =
      (bit (4*j+k) != (cell C j k % 2 == 1)) := by
    obtain ⟨u,w⟩ := left (4*j+k) (by omega)
    have zz := eq _ u
    simp only [g,w,slot,show (4*j+k)/4 = j by omega,show (4*j+k)%4=k by omega] at zz
    let Q := fun _ : Nat => bit (4*j+k)
    have es := liftval f Q (cell D (J j) k)
    rw [same j hj k hk] at es
    simpa only [ev,B,pre,Q,zz] using es
  obtain ⟨k,hk⟩ := sat ⟨j,hj⟩
  unfold good
  rw [wid j hj]
  refine ⟨0, by omega, k.val,k.isLt,?_⟩
  rw [step 0 (by omega),step k.val k.isLt]
  exact hk
def C : List (List Nat) := [[0, 2, 4, 6], [1, 3, 4, 6], [1, 2, 5, 6], [1, 2, 4, 7], [1, 2, 8, 10], [0, 3, 8, 10], [0, 2, 9, 10], [0, 2, 8, 11], [5, 6, 8, 10], [4, 7, 8, 10], [4, 6, 9, 10], [4, 6, 8, 11]]
abbrev n := 12
def idx (i : Nat) := ( [0, 1, 2, 3, 8, 9, 10, 11, 18, 19, 26, 27, 16, 20, 4, 17, 21, 5, 32, 36, 6, 33, 37, 7, 24, 28, 12, 25, 29, 13, 40, 44, 14, 41, 45, 15, 42, 46, 22, 43, 47, 23, 34, 38, 30, 35, 39, 31] : List Nat).getD i 0
def inv (i : Nat) := ( [0, 1, 2, 3, 14, 17, 20, 23, 4, 5, 6, 7, 26, 29, 32, 35, 12, 15, 8, 9, 13, 16, 38, 41, 24, 27, 10, 11, 25, 28, 44, 47, 18, 21, 42, 45, 19, 22, 43, 46, 30, 33, 36, 39, 31, 34, 37, 40] : List Nat).getD i 0
def ancestor (i : Nat) := ( [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1, 1, 15, 2, 2, 18, 3, 3, 21, 4, 4, 24, 5, 5, 27, 6, 6, 30, 7, 7, 33, 8, 8, 36, 9, 9, 39, 10, 10, 42, 11, 11, 45] : List Nat).getD i 0
def crit (i k : Nat) := (( [48, 60, 26, 22, 62, 14, 20, 36, 4, 52, 46, 30] : List Nat).getD i 0).testBit k
def assign (i k : Nat) := (( [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 14, 51, 50, 2, 60, 4, 52, 60, 56, 8, 12, 20, 36, 25, 24, 40, 22, 46, 30, 22, 18, 34, 38, 46, 34, 2, 18, 30, 14, 4, 8, 40, 56, 52, 36] : List Nat).getD i 0).testBit k
def witness (i : Nat) := (94557989926894 : Nat).testBit i
theorem c1 : ∀ i : Fin C.length, (C.getD i.val []).length = 4 ∧
  ∀ k l : Fin 4, cell C i.val k.val / 2 = cell C i.val l.val / 2 → k = l := by decide +kernel
theorem c2 : ∀ i j : Fin C.length, j.val ≠ i.val → diff C (crit i.val) j.val := by decide +kernel
theorem c3 : ∀ j : Fin (C.length*4), idx j.val < C.length*4 ∧
  inv j.val < C.length*4 ∧ idx (inv j.val) = j.val := by decide +kernel
set_option maxRecDepth 8000 in
theorem c4 : ∀ j : Fin (C.length*4), n ≤ j.val → ancestor j.val < j.val ∧
  binds C (idx j.val) (idx (ancestor j.val)) (assign j.val) := by decide +kernel
theorem tie : ∀ j : Fin (C.length*4), n ≤ j.val → witness (idx j.val) = witness (idx (ancestor j.val)) := by decide +kernel
theorem sh : shape C := fun i h => c1 ⟨i,h⟩
theorem mini : minimal C := fun i h => ⟨crit i,fun j hj ne =>
  good_of_diff (c2 ⟨i,h⟩ ⟨j,hj⟩ ne) (sh _ hj).1⟩
end PEqualNP.Outside.L_lib_26067_aux
open PEqualNP.Outside.L_lib_26067_aux
theorem PEqualNP.Outside.L_lib_26067 : ∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4, 6], [1, 3, 4, 6], [1, 2, 5, 6], [1, 2, 4, 7], [1, 2, 8, 10], [0, 3, 8, 10], [0, 2, 9, 10], [0, 2, 8, 11], [5, 6, 8, 10], [4, 7, 8, 10], [4, 6, 9, 10], [4, 6, 8, 11]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ¬ ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 12 := by
  intro D0 he
  change D0 = C at he
  subst D0
  dsimp only
  intro z
  obtain ⟨D,f,⟨sq,bad,_,onto⟩,hs⟩ := z
  exact impossible f (n) idx inv ancestor assign sh mini bad onto sq.2 hs (by decide +kernel)
    (fun j a => (c3 ⟨j,a⟩).1) (fun j a => (c3 ⟨j,a⟩).2) (fun j a b => c4 ⟨j,a⟩ b)
    witness (fun j a b => tie ⟨j,a⟩ b) (by decide +kernel)
