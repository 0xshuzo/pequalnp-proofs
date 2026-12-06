import Mathlib.Data.Fintype.Perm
namespace PEqualNP.Outside.L_lib_27752_aux
-- SPDX-License-Identifier: Apache-2.0
-- bose317. L-lib-27752. Original forced-identification proof for the negation of L-lib-25898.
-- Original negative certificate by pairs of assignments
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
      exact PEqualNP.Outside.L_lib_27752_aux.sign A _ _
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
def litAt (F : Rows) (j : Nat) := cell F (j/3) (j%3)
def ev (A : Nat → Bool) (l : Nat) := A (l/2) != (l%2==1)
def img (f : Nat → Nat) (l : Nat) := 2*(f (l/2)/2)+(f (l/2)%2+l%2)%2
def good (F : Rows) (A : Nat → Bool) (i : Nat) :=
  ∃ p < (F.getD i []).length, ∃ q < (F.getD i []).length, ev A (cell F i p) ≠ ev A (cell F i q)
def fail (F : Rows) := ¬∃ A, ∀ c < F.length, good F A c
def minimal (F : Rows) := ∀ i < F.length, ∃ A, ∀ j < F.length, j ≠ i → good F A j
def diff (F : Rows) (A : Nat → Bool) (i : Nat) :=
  ev A (cell F i 0) ≠ ev A (cell F i 1) ∨ ev A (cell F i 0) ≠ ev A (cell F i 2)
instance (F A i) : Decidable (diff F A i) := by unfold diff;infer_instance
def shape (F : Rows) := ∀ i < F.length, (F.getD i []).length = 3 ∧
  ∀ k l : Fin 3, cell F i k.val / 2 = cell F i l.val / 2 → k = l
def turn (A : Nat → Bool) (t : Nat) (v : Nat) := if v=t then !(A v) else A v
def binds (F : Rows) (a b : Nat) (A : Nat → Bool) :=
  litAt F a / 2 = litAt F b / 2 ∧
    ∀ i : Fin F.length, (i.val ≠ a/3 → diff F A i.val) ∧
      (i.val ≠ b/3 → diff F (turn A (litAt F a / 2)) i.val)
instance (F a b A) : Decidable (binds F a b A) := by unfold binds;infer_instance
theorem good_of_diff {F A i} (z : diff F A i) (l : (F.getD i []).length = 3) : good F A i := by
  rcases z with h|h
  · exact ⟨0,by omega,1,by omega,h⟩
  · exact ⟨0,by omega,2,by omega,h⟩
theorem varmap (f l) : img f l / 2 = f (l/2)/2 := by unfold img;omega
def pre (f : Nat → Nat) (A : Nat → Bool) (v : Nat) := A (f v / 2) != (f v % 2 == 1)
theorem liftval (f A l) : ev (pre f A) l = ev A (img f l) := sign A _ _
theorem turnval (A t l) : ev (turn A t) l = if l/2=t then !(ev A l) else ev A l := by
  unfold ev turn
  split
  · exact (show ∀ a b : Bool, ((!a) != b) = !(a != b) by decide) _ _
  · rfl
def slot (D : Rows) (J : Nat → Nat) (a : Nat) := cell D (J (a/3)) (a%3) / 2
theorem force {C D : Rows} {J f : Nat → Nat}
    (sh : shape C) (bad : fail D)
    (covers : ∀ i < D.length, ∃ j < C.length, J j = i)
    (wid : ∀ i < C.length, (D.getD (J i) []).length = 3)
    (same : ∀ i < C.length, ∀ p < 3, img f (cell D (J i) p) = cell C i p)
    {a b A} (ha : a < C.length*3) (hb : b < C.length*3) (edge : binds C a b A) :
    slot D J a = slot D J b := by
  classical
  by_contra ne
  let t := litAt C a / 2
  let v := slot D J a
  have vm (i) (hi : i < C.length) (p) (hp : p < 3) :
      f (cell D (J i) p / 2)/2 = cell C i p / 2 := by rw [←varmap,same i hi p hp]
  have vt : f v/2 = t := vm (a/3) (by omega) (a%3) (by omega)
  let B := turn (pre f A) v
  apply bad
  refine ⟨B,?_⟩
  intro c hc
  obtain ⟨i,hi,rfl⟩ := covers _ hc
  have transfer (P) (h : ∀ p < 3, ev B (cell D (J i) p) = ev P (cell C i p))
      (e : diff C P i) : good D B (J i) := by
    apply good_of_diff _ (wid i hi)
    unfold diff
    rw [h 0 (by decide),h 1 (by decide),h 2 (by decide)]
    exact e
  by_cases move : ∃ k < 3, cell D (J i) k / 2 = v
  · obtain ⟨k,hk,ek⟩ := move
    have kt : cell C i k / 2 = t := by rw [←vm i hi k hk,ek,vt]
    have iff' (p) (hp : p < 3) : cell D (J i) p / 2 = v ↔ cell C i p / 2 = t := by
      constructor
      · intro h;rw [←vm i hi p hp,h,vt]
      · intro h
        have eq := (sh i hi).2 ⟨p,hp⟩ ⟨k,hk⟩ (h.trans kt.symm)
        have pk : p = k := congrArg Fin.val eq
        rwa [pk]
    have ib : i ≠ b/3 := by
      intro m
      have q : cell C i (b%3) / 2 = t := by rw [m];exact edge.1.symm
      have l := (iff' (b%3) (by omega)).mpr q
      rw [m] at l
      exact ne l.symm
    apply transfer (turn A t) _ ((edge.2 ⟨i,hi⟩).2 ib)
    intro p hp
    unfold B
    rw [turnval,turnval,liftval,same i hi p hp]
    simp only [iff' p hp]
  · have ia : i ≠ a/3 := by
      intro m;apply move
      exact ⟨a%3,by omega,by rw [m];rfl⟩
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
    (size : D.length ≤ C.length) (small : r < C.length)
    (bound : ∀ j < C.length*3, idx j < C.length*3)
    (left : ∀ j < C.length*3, inv j < C.length*3 ∧ idx (inv j) = j)
    (cert : ∀ j < C.length*3, r ≤ j → prev j < j ∧ binds C (idx j) (idx (prev j)) (assign j)) : False := by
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
  have wid (i) (hi : i < C.length) : (D.getD (J i) []).length = 3 := by
    have p := congrArg List.length (mp i hi)
    simpa only [List.length_map,(sh _ hi).1] using p
  have same (i) (hi : i < C.length) (k) (hk : k < 3) :
      img f (cell D (J i) k) = cell C i k := by
    unfold cell
    rw [←mp i hi]
    have l : k < (D.getD (J i) []).length := (wid i hi).symm ▸ hk
    generalize D.getD (J i) [] = xs at l ⊢
    simp [List.getD_eq_getElem?_getD,l]
  let g := fun j => slot D J (idx j)
  let S := (Finset.range r).image g
  have mem : ∀ j < C.length*3, g j ∈ S := by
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
    obtain ⟨u,w⟩ := left (3*j+k) (by omega)
    have b := mem _ u
    simp only [g,w,slot,show (3*j+k)/3 = j by omega,show (3*j+k)%3=k by omega,h] at b
    exact b
  have h1 := Finset.card_le_card sub
  have h2 : S.card ≤ r := by simpa [S] using (Finset.card_image_le (s:=Finset.range r) (f:=g))
  rw [Finset.card_range] at h1
  omega
def C : List (List Nat) := [[0, 3, 4], [7, 8, 10], [13, 15, 17], [18, 21, 12], [23, 25, 27], [28, 31, 32], [35, 36, 39], [41, 42, 44], [47, 3, 8], [49, 50, 53], [54, 57, 36], [52, 15, 10], [1, 39, 3], [41, 24, 32], [59, 61, 31], [62, 65, 50], [61, 66, 39], [69, 70, 64], [72, 75, 77], [1, 50, 38], [24, 33, 4], [74, 32, 36], [36, 53, 78], [8, 70, 81], [82, 14, 65], [13, 34, 50], [46, 54, 84], [30, 52, 86], [84, 11, 43], [62, 41, 0], [46, 51, 19], [29, 1, 75], [46, 49, 88], [56, 52, 21], [2, 54, 17], [80, 57, 2], [58, 65, 52], [21, 22, 2], [15, 47, 90], [0, 29, 12], [10, 47, 49], [44, 49, 18], [69, 18, 4], [9, 50, 30], [7, 65, 72], [87, 82, 12], [48, 46, 16], [63, 92, 46], [92, 29, 30], [80, 11, 93], [25, 67, 57], [28, 61, 67], [37, 43, 31], [72, 3, 13], [43, 95, 65], [88, 91, 77], [57, 38, 83], [0, 78, 77], [44, 10, 72], [15, 12, 65], [58, 30, 68], [73, 70, 48], [49, 57, 11], [41, 7, 49], [19, 5, 67], [8, 26, 37], [7, 13, 35], [80, 94, 49]]
abbrev n := 68
def idx (i : Nat) := ( [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 42, 43, 45, 46, 49, 51, 52, 53, 54, 55, 56, 68, 71, 72, 80, 83, 98, 116, 142, 163, 202, 149, 144, 166, 165, 135, 84, 170, 136, 201, 147, 105, 172, 173, 167, 95, 63, 183, 36, 57, 94, 117, 89, 171, 38, 102, 113, 160, 25, 107, 62, 128, 193, 132, 190, 198, 69, 129, 195, 26, 120, 175, 188, 148, 35, 85, 11, 178, 137, 161, 75, 119, 199, 73, 177, 114, 34, 104, 140, 92, 125, 127, 192, 101, 111, 112, 40, 60, 150, 196, 93, 118, 145, 153, 81, 131, 158, 181, 146, 44, 41, 61, 64, 76, 200, 32, 65, 66, 197, 156, 37, 50, 59, 169, 39, 189, 88, 86, 157, 162, 123, 174, 90, 121, 139, 143, 78, 96, 115, 138, 191, 97, 122, 186, 124, 203, 185, 58, 91, 47, 77, 130, 33, 67, 100, 110, 82, 79, 103, 106, 168, 152, 187, 99, 108, 180, 48, 154, 87, 141, 74, 179, 133, 164, 109, 151, 155, 194, 126, 182, 70, 184, 134, 159, 176] : List Nat).getD i 0
def inv (i : Nat) := ( [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 95, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 77, 88, 24, 25, 26, 27, 28, 134, 171, 105, 93, 67, 139, 73, 143, 115, 129, 29, 30, 128, 31, 32, 168, 185, 33, 140, 34, 35, 36, 37, 38, 39, 68, 166, 141, 116, 130, 79, 65, 131, 135, 136, 172, 40, 85, 199, 41, 42, 102, 189, 99, 132, 169, 155, 176, 43, 123, 175, 44, 55, 94, 146, 187, 145, 71, 151, 167, 108, 119, 69, 64, 156, 160, 45, 182, 173, 112, 74, 177, 106, 60, 178, 78, 183, 193, 174, 113, 114, 75, 104, 157, 46, 70, 120, 100, 89, 152, 161, 149, 163, 109, 197, 110, 80, 86, 170, 124, 82, 191, 201, 54, 57, 97, 158, 153, 107, 188, 47, 154, 51, 121, 127, 59, 92, 50, 117, 194, 180, 122, 186, 195, 138, 147, 125, 202, 76, 98, 148, 48, 192, 53, 52, 63, 179, 142, 56, 72, 61, 62, 150, 90, 203, 103, 96, 190, 184, 126, 198, 66, 200, 165, 162, 181, 91, 144, 83, 159, 111, 81, 196, 87, 118, 137, 84, 101, 133, 58, 49, 164] : List Nat).getD i 0
def ancestor (i : Nat) := ( [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67, 67, 1, 1, 1, 1, 73, 77, 2, 2, 2, 3, 3, 3, 4, 4, 4, 85, 5, 5, 5, 89, 92, 92, 6, 6, 95, 95, 97, 99, 99, 7, 7, 102, 104, 8, 8, 9, 9, 9, 108, 10, 10, 11, 12, 115, 115, 13, 14, 14, 120, 120, 15, 15, 15, 15, 123, 125, 16, 16, 16, 17, 17, 18, 18, 18, 18, 134, 19, 19, 19, 19, 20, 20, 143, 21, 146, 146, 22, 149, 23, 23, 151, 151, 152, 152, 152, 24, 24, 159, 160, 160, 161, 162, 163, 25, 25, 166, 166, 168, 26, 26, 26, 171, 173, 27, 27, 28, 28, 178, 180, 181, 29, 183, 30, 30, 31, 31, 32, 32, 189, 191, 192, 33, 33, 194, 34, 34, 35, 199, 37, 37, 37] : List Nat).getD i 0
def crit (i k : Nat) := (( [6737205236538, 73657551302414, 90150814141918, 194201715838366, 161560450924830, 143074895241502, 36549475749630, 163768300522718, 12359717234478, 105543271067334, 41423159795390, 4387787870014, 40856425044664, 161560450928926, 240595131027798, 107463817895838, 240602647220566, 176626713857982, 106780786416854, 83553198612318, 194569660587774, 143074895307038, 100964905241942, 35994455347102, 90011227770206, 100964904848734, 41423294013374, 240603250150750, 37025247502270, 2336872829214, 176061863793086, 142937456353566, 125197606182102, 124987246842246, 90150814141662, 8781072798526, 4387720761150, 161560450926878, 72421048048854, 213316939014430, 24172548427710, 198952676805886, 176609533988798, 16757631618878, 159413501660934, 231807157128542, 90021916830916, 2339020312862, 107462711156638, 37093966978974, 194569660583678, 240594057285974, 240739078393182, 40141949357310, 37023096868798, 107605420137686, 170360871947614, 100415149428054, 194561074842878, 37098258796478, 4388257632062, 3253919649566, 24172498096062, 106918186503894, 194578250518270, 161560450933022, 36549475880702, 177760585224126] : List Nat).getD i 0).testBit k
def assign (i k : Nat) := (( [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 194348608243964, 106668580916436, 82522301999364, 161362614012204, 2336872829214, 100415150476630, 40272913473208, 6737205236536, 83553157003072, 82728456172288, 51392080322286, 151922532036396, 194569660587774, 6736668365630, 194578250518270, 90146467946374, 73657551300358, 101145291263750, 161611451567902, 74757062928158, 161560450933022, 51392080320238, 23073036406702, 161619775168814, 163810474430254, 24172548427678, 4387787870014, 37093966979006, 159362064682398, 37096144342974, 49652787196576, 82728464560896, 49669965885164, 111114372017832, 40941081988862, 90011227770206, 230744421158238, 72421048048854, 139902942326470, 90150814141662, 90021916830916, 90144352767902, 124987246845830, 161559914057502, 143134223338284, 124987246842246, 161560450926878, 161560450926878, 161560450928926, 106918760046294, 194569660649214, 161560450933022, 94376931302614, 143083485192478, 107463784505246, 193661304414638, 83424847064390, 151870988230942, 94376931351766, 82530889886020, 71660865818886, 240741125382470, 94377468120278, 94376931253462, 143074895175966, 40872362512062, 36549475880702, 111866560925438, 82453645438790, 100964905241942, 122801247641312, 94376931351766, 101145027745860, 240602613797206, 36558066207998, 101145291988806, 94514907073750, 12290997760800, 143074359087390, 163768298425566, 94376931351766, 37023096868798, 163768296328414, 194561074842878, 82479358658900, 176661064814510, 106720749677764, 2339020312862, 41421145477054, 82738135592512, 135514693725760, 90021916830916, 101017568832838, 82728471899974, 125197622959318, 222242687619334, 166001176584494, 100046153653574, 176693989919998, 101017619164486, 94548724704966, 209058091903204, 100964904848734, 107463784341406, 137703919070918, 101017518501190, 122319086186208, 4387720761150, 72210621600006, 41423294013374, 107468112912094, 8781072798526, 240601908268374, 143125633403692, 163810474304430, 123887735214470, 240594594156886, 4388257632062, 240602647220566, 240594057285974, 40270799409342, 107461669293982, 72558618681118, 107468112863134, 71454770274054, 240784074019590, 4387720761150, 193651640738222, 240594057285974, 194578250518270, 176609533988798, 82530889886020, 176661073596350, 3253919649566, 159361964155142, 106712066940118, 161568235561262] : List Nat).getD i 0).testBit k
theorem c1 : ∀ i : Fin C.length, (C.getD i.val []).length = 3 ∧
  ∀ k l : Fin 3, cell C i.val k.val / 2 = cell C i.val l.val / 2 → k = l := by decide +kernel
theorem c2 : ∀ i j : Fin C.length, j.val ≠ i.val → diff C (crit i.val) j.val := by decide +kernel
theorem c3 : ∀ j : Fin (C.length*3), idx j.val < C.length*3 ∧
  inv j.val < C.length*3 ∧ idx (inv j.val) = j.val := by decide +kernel
set_option maxRecDepth 8000 in
theorem c4 : ∀ j : Fin (C.length*3), n-1 ≤ j.val → ancestor j.val < j.val ∧
  binds C (idx j.val) (idx (ancestor j.val)) (assign j.val) := by decide +kernel
theorem sh : shape C := fun i h => c1 ⟨i,h⟩
theorem mini : minimal C := fun i h => ⟨crit i,fun j hj ne =>
  good_of_diff (c2 ⟨i,h⟩ ⟨j,hj⟩ ne) (sh _ hj).1⟩
end PEqualNP.Outside.L_lib_27752_aux
open PEqualNP.Outside.L_lib_27752_aux
theorem PEqualNP.Outside.L_lib_27752 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [7, 8, 10], [13, 15, 17], [18, 21, 12], [23, 25, 27], [28, 31, 32], [35, 36, 39], [41, 42, 44], [47, 3, 8], [49, 50, 53], [54, 57, 36], [52, 15, 10], [1, 39, 3], [41, 24, 32], [59, 61, 31], [62, 65, 50], [61, 66, 39], [69, 70, 64], [72, 75, 77], [1, 50, 38], [24, 33, 4], [74, 32, 36], [36, 53, 78], [8, 70, 81], [82, 14, 65], [13, 34, 50], [46, 54, 84], [30, 52, 86], [84, 11, 43], [62, 41, 0], [46, 51, 19], [29, 1, 75], [46, 49, 88], [56, 52, 21], [2, 54, 17], [80, 57, 2], [58, 65, 52], [21, 22, 2], [15, 47, 90], [0, 29, 12], [10, 47, 49], [44, 49, 18], [69, 18, 4], [9, 50, 30], [7, 65, 72], [87, 82, 12], [48, 46, 16], [63, 92, 46], [92, 29, 30], [80, 11, 93], [25, 67, 57], [28, 61, 67], [37, 43, 31], [72, 3, 13], [43, 95, 65], [88, 91, 77], [57, 38, 83], [0, 78, 77], [44, 10, 72], [15, 12, 65], [58, 30, 68], [73, 70, 48], [49, 57, 11], [41, 7, 49], [19, 5, 67], [8, 26, 37], [7, 13, 35], [80, 94, 49]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 68) := by
  intro h
  have z := h C rfl
  obtain ⟨D,f,⟨sq,bad,_,onto⟩,hs⟩ := z
  exact impossible f (n-1) idx inv ancestor assign sh mini bad onto sq.2 hs (by decide +kernel)
    (fun j a => (c3 ⟨j,a⟩).1) (fun j a => (c3 ⟨j,a⟩).2) (fun j a b => c4 ⟨j,a⟩ b)
