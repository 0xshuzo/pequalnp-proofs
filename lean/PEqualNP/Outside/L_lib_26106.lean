import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26106_aux

private def val (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)
private def good (A : ℕ → Bool) (C : List ℕ) : Prop :=
  ∃ p ∈ C, ∃ q ∈ C, val A p ≠ val A q
private def atPos (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    val A ((F.getD c []).getD p 0) ≠ val A ((F.getD c []).getD q 0)

private theorem indexed (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) :
    atPos F A c ↔ good A (F.getD c []) := by
  constructor
  · rintro ⟨p,hp,q,hq,e⟩
    exact ⟨_,by rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem _,_,
      by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem _,e⟩
  · rintro ⟨p,hp,q,hq,ne⟩
    obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨j,hj,g⟩ := List.mem_iff_getElem.mp hq
    refine ⟨i,hi,j,hj,?_⟩
    rwa [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,h,g]

private def tailOf (x : ℕ) (C : List ℕ) : List ℕ := C.filter (fun l => l / 2 ≠ x)
private def changeSign (a b : ℕ) (l : ℕ) : ℕ :=
  if a = b then 2 * (l / 2) + (1 - l % 2) else l

private theorem tail_mem {C : List ℕ} {x l : ℕ} : l ∈ tailOf x C ↔ l ∈ C ∧ l / 2 ≠ x := by
  simp [tailOf]

private theorem pivot_mem (x a : ℕ) (C : List ℕ) (ha : a < 2)
    (hn : C.count (2*x+a) = 1) (hz : C.count (2*x+(1-a)) = 0) (l : ℕ) :
    l ∈ C ↔ l = 2*x+a ∨ l ∈ tailOf x C := by
  have he : 2*x+a ∈ C := List.count_pos_iff.mp (by omega)
  have hf : 2*x+(1-a) ∉ C := List.count_eq_zero.mp hz
  rw [tail_mem]
  constructor
  · intro h
    by_cases hp : l/2 = x
    · left
      by_contra he'
      have : l = 2*x+(1-a) := by omega
      exact hf (this ▸ h)
    · exact Or.inr ⟨h,hp⟩
  · rintro (rfl | ⟨h,_⟩)
    · exact he
    · exact h

private def mixed (L : List Bool) : Prop := true ∈ L ∧ false ∈ L

private theorem good_mixed (A : ℕ → Bool) (C : List ℕ) : good A C ↔ mixed (C.map (val A)) := by
  simp only [good,mixed,List.mem_map]
  constructor
  · rintro ⟨p,hp,q,hq,hn⟩
    cases h : val A p <;> cases g : val A q <;> simp only [h,g] at hn
    · exact (hn rfl).elim
    · exact ⟨⟨q,hq,g⟩,⟨p,hp,h⟩⟩
    · exact ⟨⟨p,hp,h⟩,⟨q,hq,g⟩⟩
    · exact (hn rfl).elim
  · rintro ⟨⟨p,hp,h⟩,⟨q,hq,g⟩⟩
    exact ⟨p,hp,q,hq,by simp [h,g]⟩

private theorem joined (L K : List Bool) (hL : L ≠ []) (hK : K ≠ []) :
    mixed (L ++ K) ↔ ∃ u : Bool, mixed (u :: L) ∧ mixed ((!u) :: K) := by
  have a : true ∈ L ∨ false ∈ L := by
    cases L with
    | nil => contradiction
    | cons l ls => cases l <;> simp
  have b : true ∈ K ∨ false ∈ K := by
    cases K with
    | nil => contradiction
    | cons l ls => cases l <;> simp
  simp [mixed,Bool.exists_bool,List.mem_append]
  tauto

private theorem mix_flip (e : Bool) (L : List Bool) :
    mixed (L.map (fun u => u != e)) ↔ mixed L := by
  cases e <;> simp [mixed,Bool.exists_bool, and_comm]

private theorem mixed_head (A : ℕ → Bool) (x a : ℕ) (C : List ℕ) :
    (∀ l, l ∈ C ↔ l = 2*x+a ∨ l ∈ tailOf x C) →
    (good A C ↔ mixed (val A (2*x+a) :: (tailOf x C).map (val A))) := by
  intro h
  rw [good_mixed]
  simp only [mixed,List.mem_map,List.mem_cons,h]
  aesop

private theorem head_value (A : ℕ → Bool) (x a : ℕ) (ha : a < 2) :
    val A (2*x+a) = (A x != (a == 1)) := by
  unfold val
  rw [show (2*x+a)/2=x by omega,show (2*x+a)%2=a by omega]

private theorem sign_value (A : ℕ → Bool) (a b l : ℕ) :
    val A (changeSign a b l) = (val A l != decide (a = b)) := by
  by_cases h : a = b
  · have E : (2*(l/2)+(1-l%2))/2=l/2 := by omega
    have G : (2*(l/2)+(1-l%2))%2=1-l%2 := by omega
    simp only [changeSign,if_pos h,val,E,G,decide_true]
    rcases (show l%2=0 ∨ l%2=1 by omega) with v | v <;> cases A (l/2) <;> simp [v,h]
  · simp [changeSign,h]

private theorem head_relation (A : ℕ → Bool) (x a b : ℕ) (ha : a < 2) (hb : b < 2) :
    (val A (2*x+b) != decide (a = b)) = !val A (2*x+a) := by
  rw [head_value A x a ha,head_value A x b hb]
  interval_cases a <;> interval_cases b <;> cases A x <;> decide

private theorem rest_update {A : ℕ→Bool} {x l : ℕ} (u : Bool) (hn : l/2 ≠ x) :
    val (Function.update A x u) l = val A l := by
  simp [val,Function.update_of_ne hn]

private theorem mix_row_flip (A : ℕ → Bool) (x a b : ℕ) (hb : b < 2) (ha : a < 2)
    (C : List ℕ) :
    mixed (val A (2*x+b) :: C.map (val A)) ↔
      mixed ((!val A (2*x+a)) :: (C.map (val A)).map (fun u => u != decide (a = b))) := by
  rw [←mix_flip (decide (a = b)) (val A (2*x+b) :: C.map (val A))]
  conv_lhs => rw [List.map_cons,head_relation A x a b ha hb]

private theorem flip_write (u v : Bool) : ((u != v) != v) = u := by
  cases u <;> cases v <;> decide

private theorem map_rest (A : ℕ→Bool) (x : ℕ) (u : Bool) (C : List ℕ) :
    (tailOf x C).map (val (Function.update A x u)) = (tailOf x C).map (val A) := by
  apply List.map_congr_left
  exact fun l hl => rest_update u (tail_mem.mp hl).2

private theorem resolve_local (x a b : ℕ) (Ci Cj : List ℕ) (ha : a < 2) (hb : b < 2)
    (hmi : ∀ l, l ∈ Ci ↔ l = 2*x+a ∨ l ∈ tailOf x Ci)
    (hmj : ∀ l, l ∈ Cj ↔ l = 2*x+b ∨ l ∈ tailOf x Cj)
    (hi : tailOf x Ci ≠ []) (hj : tailOf x Cj ≠ []) (A : ℕ → Bool) :
    let C := tailOf x Ci ++ (tailOf x Cj).map (changeSign a b)
    ((good A Ci → good A Cj → good A C) ∧
      (good A C → ∃ u : Bool, good (Function.update A x u) Ci ∧ good (Function.update A x u) Cj)) := by
  dsimp only
  let Q₁ := (tailOf x Ci).map (val A)
  let Q₂ := ((tailOf x Cj).map (val A)).map (fun u => u != decide (a = b))
  have h₁ : Q₁ ≠ [] := by simpa [Q₁] using hi
  have h₂ : Q₂ ≠ [] := by simpa [Q₂] using hj
  have hr : good A (tailOf x Ci ++ (tailOf x Cj).map (changeSign a b)) ↔ mixed (Q₁ ++ Q₂) := by
    rw [good_mixed,List.map_append]
    simp only [Q₁,Q₂,List.map_map,Function.comp_def,sign_value]
  constructor
  · intro gi gj
    apply hr.mpr
    apply (joined Q₁ Q₂ h₁ h₂).mpr
    exact ⟨val A (2*x+a),(mixed_head A x a Ci hmi).mp gi,
      (mix_row_flip A x a b hb ha _).mp ((mixed_head A x b Cj hmj).mp gj)⟩
  · intro g
    obtain ⟨u,gu,gv⟩ := (joined Q₁ Q₂ h₁ h₂).mp (hr.mp g)
    let s := u != (a == 1)
    let B := Function.update A x s
    have hu : val B (2*x+a) = u := by
      rw [head_value B x a ha]
      simp only [B,Function.update_self,s,flip_write]
    refine ⟨s,(mixed_head B x a Ci hmi).mpr ?_,(mixed_head B x b Cj hmj).mpr ?_⟩
    · rw [hu]
      unfold B
      rwa [map_rest]
    · apply (mix_row_flip B x a b hb ha _).mpr
      rw [hu]
      unfold B
      rwa [map_rest]

private theorem fill_one (A : ℕ → Bool) (x a : ℕ) (C : List ℕ) (ha : a < 2)
    (hmi : ∀ l, l ∈ C ↔ l = 2*x+a ∨ l ∈ tailOf x C) (h : tailOf x C ≠ []) :
    ∃ u : Bool, good (Function.update A x u) C := by
  obtain ⟨l,hl⟩ : ∃ l, l ∈ tailOf x C := by
    cases H : tailOf x C with
    | nil => exact (h H).elim
    | cons p ps => exact ⟨p,by simp⟩
  let s := (!val A l) != (a == 1)
  refine ⟨s,2*x+a,(hmi _).mpr (Or.inl rfl),l,(tail_mem.mp hl).1,?_⟩
  rw [head_value _ _ _ ha,rest_update _ (tail_mem.mp hl).2]
  simp [s,flip_write]

private def skipIndex (i k : ℕ) : ℕ := if k < i then k else k+1

private theorem skip_inj (i : ℕ) : Function.Injective (skipIndex i) := by
  intro a b h
  unfold skipIndex at h
  split at h <;> split at h <;> omega

private theorem erase_read (L : List (List ℕ)) (i k : ℕ) (hi : i < L.length)
    (hk : k < (L.eraseIdx i).length) :
    skipIndex i k < L.length ∧ skipIndex i k ≠ i ∧
    (L.eraseIdx i).getD k [] = L.getD (skipIndex i k) [] := by
  have hlen := List.length_eraseIdx_of_lt hi
  unfold skipIndex
  by_cases h : k < i
  · simp only [if_pos h]
    have hk' : k<L.length := by omega
    refine ⟨hk',by omega,?_⟩
    rw [List.getD_eq_getElem _ _ hk,List.getD_eq_getElem _ _ hk',List.getElem_eraseIdx_of_lt hk h]
  · simp only [if_neg h]
    have hk' : k+1<L.length := by omega
    refine ⟨hk',by omega,?_⟩
    rw [List.getD_eq_getElem _ _ hk,List.getD_eq_getElem _ _ hk',List.getElem_eraseIdx_of_ge hk (by omega)]

private theorem erase_back (L : List (List ℕ)) (i t : ℕ) (hi : i < L.length)
    (ht : t<L.length) (hne : t≠i) :
    ∃ k<(L.eraseIdx i).length, skipIndex i k=t := by
  have hlen := List.length_eraseIdx_of_lt hi
  by_cases h : t < i
  · exact ⟨t,by omega,by simp [skipIndex,h]⟩
  · refine ⟨t-1,by omega,?_⟩
    rw [skipIndex,if_neg (by omega)]
    omega

private def bad (F : List (List ℕ)) : Prop := ¬ ∃ A : ℕ→Bool, ∀ c<F.length, good A (F.getD c [])
private def minl (F : List (List ℕ)) : Prop :=
  ∀ c<F.length, ∃ A : ℕ→Bool, ∀ d<F.length, d≠c → good A (F.getD d [])

private theorem surgery (F : List (List ℕ)) (x i j a b : ℕ) (hij : i<j) (hj : j<F.length)
    (ha : a<2) (hb : b<2)
    (hpi : (F.getD i []).count (2*x+a)=1) (hni : (F.getD i []).count (2*x+(1-a))=0)
    (hpj : (F.getD j []).count (2*x+b)=1) (hnj : (F.getD j []).count (2*x+(1-b))=0)
    (hneI : tailOf x (F.getD i []) ≠ []) (hneJ : tailOf x (F.getD j []) ≠ [])
    (out : ∀ k<F.length, k≠i → k≠j → ∀ l∈F.getD k [], l/2≠x) :
    let C := tailOf x (F.getD i []) ++ (tailOf x (F.getD j [])).map (changeSign a b)
    let R := ((F.eraseIdx j).eraseIdx i) ++ [C]
    (bad F ↔ bad R) ∧ (minl F ↔ minl R) := by
  dsimp only
  let U := F.eraseIdx j
  let T := U.eraseIdx i
  let n := T.length
  let r (k : ℕ) := skipIndex j (skipIndex i k)
  let C := tailOf x (F.getD i []) ++ (tailOf x (F.getD j [])).map (changeSign a b)
  let R := T ++ [C]
  change (bad F ↔ bad R) ∧ (minl F ↔ minl R)
  have hU : i<U.length := by
    change i<(F.eraseIdx j).length
    rw [List.length_eraseIdx_of_lt hj]
    omega
  have si : skipIndex j i=i := by simp [skipIndex,hij]
  have ri : Function.Injective r := (skip_inj j).comp (skip_inj i)
  have data (k : ℕ) (hk : k<n) : r k<F.length ∧ r k≠i ∧ r k≠j ∧ T.getD k []=F.getD (r k) [] := by
    obtain ⟨hK,z,e⟩ := erase_read U i k hU hk
    obtain ⟨hK',z',e'⟩ := erase_read F j _ hj hK
    exact ⟨hK',fun h => z (skip_inj j (h.trans si.symm)),z',e.trans e'⟩
  have back (k : ℕ) (hk : k<F.length) (ik : k≠i) (jk : k≠j) : ∃ u<n,r u=k := by
    obtain ⟨d,hd,e⟩ := erase_back F j k hj hk jk
    obtain ⟨u,hu,g⟩ := erase_back U i d hU hd (fun h => ik (e.symm.trans (h ▸ si)))
    exact ⟨u,hu,by unfold r; rw [g,e]⟩
  have lenR : R.length=n+1 := by simp [R,n]
  have last : R.getD n []=C := by
    rw [List.getD_eq_getElem _ _ (by omega),List.getElem_append_right (show T.length≤n from le_rfl)]
    simp [n]
  have oldAt (k : ℕ) (hk : k<n) : R.getD k []=F.getD (r k) [] := by
    rw [List.getD_eq_getElem _ _ (by omega),List.getElem_append_left hk,←List.getD_eq_getElem _ _ hk]
    exact (data k hk).2.2.2
  have sameRest (A : ℕ→Bool) (u : Bool) (k : ℕ) (hk : k<F.length) (ik : k≠i) (jk : k≠j)
      (g : good A (F.getD k [])) : good (Function.update A x u) (F.getD k []) := by
    obtain ⟨p,hp,q,hq,hne⟩ := g
    exact ⟨p,hp,q,hq,by rwa [rest_update u (out k hk ik jk p hp),rest_update u (out k hk ik jk q hq)]⟩
  let pair (A : ℕ → Bool) :=
    resolve_local x a b (F.getD i []) (F.getD j []) ha hb
      (pivot_mem x a _ ha hpi hni) (pivot_mem x b _ hb hpj hnj) hneI hneJ A
  let oneI (A : ℕ → Bool) := fill_one A x a (F.getD i []) ha (pivot_mem x a _ ha hpi hni) hneI
  let oneJ (A : ℕ → Bool) := fill_one A x b (F.getD j []) hb (pivot_mem x b _ hb hpj hnj) hneJ
  have full (A : ℕ → Bool) (u : Bool) (h₁ : good (Function.update A x u) (F.getD i []))
      (h₂ : good (Function.update A x u) (F.getD j [])) (P : ℕ → Prop)
      (h : ∀ k<n, P (r k) → good A (R.getD k [])) (k : ℕ) (hk : k<F.length) (hP : P k) :
      good (Function.update A x u) (F.getD k []) := by
    by_cases e : k=i
    · simpa only [e] using h₁
    by_cases f : k=j
    · simpa only [f] using h₂
    obtain ⟨d,hd,he⟩ := back k hk e f
    have hd' := h d hd (he.symm ▸ hP)
    rw [oldAt d hd,he] at hd'
    exact sameRest A u k hk e f hd'
  constructor
  · constructor
    · rintro h ⟨A,hA⟩
      have gg := hA n (by omega)
      rw [last] at gg
      obtain ⟨u,ui,uj⟩ := (pair A).2 gg
      exact h ⟨Function.update A x u,fun k hk =>
        full A u ui uj (fun _ => True) (fun d hd _ => hA d (by omega)) k hk trivial⟩
    · rintro h ⟨A,hA⟩
      apply h
      refine ⟨A,fun k hk => ?_⟩
      by_cases e : k=n
      · subst k
        rw [last]
        exact (pair A).1 (hA i (by omega)) (hA j hj)
      · have hk' : k<n := by omega
        rw [oldAt k hk']
        exact hA _ (data k hk').1
  · constructor
    · intro h k hk
      by_cases e : k=n
      · subst k
        obtain ⟨A,hA⟩ := h i (by omega)
        refine ⟨A,fun d hd e => ?_⟩
        have hd' : d<n := by omega
        rw [oldAt d hd']
        exact hA _ (data d hd').1 (data d hd').2.1
      · have hk' : k<n := by omega
        obtain ⟨A,hA⟩ := h (r k) (data k hk').1
        refine ⟨A,fun d hd de => ?_⟩
        by_cases ed : d=n
        · subst d
          rw [last]
          exact (pair A).1 (hA i (by omega) (data k hk').2.1.symm) (hA j hj (data k hk').2.2.1.symm)
        · have hd' : d<n := by omega
          rw [oldAt d hd']
          exact hA _ (data d hd').1 (fun ne => de (ri ne))
    · intro h k hk
      by_cases ki : k=i
      · subst k
        obtain ⟨A,hA⟩ := h n (by omega)
        obtain ⟨u,hu⟩ := oneJ A
        refine ⟨Function.update A x u,fun d hd di => ?_⟩
        by_cases dj : d=j
        · simpa only [dj] using hu
        · obtain ⟨m,hm,he⟩ := back d hd di dj
          have hh := hA m (by omega) (by omega)
          rw [oldAt m hm,he] at hh
          exact sameRest A u d hd di dj hh
      · by_cases kj : k=j
        · subst k
          obtain ⟨A,hA⟩ := h n (by omega)
          obtain ⟨u,hu⟩ := oneI A
          refine ⟨Function.update A x u,fun d hd dj => ?_⟩
          by_cases di : d=i
          · simpa only [di] using hu
          · obtain ⟨m,hm,he⟩ := back d hd di dj
            have hh := hA m (by omega) (by omega)
            rw [oldAt m hm,he] at hh
            exact sameRest A u d hd di dj hh
        · obtain ⟨m,hm,he⟩ := back k hk ki kj
          obtain ⟨A,hA⟩ := h m (by omega)
          have Cok := hA n (by omega) (by omega)
          rw [last] at Cok
          obtain ⟨u,ui,uj⟩ := (pair A).2 Cok
          refine ⟨Function.update A x u,full A u ui uj (fun v => v≠k) ?_⟩
          exact fun d hd dne => hA d (by omega) (fun e => dne (e ▸ he))

private theorem bad_index (F : List (List ℕ)) : (¬∃ A : ℕ→Bool, ∀ c<F.length, atPos F A c) ↔ bad F := by
  simp only [bad,indexed]

private theorem min_index (F : List (List ℕ)) :
    (∀ c<F.length, ∃ A : ℕ→Bool, ∀ d<F.length, d≠c → atPos F A d) ↔ minl F := by
  simp only [minl,indexed]

end PEqualNP.Outside.L_lib_26106_aux

theorem PEqualNP.Outside.L_lib_26106 :
    ∀ (Cl : List (List ℕ)) (x i j a b : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let Ai : List ℕ := (Cl.getD i []).filter (fun l => l / 2 ≠ x)
  let Bj : List ℕ := (Cl.getD j []).filter (fun l => l / 2 ≠ x)
  let R : List (List ℕ) := ((Cl.eraseIdx j).eraseIdx i) ++
    [Ai ++ Bj.map (fun l => if a = b then 2 * (l / 2) + (1 - l % 2) else l)]
  i < j → j < Cl.length → a < 2 → b < 2 →
  (Cl.getD i []).count (2 * x + a) = 1 → (Cl.getD i []).count (2 * x + (1 - a)) = 0 →
  (Cl.getD j []).count (2 * x + b) = 1 → (Cl.getD j []).count (2 * x + (1 - b)) = 0 →
  Ai ≠ [] → Bj ≠ [] →
  (∀ c : ℕ, c < Cl.length → c ≠ i → c ≠ j → ∀ l : ℕ, l ∈ Cl.getD c [] → l / 2 ≠ x) →
  (((bad Cl) ↔ (bad R)) ∧ ((minl Cl) ↔ (minl R))) := by
  intro F x i j a b
  dsimp only
  intro hij hj ha hb hpi hni hpj hnj hneI hneJ out
  let R := ((F.eraseIdx j).eraseIdx i) ++
    [L_lib_26106_aux.tailOf x (F.getD i []) ++
      (L_lib_26106_aux.tailOf x (F.getD j [])).map (L_lib_26106_aux.changeSign a b)]
  have ⟨hbad,hmin⟩ := L_lib_26106_aux.surgery F x i j a b hij hj ha hb hpi hni hpj hnj hneI hneJ out
  exact ⟨(L_lib_26106_aux.bad_index F).trans (hbad.trans (L_lib_26106_aux.bad_index R).symm),
    (L_lib_26106_aux.min_index F).trans (hmin.trans (L_lib_26106_aux.min_index R).symm)⟩
