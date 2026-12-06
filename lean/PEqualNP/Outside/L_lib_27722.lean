import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27722_aux

def Cl0 : List (List ℕ) :=
  [[1, 3, 5], [7, 3, 8], [11, 12, 15], [16, 5, 18], [15, 20, 22], [25, 12, 1],
   [14, 4, 16], [21, 1, 27], [25, 12, 27], [21, 7, 19], [0, 14, 3], [15, 3, 6],
   [8, 29, 30], [13, 23, 4], [30, 33, 18], [35, 22, 37], [37, 34, 10], [34, 18, 17],
   [10, 24, 32], [31, 15, 36], [29, 3, 9], [24, 39, 6], [39, 30, 9]]

def naeL (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

def bad (F : List (List ℕ)) : Prop :=
  ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c

def minl (F : List (List ℕ)) : Prop :=
  ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d

def img (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def onto (Cp F : List (List ℕ)) (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []

def sq (F : List (List ℕ)) : Prop :=
  (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
  (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)

def fold (Cp F : List (List ℕ)) (f : ℕ → ℕ) : Prop :=
  sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f

def litVal (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l / 2) != (l % 2 == 1)

def bitA (m v : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 v)) 2) 1

def naeClB (A : ℕ → Bool) : List ℕ → Bool
  | [a, b, c] => (litVal A a != litVal A b) || (litVal A a != litVal A c)
  | _ => false

theorem naeClB_sound (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ)
    (h : naeClB A (F.getD c []) = true) : naeL F A c := by
  cases hcl : F.getD c [] with
  | nil => rw [hcl] at h; simp [naeClB] at h
  | cons a t1 =>
    cases t1 with
    | nil => rw [hcl] at h; simp [naeClB] at h
    | cons b t2 =>
      cases t2 with
      | nil => rw [hcl] at h; simp [naeClB] at h
      | cons d t3 =>
        cases t3 with
        | cons _ _ => rw [hcl] at h; simp [naeClB] at h
        | nil =>
          rw [hcl] at h
          simp only [naeClB, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
          unfold naeL
          rw [hcl]
          rcases h with hab | had
          · exact ⟨0, by simp, 1, by simp, hab⟩
          · exact ⟨0, by simp, 2, by simp, had⟩

theorem img_div_two (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by
  unfold img
  have hlt : (f (l / 2) % 2 + l % 2) % 2 < 2 := Nat.mod_lt _ (by omega)
  omega

theorem img_mod_two (f : ℕ → ℕ) (l : ℕ) : img f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by
  unfold img
  have hlt : (f (l / 2) % 2 + l % 2) % 2 < 2 := Nat.mod_lt _ (by omega)
  omega

theorem litVal_pullback (A : ℕ → Bool) (f : ℕ → ℕ) (l : ℕ) :
    litVal (fun v => A (f v / 2) != (f v % 2 == 1)) l = litVal A (img f l) := by
  unfold litVal
  rw [img_div_two, img_mod_two]
  have h1 : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
  have h2 : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    cases hA : A (f (l / 2) / 2) <;> simp [h1, h2, hA]

theorem getD_map_eq (L : List ℕ) (g : ℕ → ℕ) (p : ℕ) (hp : p < L.length) :
    (L.map g).getD p 0 = g (L.getD p 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getD_eq_getElem _ _ hp, List.getElem_map]

def satWithout (d : Fin 23) : ℕ :=
  match d.val with
  | 0 => 4711 | 1 => 4725 | 2 => 1210 | 3 => 803
  | 4 => 8443 | 5 => 9466 | 6 => 59 | 7 => 9467
  | 8 => 1275 | 9 => 67226 | 10 => 5734 | 11 => 5250
  | 12 => 21093 | 13 => 272635 | 14 => 66714 | 15 => 68251
  | 16 => 131387 | 17 => 315 | 18 => 1178 | 19 => 395579
  | 20 => 4709 | 21 => 5274 | 22 => 123493 | _ => 0

def varClauses (u : Fin 20) : List (Fin 23) :=
  match u.val with
  | 0 => [0, 5, 7, 10]
  | 1 => [0, 1, 10, 11, 20]
  | 2 => [0, 3, 6, 13]
  | 3 => [1, 9, 11, 21]
  | 4 => [1, 12, 20, 22]
  | 5 => [2, 16, 18]
  | 6 => [2, 5, 8, 13]
  | 7 => [2, 4, 6, 10, 11, 19]
  | 8 => [3, 6, 17]
  | 9 => [3, 9, 14, 17]
  | 10 => [4, 7, 9]
  | 11 => [4, 13, 15]
  | 12 => [5, 8, 18, 21]
  | 13 => [7, 8]
  | 14 => [12, 20]
  | 15 => [12, 14, 19, 22]
  | 16 => [14, 18]
  | 17 => [15, 16, 17]
  | 18 => [15, 16, 19]
  | 19 => [21, 22]
  | _ => []

def varEdgeWits (u : Fin 20) : List (Fin 23 × Fin 23 × ℕ) :=
  match u.val with
  | 0 => [(0, 5, 273150), (5, 7, 776964), (5, 10, 136450), (0, 10, 5734)]
  | 1 => [(0, 1, 4725), (0, 10, 273149), (1, 11, 770313), (10, 11, 207644), (0, 20, 4709), (1, 20, 801516)]
  | 2 => [(0, 3, 4963), (0, 6, 4707), (0, 13, 273147), (3, 6, 578657)]
  | 3 => [(1, 11, 529538), (9, 11, 67218), (11, 21, 647781), (1, 21, 754947)]
  | 4 => [(1, 12, 21093), (1, 20, 4709), (12, 22, 230659), (20, 22, 247043)]
  | 5 => [(2, 16, 330395), (2, 18, 1178), (16, 18, 131355)]
  | 6 => [(2, 5, 136451), (2, 8, 785156), (2, 13, 644612)]
  | 7 => [(2, 6, 1083), (2, 11, 387644), (4, 6, 8315), (2, 19, 395579), (6, 10, 207646), (10, 11, 387709)]
  | 8 => [(3, 6, 547), (3, 17, 199323), (6, 17, 207516)]
  | 9 => [(3, 14, 196891), (9, 14, 66714), (14, 17, 578916), (3, 17, 315)]
  | 10 => [(4, 7, 776964), (4, 9, 973157)]
  | 11 => [(4, 13, 709892), (4, 15, 972132)]
  | 12 => [(5, 21, 754947), (8, 21, 781060), (18, 21, 647781), (5, 18, 132355)]
  | 13 => []
  | 14 => []
  | 15 => [(12, 14, 196891), (12, 19, 395579), (12, 22, 791802), (14, 22, 817916)]
  | 16 => []
  | 17 => [(15, 17, 824675), (16, 17, 315)]
  | 18 => [(15, 16, 693603), (16, 19, 644804)]
  | 19 => []
  | _ => []

def hasVar (u : Fin 20) (d : Fin 23) : Bool :=
  (Cl0.getD d.val []).any fun l => l / 2 == u.val

def isEdge (u : Fin 20) (d1 d2 : Fin 23) : Bool :=
  (varEdgeWits u).any fun e => (e.1 == d1 && e.2.1 == d2) || (e.1 == d2 && e.2.1 == d1)

def chkSatWithout : Bool :=
  (List.finRange 23).all fun d0 =>
    (List.finRange 23).all fun d =>
      (d == d0) || naeClB (bitA (satWithout d0)) (Cl0.getD d.val [])

def chkCl0Props : Bool :=
  (Cl0.length == 23) &&
  (List.finRange 23).all (fun d =>
    let cl := Cl0.getD d.val []
    cl.length == 3 &&
    (cl.all fun l => l / 2 < 20) &&
    cl.getD 0 0 / 2 != cl.getD 1 0 / 2 &&
    cl.getD 0 0 / 2 != cl.getD 2 0 / 2 &&
    cl.getD 1 0 / 2 != cl.getD 2 0 / 2) &&
  (List.finRange 20).all (fun u =>
    varClauses u == (List.finRange 23).filter (fun d => hasVar u d) &&
    (varClauses u).length > 0)

def flipA (A : ℕ → Bool) (u : ℕ) (b : Bool) : ℕ → Bool :=
  fun x => if x == u then b else A x

def chkEdgeWits : Bool :=
  (List.finRange 20).all fun u =>
    (varEdgeWits u).all fun e =>
      let d1 := e.1
      let d2 := e.2.1
      let m := e.2.2
      let A0 := flipA (bitA m) u.val false
      let A1 := flipA (bitA m) u.val true
      hasVar u d1 && hasVar u d2 && (d1 != d2) &&
      naeClB A0 (Cl0.getD d1.val []) &&
      naeClB A1 (Cl0.getD d2.val []) &&
      (List.finRange 23).all fun d =>
        (d == d1) || (d == d2) || (naeClB A0 (Cl0.getD d.val []) && naeClB A1 (Cl0.getD d.val []))

set_option maxRecDepth 200000 in
theorem h_chkSatWithout : chkSatWithout = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem h_chkCl0Props : chkCl0Props = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem h_chkEdgeWits : chkEdgeWits = true := by decide +kernel

def stepL (u : Fin 20) (delta : Fin 23 → ℕ) (S : List (Fin 23)) : List (Fin 23) :=
  (varClauses u).filter fun d =>
    S.contains d || (delta d == 0 && S.any fun a => isEdge u a d)

def closedNbhdL (u : Fin 20) (S : List (Fin 23)) : List (Fin 23) :=
  (varClauses u).filter fun d => S.contains d || S.any fun a => isEdge u a d

def ubK (u : Fin 20) (delta : Fin 23 → ℕ) : ℕ :=
  let cs := varClauses u
  let tot := (cs.map fun d => 1 + delta d).sum
  let init := tot / 2 - 1
  cs.foldl (fun acc r =>
    if delta r == 0 then
      let nb := (closedNbhdL u (stepL u delta [r])).length
      Nat.min acc ((tot - nb) / 2)
    else acc) init

def ubKFast (u : Fin 20) (delta : Fin 23 → ℕ) : ℕ :=
  if (varClauses u).all fun d => delta d == 0 then 0 else ubK u delta

theorem h_ubK_zero : ((List.finRange 20).all fun u => ubK u (fun _ => 0) == 0) = true := by
  decide +kernel

theorem ubK_congr (u : Fin 20) (d1 d2 : Fin 23 → ℕ)
    (h : ∀ x ∈ varClauses u, d1 x = d2 x) : ubK u d1 = ubK u d2 := by
  unfold ubK
  have hmap : (varClauses u).map (fun d => 1 + d1 d) = (varClauses u).map (fun d => 1 + d2 d) :=
    List.map_congr_left fun x hx => by rw [h x hx]
  have hstep : ∀ r, stepL u d1 [r] = stepL u d2 [r] := fun r => by
    unfold stepL
    exact List.filter_congr fun x hx => by rw [h x hx]
  dsimp only
  rw [hmap]
  set tot := ((varClauses u).map fun d => 1 + d2 d).sum
  have hfold : ∀ (L : List (Fin 23)) (acc : ℕ), (∀ x ∈ L, x ∈ varClauses u) →
      L.foldl (fun a r => if d1 r == 0 then Nat.min a ((tot - (closedNbhdL u (stepL u d1 [r])).length) / 2) else a) acc =
      L.foldl (fun a r => if d2 r == 0 then Nat.min a ((tot - (closedNbhdL u (stepL u d2 [r])).length) / 2) else a) acc := by
    intro L
    induction L with
    | nil => intro acc _; rfl
    | cons r rest ih =>
      intro acc hL
      simp only [List.foldl_cons]
      rw [h r (hL r (List.mem_cons_self ..)), hstep r]
      exact ih _ fun x hx => hL x (List.mem_cons_of_mem r hx)
  exact hfold (varClauses u) (tot / 2 - 1) fun x hx => hx

theorem ubKFast_eq (u : Fin 20) (delta : Fin 23 → ℕ) : ubKFast u delta = ubK u delta := by
  unfold ubKFast
  split_ifs with hz
  · rw [List.all_eq_true] at hz
    have hcongr : ubK u delta = ubK u (fun _ => 0) :=
      ubK_congr u delta (fun _ => 0) fun x hx => beq_iff_eq.mp (hz x hx)
    have h0 := h_ubK_zero
    rw [List.all_eq_true] at h0
    have hu := beq_iff_eq.mp (h0 u (List.mem_finRange u))
    rw [hcongr, hu]
  · rfl

def sumUbKFast (delta : Fin 23 → ℕ) : ℕ :=
  ((List.finRange 20).map fun u => ubKFast u delta).sum

def chkE0 : Bool := sumUbKFast (fun _ => 0) < 3

def chkE1 : Bool :=
  (List.finRange 23).all fun c1 =>
    sumUbKFast (fun d => if d == c1 then 1 else 0) < 4

def chkE2 : Bool :=
  (List.finRange 23).all fun c1 =>
    (List.finRange 23).all fun c2 =>
      (c2.val < c1.val) ||
      sumUbKFast (fun d => (if d == c1 then 1 else 0) + (if d == c2 then 1 else 0)) < 5

set_option maxRecDepth 200000 in
theorem h_chkE0 : chkE0 = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem h_chkE1 : chkE1 = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem h_chkE2 : chkE2 = true := by decide +kernel

theorem cl0_len : Cl0.length = 23 := by
  have h := h_chkCl0Props
  unfold chkCl0Props at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

theorem cl0_clause_len (d : Fin 23) : (Cl0.getD d.val []).length = 3 := by
  have h := h_chkCl0Props
  unfold chkCl0Props at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact (h.1.2 d (List.mem_finRange d)).1.1.1.1

theorem cl0_var_lt (d : Fin 23) (p : ℕ) (hp : p < 3) : (Cl0.getD d.val []).getD p 0 / 2 < 20 := by
  have h := h_chkCl0Props
  unfold chkCl0Props at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hd := (h.1.2 d (List.mem_finRange d)).1.1.1.2
  have hlen := cl0_clause_len d
  have hmem : (Cl0.getD d.val []).getD p 0 ∈ Cl0.getD d.val [] := by
    rw [List.getD_eq_getElem (Cl0.getD d.val []) 0 (by omega)]
    exact List.getElem_mem (by omega)
  exact hd _ hmem

theorem cl0_vars_distinct (d : Fin 23) (p q : ℕ) (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) :
    (Cl0.getD d.val []).getD p 0 / 2 ≠ (Cl0.getD d.val []).getD q 0 / 2 := by
  have h := h_chkCl0Props
  unfold chkCl0Props at h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  have hd := h.1.2 d (List.mem_finRange d)
  have h01 := hd.1.1.2
  have h02 := hd.1.2
  have h12 := hd.2
  interval_cases p <;> interval_cases q <;> first | exact absurd rfl hpq | exact h01 | exact h02 | exact h12 | exact Ne.symm h01 | exact Ne.symm h02 | exact Ne.symm h12

theorem hasVar_iff (u : Fin 20) (d : Fin 23) :
    hasVar u d = true ↔ ∃ p < 3, (Cl0.getD d.val []).getD p 0 / 2 = u.val := by
  unfold hasVar
  rw [List.any_eq_true]
  have hlen := cl0_clause_len d
  constructor
  · rintro ⟨l, hl, hlu⟩
    simp only [beq_iff_eq] at hlu
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hl
    refine ⟨p, by omega, ?_⟩
    rw [List.getD_eq_getElem (Cl0.getD d.val []) 0 hp]
    exact hlu
  · rintro ⟨p, hp, hpu⟩
    refine ⟨(Cl0.getD d.val []).getD p 0, ?_, beq_iff_eq.mpr hpu⟩
    rw [List.getD_eq_getElem (Cl0.getD d.val []) 0 (by omega)]
    exact List.getElem_mem (by omega)

theorem varClauses_eq (u : Fin 20) :
    varClauses u = (List.finRange 23).filter fun d => hasVar u d := by
  have h := h_chkCl0Props
  unfold chkCl0Props at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact (h.2 u (List.mem_finRange u)).1

theorem mem_varClauses_iff (u : Fin 20) (d : Fin 23) :
    d ∈ varClauses u ↔ hasVar u d = true := by
  rw [varClauses_eq u, List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange d, h⟩⟩

theorem cl0_var_used (u : Fin 20) : ∃ d : Fin 23, hasVar u d = true := by
  have h := h_chkCl0Props
  unfold chkCl0Props at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hu := (h.2 u (List.mem_finRange u)).2
  cases hvc : varClauses u with
  | nil => rw [hvc] at hu; simp at hu
  | cons d rest =>
    have hmem : d ∈ varClauses u := by rw [hvc]; exact List.mem_cons_self ..
    exact ⟨d, (mem_varClauses_iff u d).mp hmem⟩

theorem varClauses_nodup (u : Fin 20) : (varClauses u).Nodup := by
  rw [varClauses_eq u]
  exact (List.nodup_finRange 23).filter _

theorem closedNbhdL_nodup (u : Fin 20) (S : List (Fin 23)) : (closedNbhdL u S).Nodup :=
  (varClauses_nodup u).filter _

theorem satWithout_ok (d0 d : Fin 23) (hne : d ≠ d0) :
    naeL Cl0 (bitA (satWithout d0)) d.val := by
  have h := h_chkSatWithout
  unfold chkSatWithout at h
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  have hd := h d0 (List.mem_finRange d0) d (List.mem_finRange d)
  rcases hd with rfl | hsat
  · exact absurd rfl hne
  · exact naeClB_sound Cl0 _ d.val hsat

theorem sum_eq_one_imp (g : Fin 23 → ℕ) (h : ∑ d : Fin 23, g d = 1) :
    ∃ c1 : Fin 23, ∀ d : Fin 23, g d = if d == c1 then 1 else 0 := by
  have hex : ∃ c1 : Fin 23, g c1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hz : ∑ d : Fin 23, g d = 0 := Finset.sum_eq_zero fun d _ => hall d
    omega
  obtain ⟨c1, hc1⟩ := hex
  refine ⟨c1, fun d => ?_⟩
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 23)) g (Finset.mem_univ c1)
  have hge : 1 ≤ g c1 := by omega
  have hrest : ∑ x ∈ Finset.univ.erase c1, g x = 0 := by omega
  have hgc1 : g c1 = 1 := by omega
  by_cases hd : d = c1
  · subst hd; simp [hgc1]
  · have hmem : d ∈ Finset.univ.erase c1 := Finset.mem_erase.mpr ⟨hd, Finset.mem_univ d⟩
    have hzd : g d = 0 := (Finset.sum_eq_zero_iff.mp hrest) d hmem
    simp [hd, hzd]

theorem sum_eq_two_imp (g : Fin 23 → ℕ) (h : ∑ d : Fin 23, g d = 2) :
    ∃ c1 c2 : Fin 23, c1.val ≤ c2.val ∧ ∀ d : Fin 23,
      g d = (if d == c1 then 1 else 0) + (if d == c2 then 1 else 0) := by
  have hex : ∃ c1 : Fin 23, 1 ≤ g c1 := by
    by_contra hall
    push Not at hall
    have hz : ∑ d : Fin 23, g d = 0 := Finset.sum_eq_zero fun d _ => by have := hall d; omega
    omega
  obtain ⟨c1, hc1⟩ := hex
  let g' : Fin 23 → ℕ := fun d => if d = c1 then g d - 1 else g d
  have hsum' : ∑ d : Fin 23, g' d = 1 := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 23)) g (Finset.mem_univ c1)
    have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin 23)) g' (Finset.mem_univ c1)
    have hcongr : ∑ x ∈ Finset.univ.erase c1, g' x = ∑ x ∈ Finset.univ.erase c1, g x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ c1 := (Finset.mem_erase.mp hx).1
      simp [g', hne]
    have hgc1' : g' c1 = g c1 - 1 := by simp [g']
    omega
  obtain ⟨c2, hc2⟩ := sum_eq_one_imp g' hsum'
  have hform : ∀ d : Fin 23, g d = (if d == c1 then 1 else 0) + (if d == c2 then 1 else 0) := by
    intro d
    have hd := hc2 d
    by_cases h1 : d = c1
    · subst h1
      simp only [g', ite_true] at hd
      by_cases h2 : d = c2
      · subst h2; simp at hd ⊢; omega
      · simp [h2] at hd ⊢; omega
    · simp only [g', h1, ite_false] at hd
      by_cases h2 : d = c2
      · subst h2; simp [h1] at hd ⊢; omega
      · simp [h1, h2] at hd ⊢; omega
  by_cases hle : c1.val ≤ c2.val
  · exact ⟨c1, c2, hle, hform⟩
  · exact ⟨c2, c1, by omega, fun d => by rw [hform d, Nat.add_comm]⟩

def hasVarCp (cl : List ℕ) (v : ℕ) : Bool :=
  (cl.getD 0 0 / 2 == v) || (cl.getD 1 0 / 2 == v) || (cl.getD 2 0 / 2 == v)

theorem hasVarCp_iff (cl : List ℕ) (v : ℕ) :
    hasVarCp cl v = true ↔ ∃ p < 3, cl.getD p 0 / 2 = v := by
  unfold hasVarCp
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ((h0 | h1) | h2)
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩
  · rintro ⟨p, hp, hpeq⟩
    interval_cases p
    · exact Or.inl (Or.inl hpeq)
    · exact Or.inl (Or.inr hpeq)
    · exact Or.inr hpeq

def occ (Cp : List (List ℕ)) (v : Fin Cp.length) : Finset (Fin Cp.length) :=
  Finset.univ.filter fun c : Fin Cp.length => hasVarCp (Cp.getD c.val []) v.val = true

theorem mem_occ_iff (Cp : List (List ℕ)) (v c : Fin Cp.length) :
    c ∈ occ Cp v ↔ ∃ p < 3, (Cp.getD c.val []).getD p 0 / 2 = v.val := by
  unfold occ
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, hasVarCp_iff]

theorem occ_ge2_aux (Cp : List (List ℕ)) (hsq : sq Cp) (hbad : bad Cp) (hminl : minl Cp)
    (hcp_len : ∀ c : Fin Cp.length, (Cp.getD c.val []).length = 3)
    (hcp_vars_distinct : ∀ (c : Fin Cp.length) (p q : ℕ), p < 3 → q < 3 → p ≠ q →
      (Cp.getD c.val []).getD p 0 / 2 ≠ (Cp.getD c.val []).getD q 0 / 2)
    (v : Fin Cp.length) : 2 ≤ (occ Cp v).card := by
  obtain ⟨c0, hc0, p0, hp0, hvp0⟩ := hsq.2 v.val v.isLt
  let cf0 : Fin Cp.length := ⟨c0, hc0⟩
  have hlen0 : (Cp.getD c0 []).length = 3 := hcp_len cf0
  have hp0_3 : p0 < 3 := by omega
  have hcf0_mem : cf0 ∈ occ Cp v := (mem_occ_iff Cp v cf0).mpr ⟨p0, hp0_3, hvp0⟩
  by_contra hlt
  have hcard1 : (occ Cp v).card = 1 := by
    have hpos : 1 ≤ (occ Cp v).card := Finset.card_pos.mpr ⟨cf0, hcf0_mem⟩
    omega
  have huniq : ∀ c : Fin Cp.length, c ∈ occ Cp v → c = cf0 := by
    intro c hc
    by_contra hne
    have hsub : ({c, cf0} : Finset (Fin Cp.length)) ⊆ occ Cp v := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hle
    omega
  obtain ⟨A, hA⟩ := hminl c0 hc0
  let p1 : ℕ := if p0 = 0 then 1 else 0
  have hp1_lt : p1 < 3 := by dsimp [p1]; split_ifs <;> omega
  have hp01_ne : p0 ≠ p1 := by dsimp [p1]; split_ifs <;> omega
  have hvar_ne : (Cp.getD c0 []).getD p1 0 / 2 ≠ v.val := by
    rw [← hvp0]
    exact Ne.symm (hcp_vars_distinct cf0 p0 p1 hp0_3 hp1_lt hp01_ne)
  let target : Bool := !(litVal A ((Cp.getD c0 []).getD p1 0))
  let bval : Bool := target != ((Cp.getD c0 []).getD p0 0 % 2 == 1)
  let A' : ℕ → Bool := fun x => if x = v.val then bval else A x
  apply hbad
  refine ⟨A', fun c hc => ?_⟩
  by_cases hcc0 : c = c0
  · rw [hcc0]
    refine ⟨p0, by omega, p1, by omega, ?_⟩
    change litVal A' ((Cp.getD c0 []).getD p0 0) ≠ litVal A' ((Cp.getD c0 []).getD p1 0)
    have h1 : litVal A' ((Cp.getD c0 []).getD p0 0) = target := by
      unfold litVal A'
      simp only [hvp0, ↓reduceIte]
      dsimp [bval]
      cases target <;> cases ((Cp.getD c0 []).getD p0 0 % 2 == 1) <;> rfl
    have h2 : litVal A' ((Cp.getD c0 []).getD p1 0) = litVal A ((Cp.getD c0 []).getD p1 0) := by
      unfold litVal A'
      simp only [hvar_ne, ↓reduceIte]
    rw [h1, h2]
    dsimp [target]
    cases litVal A ((Cp.getD c0 []).getD p1 0) <;> decide
  · obtain ⟨p, hp, q, hq, hdiff⟩ := hA c hc hcc0
    let cf : Fin Cp.length := ⟨c, hc⟩
    have hlen : (Cp.getD c []).length = 3 := hcp_len cf
    have hnotmem : cf ∉ occ Cp v := fun hm => hcc0 (congrArg Fin.val (huniq cf hm))
    have hp_ne : (Cp.getD c []).getD p 0 / 2 ≠ v.val := fun heq =>
      hnotmem ((mem_occ_iff Cp v cf).mpr ⟨p, by omega, heq⟩)
    have hq_ne : (Cp.getD c []).getD q 0 / 2 ≠ v.val := fun heq =>
      hnotmem ((mem_occ_iff Cp v cf).mpr ⟨q, by omega, heq⟩)
    refine ⟨p, hp, q, hq, ?_⟩
    change litVal A' ((Cp.getD c []).getD p 0) ≠ litVal A' ((Cp.getD c []).getD q 0)
    unfold litVal A'
    simp only [hp_ne, hq_ne, ↓reduceIte]
    exact hdiff

theorem forced_edge_aux (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (phi : Fin Cp.length → Fin 23) (psi : Fin Cp.length → Fin 20)
    (hsq : sq Cp) (hbad : bad Cp)
    (hphi : ∀ c : Fin Cp.length, (Cp.getD c.val []).map (img f) = Cl0.getD (phi c).val [])
    (hcp_len : ∀ c : Fin Cp.length, (Cp.getD c.val []).length = 3)
    (hcp_var_eq : ∀ (c : Fin Cp.length) (p : ℕ), p < 3 →
      f ((Cp.getD c.val []).getD p 0 / 2) / 2 = (Cl0.getD (phi c).val []).getD p 0 / 2)
    (hpsi_val : ∀ v : Fin Cp.length, (psi v).val = f v.val / 2)
    (hocc_disj : ∀ (u : Fin 20) (v1 v2 : Fin Cp.length), psi v1 = u → psi v2 = u → v1 ≠ v2 →
      Disjoint (occ Cp v1) (occ Cp v2))
    (hocc_exists : ∀ (u : Fin 20) (c : Fin Cp.length), hasVar u (phi c) = true →
      ∃ v : Fin Cp.length, psi v = u ∧ c ∈ occ Cp v)
    (u : Fin 20) (d1 d2 : Fin 23) (he : isEdge u d1 d2 = true) :
    ∃ v : Fin Cp.length, psi v = u ∧ (∃ c1 : Fin Cp.length, phi c1 = d1 ∧ c1 ∈ occ Cp v) ∧
      (∃ c2 : Fin Cp.length, phi c2 = d2 ∧ c2 ∈ occ Cp v) := by
  unfold isEdge at he
  rw [List.any_eq_true] at he
  obtain ⟨e, he_mem, he_match⟩ := he
  have hchk := h_chkEdgeWits
  unfold chkEdgeWits at hchk
  rw [List.all_eq_true] at hchk
  have hu_ok := hchk u (List.mem_finRange u)
  rw [List.all_eq_true] at hu_ok
  have he_ok := hu_ok e he_mem
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at he_match
  have hcore : ∀ (a b : Fin 23) (m : ℕ),
      (naeClB (flipA (bitA m) u.val false) (Cl0.getD a.val []) = true) →
      (naeClB (flipA (bitA m) u.val true) (Cl0.getD b.val []) = true) →
      (∀ d : Fin 23, d ≠ a → d ≠ b →
        naeClB (flipA (bitA m) u.val false) (Cl0.getD d.val []) = true ∧
        naeClB (flipA (bitA m) u.val true) (Cl0.getD d.val []) = true) →
      ∃ v : Fin Cp.length, psi v = u ∧ (∃ c1 : Fin Cp.length, phi c1 = a ∧ c1 ∈ occ Cp v) ∧
        (∃ c2 : Fin Cp.length, phi c2 = b ∧ c2 ∈ occ Cp v) := by
    intro a b m ha hb hoth
    by_contra hno
    classical
    let sim : Fin Cp.length → Bool := fun v =>
      if ∃ c1 : Fin Cp.length, phi c1 = a ∧ c1 ∈ occ Cp v then false else true
    let A' : ℕ → Bool := fun x =>
      if hx : x < Cp.length then
        if psi ⟨x, hx⟩ = u then sim ⟨x, hx⟩ != (f x % 2 == 1)
        else (bitA m (f x / 2)) != (f x % 2 == 1)
      else false
    apply hbad
    refine ⟨A', fun c hc => ?_⟩
    let cf : Fin Cp.length := ⟨c, hc⟩
    have hlen : (Cp.getD c []).length = 3 := hcp_len cf
    have hEval : ∀ (bv : Bool),
        (∀ p : ℕ, ∀ hp : p < 3, f ((Cp.getD c []).getD p 0 / 2) / 2 = u.val →
          sim ⟨(Cp.getD c []).getD p 0 / 2, hsq.1 c hc p (by omega)⟩ = bv) →
        naeClB (flipA (bitA m) u.val bv) (Cl0.getD (phi cf).val []) = true →
        naeL Cp A' c := by
      intro bv hsim hsat
      obtain ⟨p, hp, q, hq, hdiff⟩ := naeClB_sound Cl0 _ (phi cf).val hsat
      have hlen_d := cl0_clause_len (phi cf)
      refine ⟨p, by omega, q, by omega, ?_⟩
      have hlit : ∀ r < 3,
          litVal A' ((Cp.getD c []).getD r 0) =
          litVal (flipA (bitA m) u.val bv) ((Cl0.getD (phi cf).val []).getD r 0) := by
        intro r hr
        have hvr_lt : (Cp.getD c []).getD r 0 / 2 < Cp.length := hsq.1 c hc r (by omega)
        have h1 := getD_map_eq (Cp.getD c []) (img f) r (by omega)
        rw [hphi cf] at h1
        rw [h1, ← litVal_pullback (flipA (bitA m) u.val bv) f ((Cp.getD c []).getD r 0)]
        unfold litVal
        congr 1
        dsimp only [A']
        simp only [hvr_lt, ↓reduceDIte]
        by_cases hpu : psi ⟨(Cp.getD c []).getD r 0 / 2, hvr_lt⟩ = u
        · simp only [hpu, ↓reduceIte]
          have hfu : f ((Cp.getD c []).getD r 0 / 2) / 2 = u.val := by
            rw [← hpsi_val ⟨(Cp.getD c []).getD r 0 / 2, hvr_lt⟩, hpu]
          rw [hsim r hr hfu]
          unfold flipA
          simp only [hfu, beq_self_eq_true, ↓reduceIte]
        · simp only [hpu, ↓reduceIte]
          have hfu : f ((Cp.getD c []).getD r 0 / 2) / 2 ≠ u.val := fun heq =>
            hpu (Fin.ext (by rw [hpsi_val]; exact heq))
          unfold flipA
          simp only [beq_iff_eq, hfu, ↓reduceIte]
      change litVal A' ((Cp.getD c []).getD p 0) ≠ litVal A' ((Cp.getD c []).getD q 0)
      rw [hlit p (by omega), hlit q (by omega)]
      exact hdiff
    by_cases hca : phi cf = a
    · refine hEval false (fun p hp hfu => ?_) (hca.symm ▸ ha)
      have hvr_lt := hsq.1 c hc p (by omega)
      dsimp only [sim]
      have hex1 : ∃ c1 : Fin Cp.length, phi c1 = a ∧ c1 ∈ occ Cp ⟨(Cp.getD c []).getD p 0 / 2, hvr_lt⟩ :=
        ⟨cf, hca, (mem_occ_iff Cp _ cf).mpr ⟨p, hp, rfl⟩⟩
      simp only [hex1, ↓reduceIte]
    · by_cases hcb : phi cf = b
      · refine hEval true (fun p hp hfu => ?_) (hcb.symm ▸ hb)
        dsimp only [sim]
        split_ifs with hca1
        · exfalso
          exact hno ⟨_, Fin.ext (by rw [hpsi_val]; exact hfu), hca1, ⟨cf, hcb, (mem_occ_iff Cp _ cf).mpr ⟨p, hp, rfl⟩⟩⟩
        · rfl
      · by_cases hhas : hasVar u (phi cf) = true
        · obtain ⟨v0, hv0u, hcv0⟩ := hocc_exists u cf hhas
          refine hEval (sim v0) (fun p hp hfu => ?_) ?_
          · have hvr_lt := hsq.1 c hc p (by omega)
            let vf : Fin Cp.length := ⟨(Cp.getD c []).getD p 0 / 2, hvr_lt⟩
            have hv_eq : vf = v0 := by
              by_contra hne
              exact Finset.disjoint_left.mp (hocc_disj u vf v0 (Fin.ext (by rw [hpsi_val]; exact hfu)) hv0u hne)
                ((mem_occ_iff Cp vf cf).mpr ⟨p, hp, rfl⟩) hcv0
            exact congrArg sim hv_eq
          · cases sim v0
            · exact (hoth (phi cf) hca hcb).1
            · exact (hoth (phi cf) hca hcb).2
        · refine hEval false (fun p hp hfu => ?_) (hoth (phi cf) hca hcb).1
          exfalso
          have hpu : (Cl0.getD (phi cf).val []).getD p 0 / 2 = u.val := by
            rw [← hcp_var_eq cf p hp]; exact hfu
          have ht : hasVar u (phi cf) = true := (hasVar_iff u (phi cf)).mpr ⟨p, hp, hpu⟩
          exact hhas ht
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at he_ok
  have ha_ok := he_ok.1.1.2
  have hb_ok := he_ok.1.2
  have hoth_ok : ∀ d : Fin 23, d ≠ e.1 → d ≠ e.2.1 →
      naeClB (flipA (bitA e.2.2) u.val false) (Cl0.getD d.val []) = true ∧
      naeClB (flipA (bitA e.2.2) u.val true) (Cl0.getD d.val []) = true := by
    intro d h1 h2
    rcases he_ok.2 d (List.mem_finRange d) with (rfl | rfl) | hboth
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact hboth
  obtain ⟨v, hvu, hc1, hc2⟩ := hcore e.1 e.2.1 e.2.2 ha_ok hb_ok hoth_ok
  rcases he_match with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨v, hvu, hc1, hc2⟩
  · exact ⟨v, hvu, hc2, hc1⟩

theorem kv_le_ub_aux (Cp : List (List ℕ))
    (phi : Fin Cp.length → Fin 23) (psi : Fin Cp.length → Fin 20)
    (hphi_surj : Function.Surjective phi)
    (hocc_ge2 : ∀ v : Fin Cp.length, 2 ≤ (occ Cp v).card)
    (hocc_disj : ∀ (u : Fin 20) (v1 v2 : Fin Cp.length), psi v1 = u → psi v2 = u → v1 ≠ v2 →
      Disjoint (occ Cp v1) (occ Cp v2))
    (hocc_exists : ∀ (u : Fin 20) (c : Fin Cp.length), hasVar u (phi c) = true →
      ∃ v : Fin Cp.length, psi v = u ∧ c ∈ occ Cp v)
    (hsum_occ : ∀ u : Fin 20,
      ∑ v ∈ (Finset.univ.filter fun v : Fin Cp.length => psi v = u), (occ Cp v).card ≤
      ((varClauses u).map fun d => 1 + ((Finset.univ.filter fun c : Fin Cp.length => phi c = d).card - 1)).sum)
    (hforced_edge : ∀ (u : Fin 20) (d1 d2 : Fin 23), isEdge u d1 d2 = true →
      ∃ v : Fin Cp.length, psi v = u ∧ (∃ c1 : Fin Cp.length, phi c1 = d1 ∧ c1 ∈ occ Cp v) ∧
        (∃ c2 : Fin Cp.length, phi c2 = d2 ∧ c2 ∈ occ Cp v))
    (u : Fin 20) :
    (Finset.univ.filter fun v : Fin Cp.length => psi v = u).card - 1 ≤
      ubK u (fun d => (Finset.univ.filter fun c : Fin Cp.length => phi c = d).card - 1) := by
  let mult : Fin 23 → ℕ := fun d => (Finset.univ.filter fun c : Fin Cp.length => phi c = d).card
  let delta : Fin 23 → ℕ := fun d => mult d - 1
  let kv_u : ℕ := (Finset.univ.filter fun v : Fin Cp.length => psi v = u).card
  have hmult_pos : ∀ d : Fin 23, 1 ≤ mult d := by
    intro d
    obtain ⟨c, hc⟩ := hphi_surj d
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  have hdeg_sum : ∑ v ∈ (Finset.univ.filter fun v : Fin Cp.length => psi v = u), (occ Cp v).card ≤
      ((varClauses u).map fun d => 1 + delta d).sum := hsum_occ u
  set cs := varClauses u
  set tot := (cs.map fun d => 1 + delta d).sum
  have htriv : kv_u - 1 ≤ tot / 2 - 1 := by
    have h2k : 2 * kv_u ≤ tot := by
      calc 2 * kv_u = ∑ _v ∈ (Finset.univ.filter fun v : Fin Cp.length => psi v = u), 2 := by
            simp [kv_u, Nat.mul_comm]
        _ ≤ ∑ v ∈ (Finset.univ.filter fun v : Fin Cp.length => psi v = u), (occ Cp v).card :=
            Finset.sum_le_sum fun v _ => hocc_ge2 v
        _ ≤ tot := hdeg_sum
    omega
  have hcomp_bound : ∀ r ∈ cs, delta r = 0 →
      kv_u - 1 ≤ (tot - (closedNbhdL u (stepL u delta [r])).length) / 2 := by
    intro r hr hdel_r
    have hru : hasVar u r = true := (mem_varClauses_iff u r).mp hr
    obtain ⟨c0, hc0⟩ := hphi_surj r
    obtain ⟨vstar, hvstar_u, hc0_occ⟩ := hocc_exists u c0 (hc0.symm ▸ hru)
    have huniq_step : ∀ (a d : Fin 23), delta a = 0 →
        (∃ c : Fin Cp.length, phi c = a ∧ c ∈ occ Cp vstar) →
        isEdge u a d = true →
        ∃ c : Fin Cp.length, phi c = d ∧ c ∈ occ Cp vstar := by
      intro a d hdel_a ⟨ca, hca_phi, hca_occ⟩ hedge
      obtain ⟨v1, hv1_u, ⟨ca1, hca1_phi, hca1_occ⟩, ⟨cd1, hcd1_phi, hcd1_occ⟩⟩ :=
        hforced_edge u a d hedge
      have hma1 : mult a = 1 := by have := hmult_pos a; simp only [delta] at hdel_a; omega
      have hca_eq : ca1 = ca := by
        by_contra hne
        have hle := Finset.card_le_card (show ({ca1, ca} : Finset (Fin Cp.length)) ⊆
          Finset.univ.filter (fun c : Fin Cp.length => phi c = a) from by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca1_phi⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca_phi⟩)
        rw [Finset.card_pair hne] at hle
        change 2 ≤ mult a at hle
        omega
      have hv_eq : v1 = vstar := by
        by_contra hne
        rw [hca_eq] at hca1_occ
        exact Finset.disjoint_left.mp (hocc_disj u v1 vstar hv1_u hvstar_u hne) hca1_occ hca_occ
      rw [hv_eq] at hcd1_occ
      exact ⟨cd1, hcd1_phi, hcd1_occ⟩
    have hcomp_ok : ∀ d ∈ stepL u delta [r],
        hasVar u d = true ∧ delta d = 0 ∧ ∃ c : Fin Cp.length, phi c = d ∧ c ∈ occ Cp vstar := by
      intro d hd
      unfold stepL at hd
      obtain ⟨hd_vc, hd_cond⟩ := List.mem_filter.mp hd
      have hdu : hasVar u d = true := (mem_varClauses_iff u d).mp hd_vc
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
        beq_iff_eq, List.any_eq_true, List.mem_singleton] at hd_cond
      rcases hd_cond with rfl | ⟨hdel_d, a, rfl, hedge⟩
      · exact ⟨hru, hdel_r, c0, hc0, hc0_occ⟩
      · exact ⟨hdu, hdel_d, huniq_step a d hdel_r ⟨c0, hc0, hc0_occ⟩ hedge⟩
    have hnb_hit : ∀ d ∈ closedNbhdL u (stepL u delta [r]),
        ∃ c : Fin Cp.length, phi c = d ∧ c ∈ occ Cp vstar := by
      intro d hd
      unfold closedNbhdL at hd
      obtain ⟨_, hd_cond⟩ := List.mem_filter.mp hd
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true] at hd_cond
      rcases hd_cond with hdC | ⟨a, haC, hedge⟩
      · exact (hcomp_ok d hdC).2.2
      · obtain ⟨_, hdel_a, hca⟩ := hcomp_ok a haC
        exact huniq_step a d hdel_a hca hedge
    have hvstar_deg : (closedNbhdL u (stepL u delta [r])).length ≤ (occ Cp vstar).card := by
      have hsub : (closedNbhdL u (stepL u delta [r])).toFinset ⊆ (occ Cp vstar).image phi := by
        intro d hd
        obtain ⟨c, hcd, hcv⟩ := hnb_hit d (List.mem_toFinset.mp hd)
        exact Finset.mem_image.mpr ⟨c, hcv, hcd⟩
      calc (closedNbhdL u (stepL u delta [r])).length
          = (closedNbhdL u (stepL u delta [r])).toFinset.card :=
            (List.toFinset_card_of_nodup (closedNbhdL_nodup u _)).symm
        _ ≤ ((occ Cp vstar).image phi).card := Finset.card_le_card hsub
        _ ≤ (occ Cp vstar).card := Finset.card_image_le
    have hvstar_mem : vstar ∈ Finset.univ.filter (fun v : Fin Cp.length => psi v = u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ vstar, hvstar_u⟩
    have hsplit := Finset.add_sum_erase (Finset.univ.filter fun v : Fin Cp.length => psi v = u)
      (fun v => (occ Cp v).card) hvstar_mem
    have hrest : 2 * (kv_u - 1) ≤ ∑ v ∈ (Finset.univ.filter fun v : Fin Cp.length => psi v = u).erase vstar, (occ Cp v).card := by
      calc 2 * (kv_u - 1)
          = ∑ _v ∈ (Finset.univ.filter fun v : Fin Cp.length => psi v = u).erase vstar, 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hvstar_mem, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ v ∈ (Finset.univ.filter fun v : Fin Cp.length => psi v = u).erase vstar, (occ Cp v).card :=
            Finset.sum_le_sum fun v _ => hocc_ge2 v
    omega
  unfold ubK
  dsimp only
  have hfold : ∀ (L : List (Fin 23)) (acc : ℕ),
      (∀ r ∈ L, r ∈ cs) → kv_u - 1 ≤ acc →
      kv_u - 1 ≤ L.foldl (fun a r =>
        if delta r == 0 then Nat.min a ((tot - (closedNbhdL u (stepL u delta [r])).length) / 2)
        else a) acc := by
    intro L
    induction L with
    | nil => intro acc _ hacc; exact hacc
    | cons r rest ih =>
      intro acc hsub hacc
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hsub x (List.mem_cons_of_mem r hx))
      by_cases hd0 : delta r = 0
      · simp only [hd0, beq_self_eq_true, ↓reduceIte]
        exact Nat.le_min.mpr ⟨hacc, hcomp_bound r (hsub r (List.mem_cons_self ..)) hd0⟩
      · simp only [beq_iff_eq, hd0, ↓reduceIte]
        exact hacc
  exact hfold cs (tot / 2 - 1) (fun _ h => h) htriv

theorem proved (hex : ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl0 f ∧ Cp.length ≤ 25) : False := by
  obtain ⟨Cp, f, ⟨hsq, hbad, hminl, honto⟩, hle25⟩ := hex
  have hphi_ex : ∀ c : Fin Cp.length, ∃ d : Fin 23, (Cp.getD c.val []).map (img f) = Cl0.getD d.val [] := by
    intro c
    obtain ⟨d, hd, hmap⟩ := honto c.val c.isLt
    exact ⟨⟨d, by rw [← cl0_len]; exact hd⟩, hmap⟩
  choose phi hphi using hphi_ex
  have hcp_len : ∀ c : Fin Cp.length, (Cp.getD c.val []).length = 3 := by
    intro c
    have hm := congrArg List.length (hphi c)
    rw [List.length_map, cl0_clause_len] at hm
    exact hm
  have hphi_surj : Function.Surjective phi := by
    intro d0
    by_contra hno
    apply hbad
    let A0 := bitA (satWithout d0)
    let A' : ℕ → Bool := fun v => A0 (f v / 2) != (f v % 2 == 1)
    refine ⟨A', fun c hc => ?_⟩
    let cf : Fin Cp.length := ⟨c, hc⟩
    have hne : phi cf ≠ d0 := fun heq => hno ⟨cf, heq⟩
    obtain ⟨p, hp, q, hq, hdiff⟩ := satWithout_ok d0 (phi cf) hne
    have hlen_d := cl0_clause_len (phi cf)
    have hlen_c : (Cp.getD c []).length = 3 := hcp_len cf
    refine ⟨p, by omega, q, by omega, ?_⟩
    have hp_eq : litVal A' ((Cp.getD c []).getD p 0) = litVal A0 ((Cl0.getD (phi cf).val []).getD p 0) := by
      rw [litVal_pullback, ← getD_map_eq (Cp.getD c []) (img f) p (by omega), hphi cf]
    have hq_eq : litVal A' ((Cp.getD c []).getD q 0) = litVal A0 ((Cl0.getD (phi cf).val []).getD q 0) := by
      rw [litVal_pullback, ← getD_map_eq (Cp.getD c []) (img f) q (by omega), hphi cf]
    change litVal A' ((Cp.getD c []).getD p 0) ≠ litVal A' ((Cp.getD c []).getD q 0)
    rw [hp_eq, hq_eq]
    exact hdiff
  have hM_ge23 : 23 ≤ Cp.length := by
    have := Fintype.card_le_of_surjective phi hphi_surj
    simpa using this
  let mult : Fin 23 → ℕ := fun d => (Finset.univ.filter fun c : Fin Cp.length => phi c = d).card
  have hmult_pos : ∀ d : Fin 23, 1 ≤ mult d := by
    intro d
    obtain ⟨c, hc⟩ := hphi_surj d
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  let delta : Fin 23 → ℕ := fun d => mult d - 1
  have hsum_mult : ∑ d : Fin 23, mult d = Cp.length := by
    have h := Finset.card_eq_sum_card_fiberwise (f := phi) (s := Finset.univ) (t := Finset.univ)
      (fun c _ => Finset.mem_univ (phi c))
    simpa [mult] using h.symm
  have hsum_delta : ∑ d : Fin 23, delta d = Cp.length - 23 := by
    have hadd : ∑ d : Fin 23, (delta d + 1) = ∑ d : Fin 23, mult d := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have := hmult_pos d; simp only [delta]; omega
    rw [Finset.sum_add_distrib] at hadd
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hadd
    omega
  have hcp_var_eq : ∀ (c : Fin Cp.length) (p : ℕ), p < 3 →
      f ((Cp.getD c.val []).getD p 0 / 2) / 2 = (Cl0.getD (phi c).val []).getD p 0 / 2 := by
    intro c p hp
    have hlen := hcp_len c
    have h1 := getD_map_eq (Cp.getD c.val []) (img f) p (by omega)
    rw [hphi c] at h1
    rw [← img_div_two, ← h1]
  have hcp_vars_distinct : ∀ (c : Fin Cp.length) (p q : ℕ), p < 3 → q < 3 → p ≠ q →
      (Cp.getD c.val []).getD p 0 / 2 ≠ (Cp.getD c.val []).getD q 0 / 2 := by
    intro c p q hp hq hpq heq
    have h1 := hcp_var_eq c p hp
    have h2 := hcp_var_eq c q hq
    rw [heq] at h1
    exact cl0_vars_distinct (phi c) p q hp hq hpq (h1.symm.trans h2)
  have hf_lt20 : ∀ v : Fin Cp.length, f v.val / 2 < 20 := by
    intro v
    obtain ⟨c, hc, p, hp, hvp⟩ := hsq.2 v.val v.isLt
    let cf : Fin Cp.length := ⟨c, hc⟩
    have hlen : (Cp.getD c []).length = 3 := hcp_len cf
    have hp3 : p < 3 := by omega
    rw [← hvp, hcp_var_eq cf p hp3]
    exact cl0_var_lt (phi cf) p hp3
  let psi : Fin Cp.length → Fin 20 := fun v => ⟨f v.val / 2, hf_lt20 v⟩
  have hpsi_surj : Function.Surjective psi := by
    intro u
    obtain ⟨d, hd⟩ := cl0_var_used u
    obtain ⟨p, hp3, hpu⟩ := (hasVar_iff u d).mp hd
    obtain ⟨c, hcd⟩ := hphi_surj d
    have hlen := hcp_len c
    have hvlt : (Cp.getD c.val []).getD p 0 / 2 < Cp.length := hsq.1 c.val c.isLt p (by omega)
    refine ⟨⟨(Cp.getD c.val []).getD p 0 / 2, hvlt⟩, Fin.ext ?_⟩
    change f ((Cp.getD c.val []).getD p 0 / 2) / 2 = u.val
    rw [hcp_var_eq c p hp3, hcd, hpu]
  let kv : Fin 20 → ℕ := fun u => (Finset.univ.filter fun v : Fin Cp.length => psi v = u).card
  have hkv_pos : ∀ u : Fin 20, 1 ≤ kv u := by
    intro u
    obtain ⟨v, hv⟩ := hpsi_surj u
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hsum_kv : ∑ u : Fin 20, kv u = Cp.length := by
    have h := Finset.card_eq_sum_card_fiberwise (f := psi) (s := Finset.univ) (t := Finset.univ)
      (fun v _ => Finset.mem_univ (psi v))
    simpa [kv] using h.symm
  have hsum_kv_sub : ∑ u : Fin 20, (kv u - 1) = Cp.length - 20 := by
    have hadd : ∑ u : Fin 20, (kv u - 1 + 1) = ∑ u : Fin 20, kv u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have := hkv_pos u; omega
    rw [Finset.sum_add_distrib] at hadd
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hadd
    omega
  have hocc_ge2 : ∀ v : Fin Cp.length, 2 ≤ (occ Cp v).card :=
    occ_ge2_aux Cp hsq hbad hminl hcp_len hcp_vars_distinct
  have hocc_sub : ∀ (u : Fin 20) (v : Fin Cp.length), psi v = u →
      occ Cp v ⊆ Finset.univ.filter fun c : Fin Cp.length => hasVar u (phi c) = true := by
    intro u v hvu c hc
    obtain ⟨p, hp3, hvp⟩ := (mem_occ_iff Cp v c).mp hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, (hasVar_iff u (phi c)).mpr ⟨p, hp3, ?_⟩⟩
    rw [← hcp_var_eq c p hp3, hvp]
    exact congrArg Fin.val hvu
  have hocc_disj : ∀ (u : Fin 20) (v1 v2 : Fin Cp.length), psi v1 = u → psi v2 = u → v1 ≠ v2 →
      Disjoint (occ Cp v1) (occ Cp v2) := by
    intro u v1 v2 h1 h2 hne
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨p1, hp1, hv1⟩ := (mem_occ_iff Cp v1 c).mp hc1
    obtain ⟨p2, hp2, hv2⟩ := (mem_occ_iff Cp v2 c).mp hc2
    by_cases hp : p1 = p2
    · subst hp; exact hne (Fin.ext (hv1.symm.trans hv2))
    · have heq1 := hcp_var_eq c p1 hp1
      have heq2 := hcp_var_eq c p2 hp2
      rw [hv1] at heq1; rw [hv2] at heq2
      have hu1 : f v1.val / 2 = u.val := congrArg Fin.val h1
      have hu2 : f v2.val / 2 = u.val := congrArg Fin.val h2
      exact cl0_vars_distinct (phi c) p1 p2 hp1 hp2 hp (heq1.symm.trans (hu1.trans (hu2.symm.trans heq2)))
  have hocc_exists : ∀ (u : Fin 20) (c : Fin Cp.length), hasVar u (phi c) = true →
      ∃ v : Fin Cp.length, psi v = u ∧ c ∈ occ Cp v := by
    intro u c hc
    obtain ⟨p, hp3, hpu⟩ := (hasVar_iff u (phi c)).mp hc
    have hlen := hcp_len c
    have hvlt : (Cp.getD c.val []).getD p 0 / 2 < Cp.length := hsq.1 c.val c.isLt p (by omega)
    let v : Fin Cp.length := ⟨(Cp.getD c.val []).getD p 0 / 2, hvlt⟩
    refine ⟨v, Fin.ext ?_, (mem_occ_iff Cp v c).mpr ⟨p, hp3, rfl⟩⟩
    change f ((Cp.getD c.val []).getD p 0 / 2) / 2 = u.val
    rw [hcp_var_eq c p hp3, hpu]
  have htot_eq : ∀ u : Fin 20,
      (Finset.univ.filter fun c : Fin Cp.length => hasVar u (phi c) = true).card =
      ((varClauses u).map fun d => 1 + delta d).sum := by
    intro u
    have h1 : (Finset.univ.filter fun c : Fin Cp.length => hasVar u (phi c) = true).card =
        ∑ d ∈ (varClauses u).toFinset, mult d := by
      have hf : ∀ c ∈ (Finset.univ.filter fun c : Fin Cp.length => hasVar u (phi c) = true),
          phi c ∈ (varClauses u).toFinset := by
        intro c hc
        rw [List.mem_toFinset, mem_varClauses_iff]
        exact (Finset.mem_filter.mp hc).2
      rw [Finset.card_eq_sum_card_fiberwise hf]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdu : hasVar u d = true := (mem_varClauses_iff u d).mp (List.mem_toFinset.mp hd)
      dsimp only [mult]
      refine congrArg Finset.card ?_
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hdu, h⟩⟩
    rw [h1, List.sum_toFinset mult (varClauses_nodup u)]
    refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
    have := hmult_pos d; simp only [delta]; omega
  have hsum_occ : ∀ u : Fin 20,
      ∑ v ∈ (Finset.univ.filter fun v : Fin Cp.length => psi v = u), (occ Cp v).card ≤
      ((varClauses u).map fun d => 1 + delta d).sum := by
    intro u
    rw [← htot_eq u]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter fun v : Fin Cp.length => psi v = u) : Set (Fin Cp.length)) (occ Cp) := by
      intro v1 hv1 v2 hv2 hne
      exact hocc_disj u v1 v2 (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2 hne
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card ?_
    intro c hc
    obtain ⟨v, hv, hcv⟩ := Finset.mem_biUnion.mp hc
    exact hocc_sub u v (Finset.mem_filter.mp hv).2 hcv
  have hforced_edge := forced_edge_aux Cp f phi psi hsq hbad hphi hcp_len hcp_var_eq (fun _ => rfl) hocc_disj hocc_exists
  have hkv_le_ub : ∀ u : Fin 20, kv u - 1 ≤ ubK u delta :=
    kv_le_ub_aux Cp phi psi hphi_surj hocc_ge2 hocc_disj hocc_exists hsum_occ hforced_edge
  have hmain_le : Cp.length - 20 ≤ sumUbKFast delta := by
    rw [← hsum_kv_sub]
    unfold sumUbKFast
    have hsum_fin : ((List.finRange 20).map fun u => ubKFast u delta).sum = ∑ u : Fin 20, ubK u delta := by
      have hm : ((List.finRange 20).map fun u => ubKFast u delta) = (List.finRange 20).map fun u => ubK u delta :=
        List.map_congr_left fun u _ => ubKFast_eq u delta
      rw [hm, ← List.sum_toFinset _ (List.nodup_finRange 20)]
      have htf : (List.finRange 20).toFinset = Finset.univ := by ext u; simp
      rw [htf]
    rw [hsum_fin]
    exact Finset.sum_le_sum fun u _ => hkv_le_ub u
  have hcases : Cp.length - 23 = 0 ∨ Cp.length - 23 = 1 ∨ Cp.length - 23 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hdz : ∀ d : Fin 23, delta d = 0 := by
      rw [h0] at hsum_delta
      intro d
      exact (Finset.sum_eq_zero_iff.mp hsum_delta) d (Finset.mem_univ d)
    have heq : delta = fun _ => 0 := funext hdz
    rw [heq] at hmain_le
    have hlt : sumUbKFast (fun _ => 0) < 3 := by
      have h := h_chkE0; unfold chkE0 at h; exact of_decide_eq_true h
    omega
  · rw [h1] at hsum_delta
    obtain ⟨c1, hc1⟩ := sum_eq_one_imp delta hsum_delta
    have heq : delta = fun d => if d == c1 then 1 else 0 := funext hc1
    rw [heq] at hmain_le
    have hlt : sumUbKFast (fun d => if d == c1 then 1 else 0) < 4 := by
      have h := h_chkE1; unfold chkE1 at h
      rw [List.all_eq_true] at h
      exact of_decide_eq_true (h c1 (List.mem_finRange c1))
    omega
  · rw [h2] at hsum_delta
    obtain ⟨c1, c2, hle12, hc12⟩ := sum_eq_two_imp delta hsum_delta
    have heq : delta = fun d => (if d == c1 then 1 else 0) + (if d == c2 then 1 else 0) := funext hc12
    rw [heq] at hmain_le
    have hlt : sumUbKFast (fun d => (if d == c1 then 1 else 0) + (if d == c2 then 1 else 0)) < 5 := by
      have h := h_chkE2; unfold chkE2 at h
      rw [List.all_eq_true] at h
      have h' := h c1 (List.mem_finRange c1)
      rw [List.all_eq_true] at h'
      have h'' := h' c2 (List.mem_finRange c2)
      rw [Bool.or_eq_true] at h''
      rcases h'' with hbad12 | hok
      · exfalso; exact absurd (of_decide_eq_true hbad12) (Nat.not_lt.mpr hle12)
      · exact of_decide_eq_true hok
    omega

end PEqualNP.Outside.L_lib_27722_aux

theorem PEqualNP.Outside.L_lib_27722 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [7, 3, 8], [11, 12, 15], [16, 5, 18], [15, 20, 22], [25, 12, 1], [14, 4, 16], [21, 1, 27], [25, 12, 27], [21, 7, 19], [0, 14, 3], [15, 3, 6], [8, 29, 30], [13, 23, 4], [30, 33, 18], [35, 22, 37], [37, 34, 10], [34, 18, 17], [10, 24, 32], [31, 15, 36], [29, 3, 9], [24, 39, 6], [39, 30, 9]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 25) := by
  intro h
  exact PEqualNP.Outside.L_lib_27722_aux.proved (h _ rfl)
