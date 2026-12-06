import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PEqualNP.Outside.L_lib_26139

private def naeL (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

private def bad (F : List (List ℕ)) : Prop :=
  ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c

private def minl (F : List (List ℕ)) : Prop :=
  ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d

private def img (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private def onto (Cp F : List (List ℕ)) (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []

private def sq (F : List (List ℕ)) : Prop :=
  (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
  (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)

private def fold (Cp F : List (List ℕ)) (f : ℕ → ℕ) : Prop :=
  sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f

private def Cl₀ : List (List ℕ) :=
  [[1,3,4],[16,8,10],[13,14,8],[13,16,6],[10,21,23],[11,5,24],
   [27,18,11],[16,28,4],[29,18,7],[18,30,22],[28,21,3],[31,28,10],
   [19,15,21],[7,20,5],[14,10,32],[1,25,28],[32,8,26],[30,15,17]]

private def evalLit (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l / 2) != (l % 2 == 1)

private def varIn (F : List (List ℕ)) (c v : ℕ) : Bool :=
  (F.getD c []).any (fun l => l / 2 == v)

private def substVar (v nv : ℕ) (cl : List ℕ) : List ℕ :=
  cl.map (fun l => if l / 2 == v then 2 * nv + l % 2 else l)

private def bit (m k : ℕ) : Bool :=
  (m / 2 ^ k) % 2 == 1

private def naeClauseBool (A : ℕ → Bool) (cl : List ℕ) : Bool :=
  match cl with
  | [l0, l1, l2] =>
    let b0 := evalLit A l0
    let b1 := evalLit A l1
    let b2 := evalLit A l2
    (b0 != b1) || (b0 != b2)
  | _ => false

private def othersOf (v d0 : ℕ) : List ℕ :=
  (List.range 18).filter (fun d => d != d0 && varIn Cl₀ d v)

private def h1MasksFor (v d0 : ℕ) : List ℕ :=
  let k := (othersOf v d0).length
  (List.range (2 ^ k - 1)).filter (fun mask => 0 < mask && mask % 2 == 0)

private def minlWits : List ℕ :=
  [72740, 35312, 74568, 74504, 41960, 94978, 43424, 68648, 74496,
   44008, 72742, 98688, 67840, 99616, 100768, 90882, 35232, 67968]

private def h1WitsFor (v d0 : ℕ) : List ℕ :=
  match v, d0 with
  | 2, 0 => [199210, 251170, 94982]
  | 2, 5 => [203816, 234784, 203808]
  | 2, 7 => [160474, 230688, 234784]
  | 2, 13 => [226050, 199720, 203816]
  | 3, 3 => [72238]
  | 3, 8 => [230688]
  | 3, 13 => [205568]
  | 4, 1 => [74584]
  | 4, 2 => [166368]
  | 4, 16 => [230760]
  | 5, 1 => [226050, 43424, 43424, 229760, 229760, 229760, 229760, 100768, 100768, 100768, 100768, 172416, 172416, 173000, 173000]
  | 5, 4 => [228098, 43424, 43424, 231808, 231808, 231808, 231808, 100768, 100768, 100768, 100768, 174464, 174464, 166352, 166352]
  | 5, 5 => [41960, 43424, 41376, 229760, 231808, 229760, 231808, 100768, 98720, 100768, 98720, 172416, 174464, 164304, 166352]
  | 5, 6 => [41960, 226050, 41960, 229760, 231808, 229760, 231808, 100768, 98720, 100768, 98720, 164304, 166352, 164304, 166352]
  | 5, 11 => [200024, 258818, 200024, 197464, 200024, 197464, 200024, 140120, 134488, 140120, 134488, 131928, 134488, 131928, 134488]
  | 5, 14 => [41960, 226050, 41960, 43424, 41376, 43424, 41376, 172416, 174464, 172416, 174464, 164304, 166352, 164304, 166352]
  | 7, 2 => [100768, 67968, 67968]
  | 7, 12 => [99816, 9160, 74696]
  | 7, 14 => [198912, 67968, 74696]
  | 7, 17 => [231712, 100768, 99816]
  | 8, 1 => [199720, 2512, 230440]
  | 8, 3 => [142056, 67968, 164984]
  | 8, 7 => [120616, 251432, 185976]
  | 8, 17 => [74504, 199720, 166128]
  | 9, 6 => [121634, 207104, 205056]
  | 9, 8 => [44008, 42984, 44008]
  | 9, 9 => [76544, 198912, 42984]
  | 9, 12 => [186618, 44008, 43936]
  | 10, 4 => [198944, 68896, 202790]
  | 10, 10 => [198912, 99616, 42984]
  | 10, 12 => [71214, 120608, 120610]
  | 10, 13 => [72742, 63144, 42984]
  | 14, 7 => [203814, 229760, 88864, 90882, 90880, 90882, 90880]
  | 14, 8 => [203814, 229760, 88616, 115074, 115072, 83496, 84520]
  | 14, 10 => [54520, 230856, 89128, 90882, 116168, 83496, 85032]
  | 14, 11 => [205568, 234790, 55544, 90882, 50424, 90880, 18648]
  | 14, 15 => [203552, 203814, 55544, 87592, 89128, 88608, 89128]
  | 15, 9 => [199040]
  | 15, 11 => [142312]
  | 15, 17 => [99672]
  | _, _ => []

private def checkH1 (v d0 mask wit : ℕ) : Bool :=
  let A := bit wit
  let others := othersOf v d0
  naeClauseBool A (Cl₀.getD d0 []) &&
  naeClauseBool A (substVar v 17 (Cl₀.getD d0 [])) &&
  (List.range 18).all (fun d =>
    if varIn Cl₀ d v then true else naeClauseBool A (Cl₀.getD d [])) &&
  (List.range others.length).all (fun i =>
    let d := others.getD i 0
    if bit mask i then naeClauseBool A (substVar v 17 (Cl₀.getD d []))
    else naeClauseBool A (Cl₀.getD d []))

private lemma cl0_len : Cl₀.length = 18 := by decide

private lemma cl0_clause_len (c : ℕ) (hc : c < 18) : (Cl₀.getD c []).length = 3 := by
  revert c hc
  decide

private lemma cl0_vars_wf :
    ∀ c : ℕ, c < Cl₀.length →
      (((Cl₀.getD c []).length = 2 ∨ (Cl₀.getD c []).length = 3) ∧
       (∀ p : ℕ, p < (Cl₀.getD c []).length →
         ((Cl₀.getD c []).getD p 0 / 2 < 17 ∧
          (∀ q : ℕ, q < p → (Cl₀.getD c []).getD q 0 / 2 ≠ (Cl₀.getD c []).getD p 0 / 2)))) := by
  decide

private lemma cl0_var_occurs :
    ∀ v : ℕ, v < 17 →
      ∃ c : ℕ, c < Cl₀.length ∧ ∃ p : ℕ, p < (Cl₀.getD c []).length ∧
        (Cl₀.getD c []).getD p 0 / 2 = v := by
  decide

private lemma cl0_var_deg_ge_two :
    ∀ v : ℕ, v < 17 → ∀ d0 : ℕ, d0 < 18 →
      ∃ d1 : ℕ, d1 < 18 ∧ d1 ≠ d0 ∧ varIn Cl₀ d1 v = true := by
  decide

private lemma cl0_linear :
    ∀ d1 : Fin 18, ∀ d2 : Fin 18, d1 ≠ d2 →
      ((Cl₀.getD d1.val []).filter (fun l =>
        (Cl₀.getD d2.val []).any (fun l' => l / 2 == l' / 2))).length ≤ 1 := by
  decide

private lemma cl0_minl_check :
    ∀ c : Fin 18, ∀ d : Fin 18, d ≠ c →
      naeClauseBool (bit (minlWits.getD c.val 0)) (Cl₀.getD d.val []) = true := by
  decide

private lemma cl0_h1_check_pair :
    ∀ v : Fin 17, ∀ d0 : Fin 18,
      varIn Cl₀ d0.val v.val = true →
      2 ≤ (othersOf v.val d0.val).length →
      (h1MasksFor v.val d0.val).length = (h1WitsFor v.val d0.val).length ∧
      ((h1MasksFor v.val d0.val).zip (h1WitsFor v.val d0.val)).all
        (fun p => checkH1 v.val d0.val p.1 p.2) = true := by
  decide

private lemma getD_nat_eq (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, hi]

private lemma getD_list_eq (l : List (List ℕ)) (i : ℕ) (hi : i < l.length) :
    l.getD i [] = l[i] := by
  simp [List.getD, hi]

private lemma naeClauseBool_sound (A : ℕ → Bool) (cl : List ℕ)
    (h : naeClauseBool A cl = true) :
    ∃ p : ℕ, p < cl.length ∧ ∃ q : ℕ, q < cl.length ∧
      evalLit A (cl.getD p 0) ≠ evalLit A (cl.getD q 0) := by
  rcases cl with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
  · simp [naeClauseBool] at h
  · simp [naeClauseBool] at h
  · simp [naeClauseBool] at h
  · simp only [naeClauseBool, Bool.or_eq_true, bne_iff_ne] at h
    rcases h with h01 | h02
    · exact ⟨0, by simp, 1, by simp, h01⟩
    · exact ⟨0, by simp, 2, by simp, h02⟩
  · simp [naeClauseBool] at h

private lemma cl0_minl : minl Cl₀ := by
  intro c hc
  rw [cl0_len] at hc
  refine ⟨bit (minlWits.getD c 0), ?_⟩
  intro d hd hdc
  rw [cl0_len] at hd
  have hcheck := cl0_minl_check ⟨c, hc⟩ ⟨d, hd⟩ (by intro h; exact hdc (congrArg Fin.val h))
  exact naeClauseBool_sound _ _ hcheck

private lemma naeL_not (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ)
    (h : naeL F A c) : naeL F (fun v => !(A v)) c := by
  rcases h with ⟨p, hp, q, hq, hne⟩
  refine ⟨p, hp, q, hq, ?_⟩
  intro heq
  apply hne
  cases A ((F.getD c []).getD p 0 / 2) <;>
    cases A ((F.getD c []).getD q 0 / 2) <;>
    cases ((F.getD c []).getD p 0 % 2 == 1) <;>
    cases ((F.getD c []).getD q 0 % 2 == 1) <;>
    simp_all

private lemma cl0_clause_nae (A : ℕ → Bool) (h : ∀ c < 18, naeL Cl₀ A c)
    (c : ℕ) (hc : c < 18) :
    let cl := Cl₀.getD c []
    ¬ (evalLit A (cl.getD 0 0) = evalLit A (cl.getD 1 0) ∧
       evalLit A (cl.getD 1 0) = evalLit A (cl.getD 2 0)) := by
  intro cl ⟨h01, h12⟩
  rcases h c hc with ⟨p, hp, q, hq, hne⟩
  have hlen : cl.length = 3 := cl0_clause_len c hc
  change p < cl.length at hp
  change q < cl.length at hq
  rw [hlen] at hp hq
  have hpv : evalLit A (cl.getD p 0) = evalLit A (cl.getD 1 0) := by
    interval_cases p
    · exact h01
    · rfl
    · exact h12.symm
  have hqv : evalLit A (cl.getD q 0) = evalLit A (cl.getD 1 0) := by
    interval_cases q
    · exact h01
    · rfl
    · exact h12.symm
  exact hne (hpv.trans hqv.symm)

private lemma cl0_bad_aux (A : ℕ → Bool) (h : ∀ c < 18, naeL Cl₀ A c) (h3 : A 3 = false) :
    False := by
  have c0 := cl0_clause_nae A h 0 (by decide)
  have c1 := cl0_clause_nae A h 1 (by decide)
  have c2 := cl0_clause_nae A h 2 (by decide)
  have c3 := cl0_clause_nae A h 3 (by decide)
  have c4 := cl0_clause_nae A h 4 (by decide)
  have c5 := cl0_clause_nae A h 5 (by decide)
  have c6 := cl0_clause_nae A h 6 (by decide)
  have c7 := cl0_clause_nae A h 7 (by decide)
  have c8 := cl0_clause_nae A h 8 (by decide)
  have c9 := cl0_clause_nae A h 9 (by decide)
  have c10 := cl0_clause_nae A h 10 (by decide)
  have c11 := cl0_clause_nae A h 11 (by decide)
  have c12 := cl0_clause_nae A h 12 (by decide)
  have c13 := cl0_clause_nae A h 13 (by decide)
  have c14 := cl0_clause_nae A h 14 (by decide)
  have c15 := cl0_clause_nae A h 15 (by decide)
  have c16 := cl0_clause_nae A h 16 (by decide)
  have c17 := cl0_clause_nae A h 17 (by decide)
  dsimp only [Cl₀, evalLit, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17
  norm_num at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17
  cases h14 : A 14
  · have h9 : A 9 = false := by cases h9 : A 9 <;> simp_all
    cases h10 : A 10
    · have h7 : A 7 = true := by cases h7 : A 7 <;> simp_all
      cases h5 : A 5
      · have h15 : A 15 = false := by cases h15 : A 15 <;> simp_all
        have h8 : A 8 = false := by cases h8 : A 8 <;> simp_all
        have h4 : A 4 = true := by cases h4 : A 4 <;> simp_all
        have h6 : A 6 = true := by cases h6 : A 6 <;> simp_all
        simp_all
      · have h11 : A 11 = true := by cases h11 : A 11 <;> simp_all
        have h13 : A 13 = false := by cases h13 : A 13 <;> simp_all
        have h16 : A 16 = false := by cases h16 : A 16 <;> simp_all
        have h4 : A 4 = true := by cases h4 : A 4 <;> simp_all
        have h8 : A 8 = false := by cases h8 : A 8 <;> simp_all
        have h6 : A 6 = true := by cases h6 : A 6 <;> simp_all
        simp_all
    · have h1 : A 1 = false := by cases h1 : A 1 <;> simp_all
      have h2 : A 2 = true := by cases h2 : A 2 <;> simp_all
      have h0 : A 0 = true := by cases h0 : A 0 <;> simp_all
      have h12 : A 12 = false := by cases h12 : A 12 <;> simp_all
      have h5 : A 5 = false := by cases h5 : A 5 <;> simp_all
      have h15 : A 15 = false := by cases h15 : A 15 <;> simp_all
      have h11 : A 11 = false := by cases h11 : A 11 <;> simp_all
      simp_all
  · cases h2 : A 2
    · have h10 : A 10 = false := by cases h10 : A 10 <;> simp_all
      have h1 : A 1 = true := by cases h1 : A 1 <;> simp_all
      have h0 : A 0 = false := by cases h0 : A 0 <;> simp_all
      have h12 : A 12 = true := by cases h12 : A 12 <;> simp_all
      have h5 : A 5 = true := by cases h5 : A 5 <;> simp_all
      have h15 : A 15 = true := by cases h15 : A 15 <;> simp_all
      have h11 : A 11 = true := by cases h11 : A 11 <;> simp_all
      have h9 : A 9 = false := by cases h9 : A 9 <;> simp_all
      have h7 : A 7 = true := by cases h7 : A 7 <;> simp_all
      have h16 : A 16 = false := by cases h16 : A 16 <;> simp_all
      have h13 : A 13 = false := by cases h13 : A 13 <;> simp_all
      have h4 : A 4 = true := by cases h4 : A 4 <;> simp_all
      have h8 : A 8 = false := by cases h8 : A 8 <;> simp_all
      have h6 : A 6 = true := by cases h6 : A 6 <;> simp_all
      simp_all
    · have h8 : A 8 = false := by cases h8 : A 8 <;> simp_all
      have h6 : A 6 = false := by cases h6 : A 6 <;> simp_all
      cases h5 : A 5
      · have h4 : A 4 = true := by cases h4 : A 4 <;> simp_all
        have h7 : A 7 = false := by cases h7 : A 7 <;> simp_all
        have h16 : A 16 = true := by cases h16 : A 16 <;> simp_all
        have h13 : A 13 = false := by cases h13 : A 13 <;> simp_all
        have h15 : A 15 = false := by cases h15 : A 15 <;> simp_all
        have h9 : A 9 = false := by cases h9 : A 9 <;> simp_all
        have h11 : A 11 = true := by cases h11 : A 11 <;> simp_all
        have h10 : A 10 = true := by cases h10 : A 10 <;> simp_all
        simp_all
      · have h12 : A 12 = true := by cases h12 : A 12 <;> simp_all
        have h15 : A 15 = true := by cases h15 : A 15 <;> simp_all
        have h7 : A 7 = true := by cases h7 : A 7 <;> simp_all
        have h4 : A 4 = false := by cases h4 : A 4 <;> simp_all
        have h16 : A 16 = false := by cases h16 : A 16 <;> simp_all
        have h13 : A 13 = true := by cases h13 : A 13 <;> simp_all
        have h9 : A 9 = true := by cases h9 : A 9 <;> simp_all
        have h11 : A 11 = false := by cases h11 : A 11 <;> simp_all
        have h10 : A 10 = false := by cases h10 : A 10 <;> simp_all
        simp_all

private lemma cl0_bad : bad Cl₀ := by
  rintro ⟨A, hA⟩
  rw [cl0_len] at hA
  cases h3 : A 3
  · exact cl0_bad_aux A hA h3
  · exact cl0_bad_aux (fun v => !(A v)) (fun c hc => naeL_not Cl₀ A c (hA c hc)) (by simp [h3])

private def maskOf (side : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | d :: ds => (if side d then 1 else 0) + 2 * maskOf side ds

private lemma maskOf_lt (side : ℕ → Bool) (l : List ℕ) : maskOf side l < 2 ^ l.length := by
  induction l with
  | nil => simp [maskOf]
  | cons d ds ih =>
    simp only [maskOf, List.length_cons, pow_succ']
    cases side d <;> simp <;> omega

private lemma maskOf_pos_of_true (side : ℕ → Bool) (l : List ℕ)
    (h : ∃ d ∈ l, side d = true) : 0 < maskOf side l := by
  induction l with
  | nil => rcases h with ⟨_, hmem, _⟩; simp at hmem
  | cons d ds ih =>
    rcases h with ⟨x, hmem, hx⟩
    simp only [List.mem_cons] at hmem
    simp only [maskOf]
    rcases hmem with rfl | hmem
    · simp [hx]
    · have := ih ⟨x, hmem, hx⟩
      cases side d <;> simp <;> omega

private lemma maskOf_lt_pred_of_false (side : ℕ → Bool) (l : List ℕ)
    (h : ∃ d ∈ l, side d = false) : maskOf side l < 2 ^ l.length - 1 := by
  induction l with
  | nil => rcases h with ⟨_, hmem, _⟩; simp at hmem
  | cons d ds ih =>
    rcases h with ⟨x, hmem, hx⟩
    simp only [List.mem_cons] at hmem
    simp only [maskOf, List.length_cons, pow_succ']
    have hlt := maskOf_lt side ds
    have hpow : 1 ≤ 2 ^ ds.length := Nat.one_le_two_pow
    rcases hmem with rfl | hmem
    · simp [hx]; omega
    · have := ih ⟨x, hmem, hx⟩
      cases side d <;> simp <;> omega

private lemma maskOf_mod_two (side : ℕ → Bool) (l : List ℕ)
    (hne : l ≠ []) (h0 : side (l.getD 0 0) = false) :
    maskOf side l % 2 = 0 := by
  cases l with
  | nil => exact absurd rfl hne
  | cons d ds =>
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0
    simp [maskOf, h0]

private lemma bit_maskOf (side : ℕ → Bool) (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    bit (maskOf side l) i = side (l.getD i 0) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero =>
      simp only [bit, maskOf, pow_zero, Nat.div_one, List.getD, List.getElem?_cons_zero,
        Option.getD_some]
      cases side d <;> simp
    | succ j =>
      simp only [List.length_cons] at hi
      have hj : j < ds.length := by omega
      have hstep : bit (maskOf side (d :: ds)) (j + 1) = bit (maskOf side ds) j := by
        simp only [bit, maskOf, pow_succ', ← Nat.div_div_eq_div_mul]
        have hdiv : ((if side d then 1 else 0) + 2 * maskOf side ds) / 2 = maskOf side ds := by
          cases side d <;> (dsimp; omega)
        rw [hdiv]
      rw [hstep, ih j hj]
      simp [List.getD]

private lemma evalLit_swap (A : ℕ → Bool) (v : ℕ) (l : ℕ) (hl : l / 2 < 17) :
    let A' := fun u => if u = v then A 17 else if u = 17 then A v else A u
    evalLit A' l = evalLit A (if l / 2 == v then 2 * 17 + l % 2 else l) ∧
    evalLit A' (if l / 2 == v then 2 * 17 + l % 2 else l) = evalLit A l := by
  intro A'
  by_cases hv : l / 2 = v
  · have h1 : (2 * 17 + l % 2) / 2 = 17 := by omega
    have h2 : (2 * 17 + l % 2) % 2 = l % 2 := by omega
    have hv17 : v ≠ 17 := by omega
    constructor
    · simp only [evalLit, A', hv, beq_self_eq_true, ↓reduceIte, h1, h2]
    · simp only [evalLit, A', hv, beq_self_eq_true, ↓reduceIte, h1, h2, hv17.symm]
  · have hne17 : l / 2 ≠ 17 := by omega
    have hbeq : (l / 2 == v) = false := beq_false_of_ne hv
    constructor
    · simp only [evalLit, A', hv, hne17, hbeq, ↓reduceIte, Bool.false_eq_true]
    · simp only [evalLit, A', hv, hne17, hbeq, ↓reduceIte, Bool.false_eq_true]

private lemma naeClauseBool_swap (A : ℕ → Bool) (v d : ℕ) (hd : d < 18) :
    let A' := fun u => if u = v then A 17 else if u = 17 then A v else A u
    naeClauseBool A' (Cl₀.getD d []) = naeClauseBool A (substVar v 17 (Cl₀.getD d [])) ∧
    naeClauseBool A' (substVar v 17 (Cl₀.getD d [])) = naeClauseBool A (Cl₀.getD d []) := by
  intro A'
  have hlen : (Cl₀.getD d []).length = 3 := cl0_clause_len d hd
  have hwf := (cl0_vars_wf d (by rw [cl0_len]; exact hd)).2
  generalize hcl : Cl₀.getD d [] = cl at hlen hwf ⊢
  rcases cl with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have h0 : l0 / 2 < 17 := (hwf 0 (by simp)).1
    have h1 : l1 / 2 < 17 := (hwf 1 (by simp)).1
    have h2 : l2 / 2 < 17 := (hwf 2 (by simp)).1
    have e0 := evalLit_swap A v l0 h0
    have e1 := evalLit_swap A v l1 h1
    have e2 := evalLit_swap A v l2 h2
    simp only [substVar, List.map_cons, List.map_nil, naeClauseBool]
    exact ⟨by rw [e0.1, e1.1, e2.1], by rw [e0.2, e1.2, e2.2]⟩
  · simp at hlen

private lemma substVar_eq_self (v nv : ℕ) (cl : List ℕ)
    (hnot : cl.any (fun l => l / 2 == v) = false) :
    substVar v nv cl = cl := by
  induction cl with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hnot
    simp only [substVar, List.map_cons, hnot.1, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (l :: ·) (ih hnot.2)

private lemma h1_sat_aux (v d0 : ℕ) (hv : v < 17) (hd0 : d0 < 18)
    (hin : varIn Cl₀ d0 v = true) (side : ℕ → Bool)
    (hf : ∃ d1 ∈ othersOf v d0, side d1 = false)
    (ht : ∃ d2 ∈ othersOf v d0, side d2 = true)
    (hfirst : side ((othersOf v d0).getD 0 0) = false) :
    ∃ A : ℕ → Bool,
      naeClauseBool A (Cl₀.getD d0 []) = true ∧
      naeClauseBool A (substVar v 17 (Cl₀.getD d0 [])) = true ∧
      (∀ d < 18, varIn Cl₀ d v = false → naeClauseBool A (Cl₀.getD d []) = true) ∧
      (∀ d < 18, d ≠ d0 → varIn Cl₀ d v = true →
        naeClauseBool A (if side d then substVar v 17 (Cl₀.getD d []) else Cl₀.getD d []) = true) := by
  set others := othersOf v d0
  have hge2 : 2 ≤ others.length := by
    rcases hf with ⟨d1, hm1, hf1⟩
    rcases ht with ⟨d2, hm2, ht2⟩
    have hne : d1 ≠ d2 := by intro h; subst h; simp [hf1] at ht2
    have hpos : 0 < others.length := List.length_pos_of_mem hm1
    by_contra hlt
    have hlen1 : others.length = 1 := by omega
    rcases List.length_eq_one_iff.mp hlen1 with ⟨x, hx⟩
    rw [hx] at hm1 hm2
    simp at hm1 hm2
    exact hne (hm1.trans hm2.symm)
  set mask := maskOf side others
  have hpos : 0 < mask := maskOf_pos_of_true side others ht
  have hlt : mask < 2 ^ others.length - 1 := maskOf_lt_pred_of_false side others hf
  have hmod : mask % 2 = 0 :=
    maskOf_mod_two side others (by intro h; simp [h] at hge2) hfirst
  have hmem : mask ∈ h1MasksFor v d0 := by
    simp only [h1MasksFor, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    exact ⟨hlt, hpos, hmod⟩
  have ⟨hlen_eq, hall⟩ := cl0_h1_check_pair ⟨v, hv⟩ ⟨d0, hd0⟩ hin hge2
  rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hget⟩
  have hidx_zip : idx < ((h1MasksFor v d0).zip (h1WitsFor v d0)).length := by
    rw [List.length_zip, ← hlen_eq, min_self]; exact hidx
  have hmem_zip : ((h1MasksFor v d0).zip (h1WitsFor v d0))[idx]'hidx_zip ∈
      (h1MasksFor v d0).zip (h1WitsFor v d0) :=
    List.getElem_mem hidx_zip
  have hchk := List.all_eq_true.mp hall _ hmem_zip
  have hfst : (((h1MasksFor v d0).zip (h1WitsFor v d0))[idx]'hidx_zip).1 = mask := by
    rw [List.getElem_zip]; exact hget
  rw [hfst] at hchk
  set wit := (((h1MasksFor v d0).zip (h1WitsFor v d0))[idx]'hidx_zip).2
  refine ⟨bit wit, ?_, ?_, ?_, ?_⟩
  · simp only [checkH1, Bool.and_eq_true] at hchk
    exact hchk.1.1.1
  · simp only [checkH1, Bool.and_eq_true] at hchk
    exact hchk.1.1.2
  · intro d hd hnot
    simp only [checkH1, Bool.and_eq_true] at hchk
    have hall1 := List.all_eq_true.mp hchk.1.2 d (List.mem_range.mpr hd)
    simpa [hnot] using hall1
  · intro d hd hne hin_d
    simp only [checkH1, Bool.and_eq_true] at hchk
    have hd_mem : d ∈ others := by
      simp [others, othersOf, List.mem_filter, List.mem_range, hd, hne, hin_d]
    rcases List.mem_iff_getElem.mp hd_mem with ⟨i, hi, hget_i⟩
    have hall2 := List.all_eq_true.mp hchk.2 i (List.mem_range.mpr hi)
    have hgetD : others.getD i 0 = d := by
      rw [← hget_i]; exact getD_nat_eq others i hi
    have hbit : bit mask i = side d := by
      rw [← hgetD]; exact bit_maskOf side others i hi
    rw [hgetD, hbit] at hall2
    cases hsd : side d <;> simp_all

private lemma h1_sat (v d0 : ℕ) (hv : v < 17) (hd0 : d0 < 18)
    (hin : varIn Cl₀ d0 v = true) (side : ℕ → Bool)
    (hf : ∃ d1 ∈ othersOf v d0, side d1 = false)
    (ht : ∃ d2 ∈ othersOf v d0, side d2 = true) :
    ∃ A : ℕ → Bool,
      naeClauseBool A (Cl₀.getD d0 []) = true ∧
      naeClauseBool A (substVar v 17 (Cl₀.getD d0 [])) = true ∧
      (∀ d < 18, varIn Cl₀ d v = false → naeClauseBool A (Cl₀.getD d []) = true) ∧
      (∀ d < 18, d ≠ d0 → varIn Cl₀ d v = true →
        naeClauseBool A (if side d then substVar v 17 (Cl₀.getD d []) else Cl₀.getD d []) = true) := by
  cases h0 : side ((othersOf v d0).getD 0 0)
  · exact h1_sat_aux v d0 hv hd0 hin side hf ht h0
  · let side' : ℕ → Bool := fun d => !(side d)
    have hf' : ∃ d1 ∈ othersOf v d0, side' d1 = false := by
      rcases ht with ⟨d2, hm, h2⟩; exact ⟨d2, hm, by simp [side', h2]⟩
    have ht' : ∃ d2 ∈ othersOf v d0, side' d2 = true := by
      rcases hf with ⟨d1, hm, h1⟩; exact ⟨d1, hm, by simp [side', h1]⟩
    have h0' : side' ((othersOf v d0).getD 0 0) = false := by
      dsimp only [side']; rw [h0]; rfl
    rcases h1_sat_aux v d0 hv hd0 hin side' hf' ht' h0' with ⟨A, hA0, hA0s, hAout, hAin⟩
    let A' : ℕ → Bool := fun u => if u = v then A 17 else if u = 17 then A v else A u
    refine ⟨A', ?_, ?_, ?_, ?_⟩
    · rw [(naeClauseBool_swap A v d0 hd0).1]; exact hA0s
    · rw [(naeClauseBool_swap A v d0 hd0).2]; exact hA0
    · intro d hd hnot
      have hsub : substVar v 17 (Cl₀.getD d []) = Cl₀.getD d [] :=
        substVar_eq_self v 17 (Cl₀.getD d []) hnot
      rw [(naeClauseBool_swap A v d hd).1, hsub]
      exact hAout d hd hnot
    · intro d hd hne hin_d
      have hsw := naeClauseBool_swap A v d hd
      have hres := hAin d hd hne hin_d
      cases hsd : side d
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hsw.1]
        have hsd' : side' d = true := by simp [side', hsd]
        rw [hsd'] at hres
        simp only [↓reduceIte] at hres
        exact hres
      · simp only [↓reduceIte]
        rw [hsw.2]
        have hsd' : side' d = false := by simp [side', hsd]
        rw [hsd'] at hres
        simp only [Bool.false_eq_true, ↓reduceIte] at hres
        exact hres

private lemma varIn_iff (F : List (List ℕ)) (c v : ℕ) :
    varIn F c v = true ↔ ∃ p < (F.getD c []).length, (F.getD c []).getD p 0 / 2 = v := by
  simp only [varIn, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨l, hl, hlv⟩
    rcases List.mem_iff_getElem.mp hl with ⟨p, hp, rfl⟩
    exact ⟨p, hp, by rw [getD_nat_eq _ p hp]; exact hlv⟩
  · rintro ⟨p, hp, hpv⟩
    refine ⟨(F.getD c [])[p]'hp, List.getElem_mem hp, ?_⟩
    rw [← getD_nat_eq _ p hp]; exact hpv

private lemma normalize_fold (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hfold : fold Cp Cl₀ f) :
    ∃ (Cp' : List (List ℕ)) (φ : ℕ → ℕ),
      Cp'.length = Cp.length ∧
      sq Cp' ∧ bad Cp' ∧ minl Cp' ∧
      ∀ c < Cp'.length, ∃ d < 18,
        (Cp'.getD c []).map (fun l => 2 * φ (l / 2) + l % 2) = Cl₀.getD d [] := by
  rcases hfold with ⟨hsq, hbad, hminl, honto⟩
  let φ : ℕ → ℕ := fun u => f u / 2
  let s : ℕ → ℕ := fun u => f u % 2
  let flipLit : ℕ → ℕ := fun l => 2 * (l / 2) + (l % 2 + s (l / 2)) % 2
  let Cp' : List (List ℕ) := Cp.map (fun cl => cl.map flipLit)
  have hlen : Cp'.length = Cp.length := List.length_map _
  have hgetC : ∀ c < Cp.length, Cp'.getD c [] = (Cp.getD c []).map flipLit := by
    intro c hc
    have hc' : c < Cp'.length := by rw [hlen]; exact hc
    rw [getD_list_eq Cp' c hc', getD_list_eq Cp c hc]
    simp [Cp']
  have hgetL : ∀ c < Cp.length, ∀ p < (Cp.getD c []).length,
      (Cp'.getD c []).getD p 0 = flipLit ((Cp.getD c []).getD p 0) := by
    intro c hc p hp
    rw [hgetC c hc]
    have hp' : p < ((Cp.getD c []).map flipLit).length := by rw [List.length_map]; exact hp
    rw [getD_nat_eq _ p hp', getD_nat_eq _ p hp]
    simp
  have hflip_div : ∀ l, flipLit l / 2 = l / 2 := by intro l; dsimp [flipLit]; omega
  have hflip_mod : ∀ l, flipLit l % 2 = (l % 2 + s (l / 2)) % 2 := by
    intro l; dsimp [flipLit]; omega
  have hnae_iff : ∀ (A : ℕ → Bool) (c : ℕ), c < Cp.length →
      (naeL Cp' A c ↔ naeL Cp (fun u => A u != (s u == 1)) c) := by
    intro A c hc
    have hclen : (Cp'.getD c []).length = (Cp.getD c []).length := by
      rw [hgetC c hc, List.length_map]
    have hev : ∀ p < (Cp.getD c []).length,
        (A ((Cp'.getD c []).getD p 0 / 2) != ((Cp'.getD c []).getD p 0 % 2 == 1)) =
        ((A ((Cp.getD c []).getD p 0 / 2) != (s ((Cp.getD c []).getD p 0 / 2) == 1)) !=
          ((Cp.getD c []).getD p 0 % 2 == 1)) := by
      intro p hp
      rw [hgetL c hc p hp, hflip_div, hflip_mod]
      set l := (Cp.getD c []).getD p 0
      have hl2 : l % 2 = 0 ∨ l % 2 = 1 := by omega
      have hs2 : s (l / 2) = 0 ∨ s (l / 2) = 1 := by dsimp [s]; omega
      rcases hl2 with hlm | hlm <;> rcases hs2 with hsm | hsm <;>
        cases A (l / 2) <;> simp [hlm, hsm]
    constructor
    · rintro ⟨p, hp, q, hq, hne⟩
      rw [hclen] at hp hq
      exact ⟨p, hp, q, hq, by rw [← hev p hp, ← hev q hq]; exact hne⟩
    · rintro ⟨p, hp, q, hq, hne⟩
      exact ⟨p, by rw [hclen]; exact hp, q, by rw [hclen]; exact hq,
        by rw [hev p hp, hev q hq]; exact hne⟩
  refine ⟨Cp', φ, hlen, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro c hc p hp
      rw [hlen] at hc ⊢
      have hp' : p < (Cp.getD c []).length := by rwa [hgetC c hc, List.length_map] at hp
      rw [hgetL c hc p hp', hflip_div]
      exact hsq.1 c hc p hp'
    · intro v hv
      rw [hlen] at hv ⊢
      rcases hsq.2 v hv with ⟨c, hc, p, hp, hvp⟩
      refine ⟨c, hc, p, by rw [hgetC c hc, List.length_map]; exact hp, ?_⟩
      rw [hgetL c hc p hp, hflip_div]
      exact hvp
  · rintro ⟨A, hA⟩
    apply hbad
    refine ⟨fun u => A u != (s u == 1), fun c hc => ?_⟩
    exact (hnae_iff A c hc).mp (hA c (by rw [hlen]; exact hc))
  · intro c hc
    rw [hlen] at hc
    rcases hminl c hc with ⟨A, hA⟩
    refine ⟨fun u => A u != (s u == 1), fun d hd hdc => ?_⟩
    rw [hlen] at hd
    have hAA : (fun u => (A u != (s u == 1)) != (s u == 1)) = A := by
      funext u; cases A u <;> cases (s u == 1) <;> rfl
    have := (hnae_iff (fun u => A u != (s u == 1)) d hd).mpr
    rw [hAA] at this
    exact this (hA d hd hdc)
  · intro c hc
    rw [hlen] at hc
    rcases honto c hc with ⟨d, hd, hmap⟩
    rw [cl0_len] at hd
    refine ⟨d, hd, ?_⟩
    rw [hgetC c hc, List.map_map]
    convert hmap using 2
    funext l
    simp only [Function.comp_apply, img, φ, hflip_div, hflip_mod]
    dsimp [s]
    omega

private lemma subtree_growth_bound (F D : Finset ℕ) (S : ℕ → Finset ℕ)
    (hFne : F.Nonempty)
    (hsub : ∀ d ∈ D, S d ⊆ F)
    (hnocut : ∀ X ⊆ F, X.Nonempty → X ≠ F →
      ∃ d ∈ D, (S d ∩ X).Nonempty ∧ (S d \ X).Nonempty) :
    F.card - 1 ≤ ∑ d ∈ D, ((S d).card - 1) := by
  have step : ∀ k : ℕ, ∀ X E : Finset ℕ,
      X ⊆ F → E ⊆ D → X.Nonempty →
      (∀ d ∈ E, S d ⊆ X) →
      X.card - 1 ≤ ∑ d ∈ E, ((S d).card - 1) →
      F.card - X.card ≤ k →
      F.card - 1 ≤ ∑ d ∈ D, ((S d).card - 1) := by
    intro k
    induction k with
    | zero =>
      intro X E hXF hED _ _ hinv hle
      have hcard : F.card ≤ X.card := by omega
      have hEQ : X = F := Finset.eq_of_subset_of_card_le hXF hcard
      subst hEQ
      exact hinv.trans (Finset.sum_le_sum_of_subset hED)
    | succ k ih =>
      intro X E hXF hED hXne hSX hinv hle
      by_cases hEQ : X = F
      · subst hEQ
        exact hinv.trans (Finset.sum_le_sum_of_subset hED)
      · rcases hnocut X hXF hXne hEQ with ⟨d, hdD, hcap, hsdiff⟩
        have hdE : d ∉ E := by
          intro hmem
          rcases hsdiff with ⟨u, hu⟩
          simp only [Finset.mem_sdiff] at hu
          exact hu.2 (hSX d hmem hu.1)
        let X' := X ∪ S d
        let E' := insert d E
        have hX'F : X' ⊆ F := Finset.union_subset hXF (hsub d hdD)
        have hE'D : E' ⊆ D := Finset.insert_subset hdD hED
        have hX'ne : X'.Nonempty := hXne.mono Finset.subset_union_left
        have hSX' : ∀ d' ∈ E', S d' ⊆ X' := by
          intro d' hd'
          rcases Finset.mem_insert.mp hd' with rfl | hmem
          · exact Finset.subset_union_right
          · exact (hSX d' hmem).trans Finset.subset_union_left
        have hcardX' : X'.card = X.card + (S d \ X).card := by
          have hdisj : Disjoint X (S d \ X) := Finset.disjoint_sdiff
          have hun : X ∪ (S d \ X) = X' := Finset.union_sdiff_self_eq_union
          rw [← hun, Finset.card_union_of_disjoint hdisj]
        have hcardSd : (S d \ X).card + (S d ∩ X).card = (S d).card :=
          Finset.card_sdiff_add_card_inter (S d) X
        have hcap_pos : 1 ≤ (S d ∩ X).card := Finset.card_pos.mpr hcap
        have hsdiff_pos : 1 ≤ (S d \ X).card := Finset.card_pos.mpr hsdiff
        have hX_pos : 1 ≤ X.card := Finset.card_pos.mpr hXne
        have hinv' : X'.card - 1 ≤ ∑ d' ∈ E', ((S d').card - 1) := by
          rw [Finset.sum_insert hdE]
          omega
        have hle' : F.card - X'.card ≤ k := by omega
        exact ih X' E' hX'F hE'D hX'ne hSX' hinv' hle'
  rcases hFne with ⟨u0, hu0⟩
  exact step F.card {u0} ∅ (Finset.singleton_subset_iff.mpr hu0) (Finset.empty_subset D)
    (Finset.singleton_nonempty u0) (by simp) (by simp) (by omega)

private lemma three_copies_sat :
    ∀ p0 p1 p2 : Fin 3, ¬ (p0 = p1 ∧ p1 = p2) →
    ∀ a0 a1 a2 : Bool,
    ∃ x0 x1 x2 : Bool, ∀ j : Fin 3,
      let t0 := if j = p0 then a0 else x0
      let t1 := if j = p1 then a1 else x1
      let t2 := if j = p2 then a2 else x2
      t0 ≠ t1 ∨ t0 ≠ t2 := by
  decide

private lemma fin3_ne_pair (j p j1 j2 : Fin 3)
    (hjp : j ≠ p) (hj12 : j1 ≠ j2) (hj1p : j1 ≠ p) (hj2p : j2 ≠ p) :
    j = j1 ∨ j = j2 := by
  have hj := j.isLt
  have hp := p.isLt
  have h1 := j1.isLt
  have h2 := j2.isLt
  have hjp' : j.val ≠ p.val := fun h => hjp (Fin.ext h)
  have hj12' : j1.val ≠ j2.val := fun h => hj12 (Fin.ext h)
  have hj1p' : j1.val ≠ p.val := fun h => hj1p (Fin.ext h)
  have hj2p' : j2.val ≠ p.val := fun h => hj2p (Fin.ext h)
  have : j.val = j1.val ∨ j.val = j2.val := by omega
  rcases this with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private lemma fin3_exists_two_ne (p : Fin 3) :
    ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧ j1 ≠ p ∧ j2 ≠ p := by
  fin_cases p
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma no_norm_fold (Cp : List (List ℕ)) (φ : ℕ → ℕ)
    (hm_le : Cp.length ≤ 20)
    (hsq : sq Cp) (hbad : bad Cp) (hminl : minl Cp)
    (honto : ∀ c < Cp.length, ∃ d < 18,
      (Cp.getD c []).map (fun l => 2 * φ (l / 2) + l % 2) = Cl₀.getD d []) :
    False := by
  set m := Cp.length
  choose π hπ_lt hπ_map using honto
  have hcl_len : ∀ c < m, (Cp.getD c []).length = 3 := by
    intro c hc
    have hm := congrArg List.length (hπ_map c hc)
    rw [List.length_map, cl0_clause_len (π c hc) (hπ_lt c hc)] at hm
    exact hm
  have hlit_var : ∀ c (hc : c < m) p (_ : p < 3),
      φ ((Cp.getD c []).getD p 0 / 2) = (Cl₀.getD (π c hc) []).getD p 0 / 2 := by
    intro c hc p hp
    have hmap := hπ_map c hc
    have hp1 : p < (Cp.getD c []).length := by rw [hcl_len c hc]; exact hp
    have hp2 : p < ((Cp.getD c []).map (fun l => 2 * φ (l / 2) + l % 2)).length := by
      rw [List.length_map]; exact hp1
    have hget := congrArg (fun l => l.getD p 0) hmap
    rw [getD_nat_eq _ p hp2, List.getElem_map, ← getD_nat_eq _ p hp1] at hget
    have := congrArg (· / 2) hget
    omega
  have hlit_mod : ∀ c (hc : c < m) p (_ : p < 3),
      (Cp.getD c []).getD p 0 % 2 = (Cl₀.getD (π c hc) []).getD p 0 % 2 := by
    intro c hc p hp
    have hmap := hπ_map c hc
    have hp1 : p < (Cp.getD c []).length := by rw [hcl_len c hc]; exact hp
    have hp2 : p < ((Cp.getD c []).map (fun l => 2 * φ (l / 2) + l % 2)).length := by
      rw [List.length_map]; exact hp1
    have hget := congrArg (fun l => l.getD p 0) hmap
    rw [getD_nat_eq _ p hp2, List.getElem_map, ← getD_nat_eq _ p hp1] at hget
    have := congrArg (· % 2) hget
    omega
  have hvars_distinct : ∀ c (hc : c < m) p q (_ : p < 3) (_ : q < 3),
      p ≠ q → (Cp.getD c []).getD p 0 / 2 ≠ (Cp.getD c []).getD q 0 / 2 := by
    intro c hc p q hp hq hpq heq
    have hwf := (cl0_vars_wf (π c hc) (by rw [cl0_len]; exact hπ_lt c hc)).2
    have hclen := cl0_clause_len (π c hc) (hπ_lt c hc)
    have hφ := congrArg φ heq
    rw [hlit_var c hc p hp, hlit_var c hc q hq] at hφ
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact (hwf q (by rw [hclen]; exact hq)).2 p hlt hφ
    · exact (hwf p (by rw [hclen]; exact hp)).2 q hgt hφ.symm
  let πt : ℕ → ℕ := fun c => if hc : c < m then π c hc else 0
  have hπt_lt : ∀ c < m, πt c < 18 := by intro c hc; simp [πt, hc, hπ_lt c hc]
  have hπt_var : ∀ c < m, ∀ p < 3,
      φ ((Cp.getD c []).getD p 0 / 2) = (Cl₀.getD (πt c) []).getD p 0 / 2 := by
    intro c hc p hp; simp only [πt, hc, ↓reduceDIte]; exact hlit_var c hc p hp
  have hπt_mod : ∀ c < m, ∀ p < 3,
      (Cp.getD c []).getD p 0 % 2 = (Cl₀.getD (πt c) []).getD p 0 % 2 := by
    intro c hc p hp; simp only [πt, hc, ↓reduceDIte]; exact hlit_mod c hc p hp
  have hpull_φ : ∀ (A : ℕ → Bool) (c : ℕ), c < m →
      naeL Cl₀ A (πt c) → naeL Cp (fun u => A (φ u)) c := by
    intro A c hc ⟨p, hp, q, hq, hne⟩
    have hcl := cl0_clause_len (πt c) (hπt_lt c hc)
    rw [hcl] at hp hq
    refine ⟨p, by rw [hcl_len c hc]; exact hp, q, by rw [hcl_len c hc]; exact hq, ?_⟩
    dsimp only
    rw [hπt_var c hc p hp, hπt_mod c hc p hp, hπt_var c hc q hq, hπt_mod c hc q hq]
    exact hne
  have hπ_surj : ∀ d < 18, ∃ c < m, πt c = d := by
    intro d hd
    by_contra hno
    push_neg at hno
    rcases cl0_minl d (by rw [cl0_len]; exact hd) with ⟨A, hA⟩
    apply hbad
    refine ⟨fun u => A (φ u), fun c hc => ?_⟩
    apply hpull_φ A c hc
    exact hA (πt c) (by rw [cl0_len]; exact hπt_lt c hc) (hno c hc)
  have hno_dup : ∀ c1 < m, ∀ c2 < m, c1 ≠ c2 → Cp.getD c1 [] ≠ Cp.getD c2 [] := by
    intro c1 hc1 c2 hc2 hne heq
    rcases hminl c1 hc1 with ⟨A, hA⟩
    apply hbad
    refine ⟨A, fun d hd => ?_⟩
    by_cases hd1 : d = c1
    · subst d
      have h2 := hA c2 hc2 hne.symm
      unfold naeL at h2 ⊢
      rwa [heq]
    · exact hA d hd hd1
  have hdeg2 : ∀ u < m, ∃ c1 < m, ∃ c2 < m, c1 ≠ c2 ∧
      varIn Cp c1 u = true ∧ varIn Cp c2 u = true := by
    intro u hu
    rcases hsq.2 u hu with ⟨c1, hc1, p1, hp1, hup1⟩
    by_contra hno
    push_neg at hno
    have hnot_other : ∀ c < m, c ≠ c1 → ∀ p < 3, (Cp.getD c []).getD p 0 / 2 ≠ u := by
      intro c hc hne p hp heq
      have hin1 : varIn Cp c1 u = true := (varIn_iff Cp c1 u).mpr ⟨p1, hp1, hup1⟩
      have hin2 : varIn Cp c u = true :=
        (varIn_iff Cp c u).mpr ⟨p, by rw [hcl_len c hc]; exact hp, heq⟩
      have := hno c1 hc1 c hc hne.symm hin1
      simp [hin2] at this
    rcases hminl c1 hc1 with ⟨A, hA⟩
    rw [hcl_len c1 hc1] at hp1
    let q1 : ℕ := if p1 = 0 then 1 else 0
    have hq1 : q1 < 3 := by dsimp [q1]; split_ifs <;> omega
    have hpq1 : p1 ≠ q1 := by dsimp [q1]; split_ifs <;> omega
    let valq : Bool := evalLit A ((Cp.getD c1 []).getD q1 0)
    let A' : ℕ → Bool := fun w =>
      if w = u then (!valq != ((Cp.getD c1 []).getD p1 0 % 2 == 1)) else A w
    apply hbad
    refine ⟨A', fun d hd => ?_⟩
    by_cases hd1 : d = c1
    · subst d
      refine ⟨p1, by rw [hcl_len c1 hc1]; exact hp1, q1, by rw [hcl_len c1 hc1]; exact hq1, ?_⟩
      have huq : (Cp.getD c1 []).getD q1 0 / 2 ≠ u := by
        rw [← hup1]; exact hvars_distinct c1 hc1 q1 p1 hq1 hp1 hpq1.symm
      have hp_eval : (A' ((Cp.getD c1 []).getD p1 0 / 2) !=
          ((Cp.getD c1 []).getD p1 0 % 2 == 1)) = !valq := by
        dsimp only [A']
        rw [if_pos hup1]
        cases valq <;> cases ((Cp.getD c1 []).getD p1 0 % 2 == 1) <;> rfl
      have hq_eval : (A' ((Cp.getD c1 []).getD q1 0 / 2) !=
          ((Cp.getD c1 []).getD q1 0 % 2 == 1)) = valq := by
        dsimp only [A']
        rw [if_neg huq]; rfl
      rw [hp_eval, hq_eval]
      cases valq <;> decide
    · rcases hA d hd hd1 with ⟨p, hp, q, hq, hne⟩
      rw [hcl_len d hd] at hp hq
      have hpu : (Cp.getD d []).getD p 0 / 2 ≠ u := hnot_other d hd hd1 p hp
      have hqu : (Cp.getD d []).getD q 0 / 2 ≠ u := hnot_other d hd hd1 q hq
      refine ⟨p, by rw [hcl_len d hd]; exact hp, q, by rw [hcl_len d hd]; exact hq, ?_⟩
      dsimp only [A']
      rw [if_neg hpu, if_neg hqu]
      exact hne
  let M : ℕ → Finset ℕ := fun d => (Finset.range m).filter (fun c => πt c = d)
  let F : ℕ → Finset ℕ := fun v => (Finset.range m).filter (fun u => φ u = v)
  have hM_pos : ∀ d < 18, 1 ≤ (M d).card := by
    intro d hd
    rcases hπ_surj d hd with ⟨c, hc, hcd⟩
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hcd⟩⟩
  have hM_sum : ∑ d ∈ Finset.range 18, (M d).card = m := by
    have hmap : ∀ c ∈ Finset.range m, πt c ∈ Finset.range 18 := fun c hc =>
      Finset.mem_range.mpr (hπt_lt c (Finset.mem_range.mp hc))
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (Finset.range m) (Finset.range 18) πt
    have hflt : (Finset.range m).filter (fun c => πt c ∈ Finset.range 18) = Finset.range m :=
      Finset.filter_true_of_mem hmap
    rw [hflt, Finset.card_range] at hfib
    exact hfib
  have hm_ge : 18 ≤ m := by
    calc 18 = ∑ _d ∈ Finset.range 18, 1 := by simp
      _ ≤ ∑ d ∈ Finset.range 18, (M d).card :=
          Finset.sum_le_sum (fun d hd => hM_pos d (Finset.mem_range.mp hd))
      _ = m := hM_sum
  have hM_excess : ∑ d ∈ Finset.range 18, ((M d).card - 1) = m - 18 := by
    have h1 : ∑ d ∈ Finset.range 18, ((M d).card - 1 + 1) =
        (∑ d ∈ Finset.range 18, ((M d).card - 1)) + 18 := by
      rw [Finset.sum_add_distrib]; simp
    have h2 : ∑ d ∈ Finset.range 18, ((M d).card - 1 + 1) = m := by
      rw [← hM_sum]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have := hM_pos d (Finset.mem_range.mp hd)
      omega
    omega
  have hφ_lt : ∀ u < m, φ u < 17 := by
    intro u hu
    rcases hsq.2 u hu with ⟨c, hc, p, hp, hup⟩
    rw [hcl_len c hc] at hp
    rw [← hup, hπt_var c hc p hp]
    exact ((cl0_vars_wf (πt c) (by rw [cl0_len]; exact hπt_lt c hc)).2 p
      (by rw [cl0_clause_len (πt c) (hπt_lt c hc)]; exact hp)).1
  have hF_pos : ∀ v < 17, 1 ≤ (F v).card := by
    intro v hv
    rcases cl0_var_occurs v hv with ⟨d, hd, p, hp, hdp⟩
    rw [cl0_len] at hd
    rw [cl0_clause_len d hd] at hp
    rcases hπ_surj d hd with ⟨c, hc, hcd⟩
    let u := (Cp.getD c []).getD p 0 / 2
    have hu : u < m := hsq.1 c hc p (by rw [hcl_len c hc]; exact hp)
    have hφu : φ u = v := by
      rw [hπt_var c hc p hp, hcd]; exact hdp
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hφu⟩⟩
  have hF_sum : ∑ v ∈ Finset.range 17, (F v).card = m := by
    have hmap : ∀ u ∈ Finset.range m, φ u ∈ Finset.range 17 := fun u hu =>
      Finset.mem_range.mpr (hφ_lt u (Finset.mem_range.mp hu))
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (Finset.range m) (Finset.range 17) φ
    have hflt : (Finset.range m).filter (fun u => φ u ∈ Finset.range 17) = Finset.range m :=
      Finset.filter_true_of_mem hmap
    rw [hflt, Finset.card_range] at hfib
    exact hfib
  have hF_excess : ∑ v ∈ Finset.range 17, ((F v).card - 1) = m - 17 := by
    have h1 : ∑ v ∈ Finset.range 17, ((F v).card - 1 + 1) =
        (∑ v ∈ Finset.range 17, ((F v).card - 1)) + 17 := by
      rw [Finset.sum_add_distrib]; simp
    have h2 : ∑ v ∈ Finset.range 17, ((F v).card - 1 + 1) = m := by
      rw [← hF_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have := hF_pos v (Finset.mem_range.mp hv)
      omega
    omega
  have hvar_in_Cp : ∀ c < m, ∀ v < 17, varIn Cl₀ (πt c) v = true →
      ∃ p < 3, (Cl₀.getD (πt c) []).getD p 0 / 2 = v ∧
        φ ((Cp.getD c []).getD p 0 / 2) = v ∧
        (Cp.getD c []).getD p 0 / 2 < m ∧
        ∀ q < 3, φ ((Cp.getD c []).getD q 0 / 2) = v → q = p := by
    intro c hc v _ hin
    rcases (varIn_iff Cl₀ (πt c) v).mp hin with ⟨p, hp, hpv⟩
    rw [cl0_clause_len (πt c) (hπt_lt c hc)] at hp
    refine ⟨p, hp, hpv, ?_, hsq.1 c hc p (by rw [hcl_len c hc]; exact hp), ?_⟩
    · rw [hπt_var c hc p hp]; exact hpv
    · intro q hq hqv
      by_contra hne
      have hwf := (cl0_vars_wf (πt c) (by rw [cl0_len]; exact hπt_lt c hc)).2
      have hcl := cl0_clause_len (πt c) (hπt_lt c hc)
      rw [hπt_var c hc q hq] at hqv
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hwf p (by rw [hcl]; exact hp)).2 q hlt (hqv.trans hpv.symm)
      · exact (hwf q (by rw [hcl]; exact hq)).2 p hgt (hpv.trans hqv.symm)
  have hcollapse : ∀ (v : ℕ) (U : ℕ → Bool) (A : ℕ → Bool) (c : ℕ), c < m →
      let gU : ℕ → ℕ := fun u => if φ u = v then (if U u then 17 else v) else φ u
      (varIn Cl₀ (πt c) v = false → naeClauseBool A (Cl₀.getD (πt c) []) = true →
        naeL Cp (fun u => A (gU u)) c) ∧
      (∀ p < 3, (Cl₀.getD (πt c) []).getD p 0 / 2 = v →
        naeClauseBool A (if U ((Cp.getD c []).getD p 0 / 2)
          then substVar v 17 (Cl₀.getD (πt c) []) else Cl₀.getD (πt c) []) = true →
        naeL Cp (fun u => A (gU u)) c) := by
    intro v U A c hc gU
    have hcl_c := hcl_len c hc
    have hcl_d := cl0_clause_len (πt c) (hπt_lt c hc)
    constructor
    · intro hnot hnae
      rcases naeClauseBool_sound A (Cl₀.getD (πt c) []) hnae with ⟨p, hp, q, hq, hne⟩
      rw [hcl_d] at hp hq
      have hnv : ∀ r < 3, φ ((Cp.getD c []).getD r 0 / 2) ≠ v := by
        intro r hr heq
        rw [hπt_var c hc r hr] at heq
        have : varIn Cl₀ (πt c) v = true :=
          (varIn_iff Cl₀ (πt c) v).mpr ⟨r, by rw [hcl_d]; exact hr, heq⟩
        simp [hnot] at this
      refine ⟨p, by rw [hcl_c]; exact hp, q, by rw [hcl_c]; exact hq, ?_⟩
      dsimp only [gU]
      rw [if_neg (hnv p hp), if_neg (hnv q hq), hπt_var c hc p hp, hπt_var c hc q hq,
        hπt_mod c hc p hp, hπt_mod c hc q hq]
      exact hne
    · intro p hp hpv hnae
      have hsub_len : (substVar v 17 (Cl₀.getD (πt c) [])).length = 3 := by
        rw [substVar, List.length_map, hcl_d]
      have heval_r : ∀ r < 3,
          (A (gU ((Cp.getD c []).getD r 0 / 2)) != ((Cp.getD c []).getD r 0 % 2 == 1)) =
          evalLit A ((if U ((Cp.getD c []).getD p 0 / 2)
            then substVar v 17 (Cl₀.getD (πt c) []) else Cl₀.getD (πt c) []).getD r 0) := by
        intro r hr
        have hr_d : r < (Cl₀.getD (πt c) []).length := by rw [hcl_d]; exact hr
        by_cases hrp : r = p
        · subst r
          have hφp : φ ((Cp.getD c []).getD p 0 / 2) = v := by
            rw [hπt_var c hc p hp]; exact hpv
          cases hUp : U ((Cp.getD c []).getD p 0 / 2)
          · dsimp only [gU, evalLit]
            rw [if_pos hφp, hUp, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
              hpv, hπt_mod c hc p hp]
          · dsimp only [gU, evalLit]
            rw [if_pos hφp, hUp, if_pos rfl, if_pos rfl]
            rw [getD_nat_eq (substVar v 17 (Cl₀.getD (πt c) [])) p (by rw [hsub_len]; exact hp)]
            simp only [substVar, List.getElem_map, ← getD_nat_eq (Cl₀.getD (πt c) []) p hr_d,
              hpv, beq_self_eq_true, ↓reduceIte]
            have h1 : (2 * 17 + (Cl₀.getD (πt c) []).getD p 0 % 2) / 2 = 17 := by omega
            have h2 : (2 * 17 + (Cl₀.getD (πt c) []).getD p 0 % 2) % 2 =
                (Cl₀.getD (πt c) []).getD p 0 % 2 := by omega
            rw [h1, h2, hπt_mod c hc p hp]
        · have hrv : (Cl₀.getD (πt c) []).getD r 0 / 2 ≠ v := by
            intro heq
            have hwf := (cl0_vars_wf (πt c) (by rw [cl0_len]; exact hπt_lt c hc)).2
            rcases lt_or_gt_of_ne hrp with hlt | hgt
            · exact (hwf p (by rw [hcl_d]; exact hp)).2 r hlt (heq.trans hpv.symm)
            · exact (hwf r hr_d).2 p hgt (hpv.trans heq.symm)
          have hφr : φ ((Cp.getD c []).getD r 0 / 2) ≠ v := by
            rw [hπt_var c hc r hr]; exact hrv
          cases hUp : U ((Cp.getD c []).getD p 0 / 2)
          · dsimp only [gU, evalLit]
            rw [if_neg hφr, if_neg Bool.false_ne_true, hπt_var c hc r hr, hπt_mod c hc r hr]
          · dsimp only [gU, evalLit]
            rw [if_neg hφr, if_pos rfl]
            rw [getD_nat_eq (substVar v 17 (Cl₀.getD (πt c) [])) r (by rw [hsub_len]; exact hr)]
            simp only [substVar, List.getElem_map, ← getD_nat_eq (Cl₀.getD (πt c) []) r hr_d,
              beq_false_of_ne hrv, Bool.false_eq_true, ↓reduceIte,
              hπt_var c hc r hr, hπt_mod c hc r hr]
      rcases naeClauseBool_sound A _ hnae with ⟨r1, hr1, r2, hr2, hne⟩
      have hlen_if : (if U ((Cp.getD c []).getD p 0 / 2)
          then substVar v 17 (Cl₀.getD (πt c) []) else Cl₀.getD (πt c) []).length = 3 := by
        split_ifs
        · exact hsub_len
        · exact hcl_d
      rw [hlen_if] at hr1 hr2
      refine ⟨r1, by rw [hcl_c]; exact hr1, r2, by rw [hcl_c]; exact hr2, ?_⟩
      dsimp only
      rw [heval_r r1 hr1, heval_r r2 hr2]
      exact hne
  let D_v : ℕ → Finset ℕ := fun v => (Finset.range 18).filter (fun d => varIn Cl₀ d v)
  let S_v : ℕ → ℕ → Finset ℕ := fun v d =>
    (F v).filter (fun u => ∃ c ∈ M d, varIn Cp c u = true)
  have hS_sub : ∀ v d, S_v v d ⊆ F v := fun v d => Finset.filter_subset _ _
  have hS_card_le_M : ∀ v < 17, ∀ d ∈ D_v v, (S_v v d).card ≤ (M d).card := by
    intro v hv d hd
    have hd_lt : d < 18 := (Finset.mem_range.mp (Finset.mem_filter.mp hd).1)
    have hd_in : varIn Cl₀ d v = true := (Finset.mem_filter.mp hd).2
    rcases (varIn_iff Cl₀ d v).mp hd_in with ⟨p, hp, hpv⟩
    rw [cl0_clause_len d hd_lt] at hp
    let pickVar : ℕ → ℕ := fun c => (Cp.getD c []).getD p 0 / 2
    have hsub_img : S_v v d ⊆ (M d).image pickVar := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huF, c, hcM, hcu⟩
      rcases Finset.mem_filter.mp hcM with ⟨hc_lt, hcd⟩
      rw [Finset.mem_range] at hc_lt
      have hu_φ : φ u = v := (Finset.mem_filter.mp huF).2
      rcases (varIn_iff Cp c u).mp hcu with ⟨q, hq, hqu⟩
      rw [hcl_len c hc_lt] at hq
      have hφq : φ ((Cp.getD c []).getD q 0 / 2) = v := by rw [hqu]; exact hu_φ
      have hqp : q = p := by
        rcases hvar_in_Cp c hc_lt v hv (by rw [hcd]; exact hd_in) with
          ⟨p', hp', hp'v, _, _, huniq⟩
        have h1 := huniq q hq hφq
        have h2 := huniq p hp (by rw [hπt_var c hc_lt p hp, hcd]; exact hpv)
        exact h1.trans h2.symm
      subst hqp
      exact Finset.mem_image.mpr ⟨c, hcM, hqu⟩
    exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
  have hnocut : ∀ v < 17, ∀ X ⊆ F v, X.Nonempty → X ≠ F v →
      ∃ d ∈ D_v v, (S_v v d ∩ X).Nonempty ∧ (S_v v d \ X).Nonempty := by
    intro v hv X hXF hXne hXneq
    by_contra hno
    push_neg at hno
    let U : ℕ → Bool := fun u => !(decide (u ∈ X))
    let D1 : Finset ℕ := (D_v v).filter (fun d => (S_v v d ∩ X).Nonempty)
    let D2 : Finset ℕ := (D_v v).filter (fun d => (S_v v d \ X).Nonempty)
    have hdisj_D : ∀ d ∈ D_v v, ¬ ((S_v v d ∩ X).Nonempty ∧ (S_v v d \ X).Nonempty) := by
      intro d hd ⟨h1, h2⟩
      exact Finset.not_nonempty_iff_eq_empty.mpr (hno d hd h1) h2
    have hS_ne : ∀ d ∈ D_v v, (S_v v d).Nonempty := by
      intro d hd
      have hd_lt := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
      have hd_in := (Finset.mem_filter.mp hd).2
      rcases hπ_surj d hd_lt with ⟨c, hc, hcd⟩
      rcases hvar_in_Cp c hc v hv (by rw [hcd]; exact hd_in) with ⟨p, hp, _, hφp, hpm, _⟩
      refine ⟨(Cp.getD c []).getD p 0 / 2, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpm, hφp⟩,
         c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hcd⟩,
         (varIn_iff Cp c _).mpr ⟨p, by rw [hcl_len c hc]; exact hp, rfl⟩⟩⟩
    have hD1_ne : D1.Nonempty := by
      rcases hXne with ⟨u, huX⟩
      have huF := hXF huX
      have hu_lt := Finset.mem_range.mp (Finset.mem_filter.mp huF).1
      have hu_φ := (Finset.mem_filter.mp huF).2
      rcases hsq.2 u hu_lt with ⟨c, hc, p, hp, hup⟩
      rw [hcl_len c hc] at hp
      have hin : varIn Cl₀ (πt c) v = true := by
        refine (varIn_iff Cl₀ (πt c) v).mpr ⟨p, by rw [cl0_clause_len _ (hπt_lt c hc)]; exact hp, ?_⟩
        rw [← hπt_var c hc p hp, hup, hu_φ]
      have hd_mem : πt c ∈ D_v v :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hπt_lt c hc), hin⟩
      refine ⟨πt c, Finset.mem_filter.mpr ⟨hd_mem, u, Finset.mem_inter.mpr ⟨?_, huX⟩⟩⟩
      exact Finset.mem_filter.mpr ⟨huF, c,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, rfl⟩,
        (varIn_iff Cp c u).mpr ⟨p, by rw [hcl_len c hc]; exact hp, hup⟩⟩
    have hD2_ne : D2.Nonempty := by
      have hcompl : (F v \ X).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hXneq (Finset.Subset.antisymm hXF hemp)
      rcases hcompl with ⟨u, hu⟩
      rcases Finset.mem_sdiff.mp hu with ⟨huF, huX⟩
      have hu_lt := Finset.mem_range.mp (Finset.mem_filter.mp huF).1
      have hu_φ := (Finset.mem_filter.mp huF).2
      rcases hsq.2 u hu_lt with ⟨c, hc, p, hp, hup⟩
      rw [hcl_len c hc] at hp
      have hin : varIn Cl₀ (πt c) v = true := by
        refine (varIn_iff Cl₀ (πt c) v).mpr ⟨p, by rw [cl0_clause_len _ (hπt_lt c hc)]; exact hp, ?_⟩
        rw [← hπt_var c hc p hp, hup, hu_φ]
      have hd_mem : πt c ∈ D_v v :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hπt_lt c hc), hin⟩
      refine ⟨πt c, Finset.mem_filter.mpr ⟨hd_mem, u, Finset.mem_sdiff.mpr ⟨?_, huX⟩⟩⟩
      exact Finset.mem_filter.mpr ⟨huF, c,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, rfl⟩,
        (varIn_iff Cp c u).mpr ⟨p, by rw [hcl_len c hc]; exact hp, hup⟩⟩
    have hU_on_D : ∀ c < m, ∀ p < 3, (Cl₀.getD (πt c) []).getD p 0 / 2 = v →
        (πt c ∈ D1 → U ((Cp.getD c []).getD p 0 / 2) = false) ∧
        (πt c ∈ D2 → U ((Cp.getD c []).getD p 0 / 2) = true) := by
      intro c hc p hp hpv
      set u := (Cp.getD c []).getD p 0 / 2
      have hu_lt : u < m := hsq.1 c hc p (by rw [hcl_len c hc]; exact hp)
      have hu_φ : φ u = v := by rw [hπt_var c hc p hp]; exact hpv
      have huS : u ∈ S_v v (πt c) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hu_φ⟩,
          c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, rfl⟩,
          (varIn_iff Cp c u).mpr ⟨p, by rw [hcl_len c hc]; exact hp, rfl⟩⟩
      have hd_mem : πt c ∈ D_v v := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hπt_lt c hc),
        (varIn_iff Cl₀ (πt c) v).mpr ⟨p, by rw [cl0_clause_len _ (hπt_lt c hc)]; exact hp, hpv⟩⟩
      constructor
      · intro h1
        have hcap := (Finset.mem_filter.mp h1).2
        have huX : u ∈ X := by
          by_contra hnotX
          exact hdisj_D (πt c) hd_mem ⟨hcap, u, Finset.mem_sdiff.mpr ⟨huS, hnotX⟩⟩
        simp [U, huX]
      · intro h2
        have hsdiff := (Finset.mem_filter.mp h2).2
        have huX : u ∉ X := by
          intro hX
          exact hdisj_D (πt c) hd_mem ⟨⟨u, Finset.mem_inter.mpr ⟨huS, hX⟩⟩, hsdiff⟩
        simp [U, huX]
    have hD_part : ∀ d ∈ D_v v, d ∈ D1 ∨ d ∈ D2 := by
      intro d hd
      rcases hS_ne d hd with ⟨u, huS⟩
      by_cases huX : u ∈ X
      · exact Or.inl (Finset.mem_filter.mpr ⟨hd, u, Finset.mem_inter.mpr ⟨huS, huX⟩⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hd, u, Finset.mem_sdiff.mpr ⟨huS, huX⟩⟩)
    by_cases hD1_one : D1.card = 1
    · rcases Finset.card_eq_one.mp hD1_one with ⟨d1, hd1_eq⟩
      have hd1_mem : d1 ∈ D1 := by rw [hd1_eq]; exact Finset.mem_singleton_self d1
      have hd1_lt : d1 < 18 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd1_mem).1).1
      have hd1_in : varIn Cl₀ d1 v = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hd1_mem).1).2
      rcases cl0_minl d1 (by rw [cl0_len]; exact hd1_lt) with ⟨A0, hA0⟩
      rcases (varIn_iff Cl₀ d1 v).mp hd1_in with ⟨p1, hp1, hp1v⟩
      rw [cl0_clause_len d1 hd1_lt] at hp1
      let q1 : ℕ := if p1 = 0 then 1 else 0
      have hq1 : q1 < 3 := by dsimp [q1]; split_ifs <;> omega
      have hpq1 : p1 ≠ q1 := by dsimp [q1]; split_ifs <;> omega
      let valq := evalLit A0 ((Cl₀.getD d1 []).getD q1 0)
      let A : ℕ → Bool := fun w =>
        if w = v then (!valq != ((Cl₀.getD d1 []).getD p1 0 % 2 == 1))
        else if w = 17 then A0 v else A0 w
      let gU : ℕ → ℕ := fun u => if φ u = v then (if U u then 17 else v) else φ u
      apply hbad
      refine ⟨fun u => A (gU u), fun c hc => ?_⟩
      by_cases hcd1 : πt c = d1
      · refine ⟨p1, by rw [hcl_len c hc]; exact hp1, q1, by rw [hcl_len c hc]; exact hq1, ?_⟩
        have hqv : (Cl₀.getD d1 []).getD q1 0 / 2 ≠ v := by
          intro heq
          have hwf := (cl0_vars_wf d1 (by rw [cl0_len]; exact hd1_lt)).2
          rcases lt_or_gt_of_ne hpq1 with hlt | hgt
          · exact (hwf q1 (by rw [cl0_clause_len d1 hd1_lt]; exact hq1)).2 p1 hlt (hp1v.trans heq.symm)
          · exact (hwf p1 (by rw [cl0_clause_len d1 hd1_lt]; exact hp1)).2 q1 hgt (heq.trans hp1v.symm)
        have hqlt : (Cl₀.getD d1 []).getD q1 0 / 2 < 17 :=
          ((cl0_vars_wf d1 (by rw [cl0_len]; exact hd1_lt)).2 q1
            (by rw [cl0_clause_len d1 hd1_lt]; exact hq1)).1
        have hU1 : U ((Cp.getD c []).getD p1 0 / 2) = false :=
          (hU_on_D c hc p1 hp1 (by rw [hcd1]; exact hp1v)).1 (by rw [hcd1]; exact hd1_mem)
        have hφp : φ ((Cp.getD c []).getD p1 0 / 2) = v := by
          rw [hπt_var c hc p1 hp1, hcd1]; exact hp1v
        have hφq : φ ((Cp.getD c []).getD q1 0 / 2) = (Cl₀.getD d1 []).getD q1 0 / 2 := by
          rw [hπt_var c hc q1 hq1, hcd1]
        have hp_ev : (A (gU ((Cp.getD c []).getD p1 0 / 2)) !=
            ((Cp.getD c []).getD p1 0 % 2 == 1)) = !valq := by
          simp only [gU, hφp, ↓reduceIte, hU1, Bool.false_eq_true, A, hπt_mod c hc p1 hp1, hcd1]
          cases valq <;> cases ((Cl₀.getD d1 []).getD p1 0 % 2 == 1) <;> rfl
        have hq_ev : (A (gU ((Cp.getD c []).getD q1 0 / 2)) !=
            ((Cp.getD c []).getD q1 0 % 2 == 1)) = valq := by
          have hne17 : (Cl₀.getD d1 []).getD q1 0 / 2 ≠ 17 := by omega
          simp only [gU, hφq, hqv, ↓reduceIte, A, hne17, hπt_mod c hc q1 hq1, hcd1]
          rfl
        dsimp only
        rw [hp_ev, hq_ev]
        cases valq <;> decide
      · have hA_eq : ∀ r < 3, A (gU ((Cp.getD c []).getD r 0 / 2)) = A0 (φ ((Cp.getD c []).getD r 0 / 2)) := by
          intro r hr
          by_cases hφr : φ ((Cp.getD c []).getD r 0 / 2) = v
          · have hrv : (Cl₀.getD (πt c) []).getD r 0 / 2 = v := by
              rw [← hπt_var c hc r hr]; exact hφr
            have hd_in : πt c ∈ D_v v := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (hπt_lt c hc),
               (varIn_iff Cl₀ (πt c) v).mpr ⟨r, by rw [cl0_clause_len _ (hπt_lt c hc)]; exact hr, hrv⟩⟩
            have hd_D2 : πt c ∈ D2 := by
              rcases hD_part (πt c) hd_in with h1 | h2
              · rw [hd1_eq, Finset.mem_singleton] at h1; exact absurd h1 hcd1
              · exact h2
            have hUr : U ((Cp.getD c []).getD r 0 / 2) = true :=
              (hU_on_D c hc r hr hrv).2 hd_D2
            have hv17 : 17 ≠ v := by omega
            simp only [gU, hφr, ↓reduceIte, hUr, A, hv17]
          · have hlt17 : φ ((Cp.getD c []).getD r 0 / 2) < 17 := by
              rw [hπt_var c hc r hr]
              exact ((cl0_vars_wf (πt c) (by rw [cl0_len]; exact hπt_lt c hc)).2 r
                (by rw [cl0_clause_len _ (hπt_lt c hc)]; exact hr)).1
            have hne17 : φ ((Cp.getD c []).getD r 0 / 2) ≠ 17 := by omega
            simp only [gU, hφr, ↓reduceIte, A, hne17]
        rcases hpull_φ A0 c hc (hA0 (πt c) (by rw [cl0_len]; exact hπt_lt c hc) hcd1) with
          ⟨p, hp, q, hq, hne⟩
        rw [hcl_len c hc] at hp hq
        refine ⟨p, by rw [hcl_len c hc]; exact hp, q, by rw [hcl_len c hc]; exact hq, ?_⟩
        dsimp only
        rw [hA_eq p hp, hA_eq q hq]
        exact hne
    · by_cases hD2_one : D2.card = 1
      · rcases Finset.card_eq_one.mp hD2_one with ⟨d2, hd2_eq⟩
        have hd2_mem : d2 ∈ D2 := by rw [hd2_eq]; exact Finset.mem_singleton_self d2
        have hd2_lt : d2 < 18 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd2_mem).1).1
        have hd2_in : varIn Cl₀ d2 v = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hd2_mem).1).2
        rcases cl0_minl d2 (by rw [cl0_len]; exact hd2_lt) with ⟨A0, hA0⟩
        rcases (varIn_iff Cl₀ d2 v).mp hd2_in with ⟨p2, hp2, hp2v⟩
        rw [cl0_clause_len d2 hd2_lt] at hp2
        let q2 : ℕ := if p2 = 0 then 1 else 0
        have hq2 : q2 < 3 := by dsimp [q2]; split_ifs <;> omega
        have hpq2 : p2 ≠ q2 := by dsimp [q2]; split_ifs <;> omega
        let valq := evalLit A0 ((Cl₀.getD d2 []).getD q2 0)
        let A : ℕ → Bool := fun w =>
          if w = 17 then (!valq != ((Cl₀.getD d2 []).getD p2 0 % 2 == 1)) else A0 w
        let gU : ℕ → ℕ := fun u => if φ u = v then (if U u then 17 else v) else φ u
        apply hbad
        refine ⟨fun u => A (gU u), fun c hc => ?_⟩
        by_cases hcd2 : πt c = d2
        · refine ⟨p2, by rw [hcl_len c hc]; exact hp2, q2, by rw [hcl_len c hc]; exact hq2, ?_⟩
          have hqv : (Cl₀.getD d2 []).getD q2 0 / 2 ≠ v := by
            intro heq
            have hwf := (cl0_vars_wf d2 (by rw [cl0_len]; exact hd2_lt)).2
            rcases lt_or_gt_of_ne hpq2 with hlt | hgt
            · exact (hwf q2 (by rw [cl0_clause_len d2 hd2_lt]; exact hq2)).2 p2 hlt (hp2v.trans heq.symm)
            · exact (hwf p2 (by rw [cl0_clause_len d2 hd2_lt]; exact hp2)).2 q2 hgt (heq.trans hp2v.symm)
          have hqlt : (Cl₀.getD d2 []).getD q2 0 / 2 < 17 :=
            ((cl0_vars_wf d2 (by rw [cl0_len]; exact hd2_lt)).2 q2
              (by rw [cl0_clause_len d2 hd2_lt]; exact hq2)).1
          have hU2 : U ((Cp.getD c []).getD p2 0 / 2) = true :=
            (hU_on_D c hc p2 hp2 (by rw [hcd2]; exact hp2v)).2 (by rw [hcd2]; exact hd2_mem)
          have hφp : φ ((Cp.getD c []).getD p2 0 / 2) = v := by
            rw [hπt_var c hc p2 hp2, hcd2]; exact hp2v
          have hφq : φ ((Cp.getD c []).getD q2 0 / 2) = (Cl₀.getD d2 []).getD q2 0 / 2 := by
            rw [hπt_var c hc q2 hq2, hcd2]
          have hp_ev : (A (gU ((Cp.getD c []).getD p2 0 / 2)) !=
              ((Cp.getD c []).getD p2 0 % 2 == 1)) = !valq := by
            simp only [gU, hφp, ↓reduceIte, hU2, A, hπt_mod c hc p2 hp2, hcd2]
            cases valq <;> cases ((Cl₀.getD d2 []).getD p2 0 % 2 == 1) <;> rfl
          have hq_ev : (A (gU ((Cp.getD c []).getD q2 0 / 2)) !=
              ((Cp.getD c []).getD q2 0 % 2 == 1)) = valq := by
            have hne17 : (Cl₀.getD d2 []).getD q2 0 / 2 ≠ 17 := by omega
            simp only [gU, hφq, hqv, ↓reduceIte, A, hne17, hπt_mod c hc q2 hq2, hcd2]
            rfl
          dsimp only
          rw [hp_ev, hq_ev]
          cases valq <;> decide
        · have hA_eq : ∀ r < 3, A (gU ((Cp.getD c []).getD r 0 / 2)) = A0 (φ ((Cp.getD c []).getD r 0 / 2)) := by
            intro r hr
            by_cases hφr : φ ((Cp.getD c []).getD r 0 / 2) = v
            · have hrv : (Cl₀.getD (πt c) []).getD r 0 / 2 = v := by
                rw [← hπt_var c hc r hr]; exact hφr
              have hd_in : πt c ∈ D_v v := Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (hπt_lt c hc),
                 (varIn_iff Cl₀ (πt c) v).mpr ⟨r, by rw [cl0_clause_len _ (hπt_lt c hc)]; exact hr, hrv⟩⟩
              have hd_D1 : πt c ∈ D1 := by
                rcases hD_part (πt c) hd_in with h1 | h2
                · exact h1
                · rw [hd2_eq, Finset.mem_singleton] at h2; exact absurd h2 hcd2
              have hUr : U ((Cp.getD c []).getD r 0 / 2) = false :=
                (hU_on_D c hc r hr hrv).1 hd_D1
              have hv17 : v ≠ 17 := by omega
              simp only [gU, hφr, ↓reduceIte, hUr, Bool.false_eq_true, A, hv17]
            · have hlt17 : φ ((Cp.getD c []).getD r 0 / 2) < 17 := by
                rw [hπt_var c hc r hr]
                exact ((cl0_vars_wf (πt c) (by rw [cl0_len]; exact hπt_lt c hc)).2 r
                  (by rw [cl0_clause_len _ (hπt_lt c hc)]; exact hr)).1
              have hne17 : φ ((Cp.getD c []).getD r 0 / 2) ≠ 17 := by omega
              simp only [gU, hφr, ↓reduceIte, A, hne17]
          rcases hpull_φ A0 c hc (hA0 (πt c) (by rw [cl0_len]; exact hπt_lt c hc) hcd2) with
            ⟨p, hp, q, hq, hne⟩
          rw [hcl_len c hc] at hp hq
          refine ⟨p, by rw [hcl_len c hc]; exact hp, q, by rw [hcl_len c hc]; exact hq, ?_⟩
          dsimp only
          rw [hA_eq p hp, hA_eq q hq]
          exact hne
      · have hD1_ge2 : 2 ≤ D1.card := by
          have := Finset.card_pos.mpr hD1_ne; omega
        rcases Finset.one_lt_card.mp (by omega : 1 < D1.card) with ⟨d0, hd0_1, d1, hd1_1, hd01⟩
        rcases hD2_ne with ⟨d2, hd2_2⟩
        have hd0_lt : d0 < 18 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd0_1).1).1
        have hd0_in : varIn Cl₀ d0 v = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hd0_1).1).2
        have hd1_lt : d1 < 18 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd1_1).1).1
        have hd1_in : varIn Cl₀ d1 v = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hd1_1).1).2
        have hd2_lt : d2 < 18 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd2_2).1).1
        have hd2_in : varIn Cl₀ d2 v = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hd2_2).1).2
        have hd20 : d2 ≠ d0 := by
          intro h; subst h
          exact hdisj_D d2 (Finset.mem_filter.mp hd0_1).1
            ⟨(Finset.mem_filter.mp hd0_1).2, (Finset.mem_filter.mp hd2_2).2⟩
        let side : ℕ → Bool := fun d => decide (d ∈ D2)
        have hside1 : side d1 = false := by
          simp only [side, decide_eq_false_iff_not]
          intro h12
          exact hdisj_D d1 (Finset.mem_filter.mp hd1_1).1
            ⟨(Finset.mem_filter.mp hd1_1).2, (Finset.mem_filter.mp h12).2⟩
        have hside2 : side d2 = true := by simp [side, hd2_2]
        have hf : ∃ d ∈ othersOf v d0, side d = false :=
          ⟨d1, by simp [othersOf, List.mem_filter, List.mem_range, hd1_lt, hd01.symm, hd1_in], hside1⟩
        have ht : ∃ d ∈ othersOf v d0, side d = true :=
          ⟨d2, by simp [othersOf, List.mem_filter, List.mem_range, hd2_lt, hd20, hd2_in], hside2⟩
        rcases h1_sat v d0 hv hd0_lt hd0_in side hf ht with ⟨A, hA0, hA0s, hAout, hAin⟩
        let gU : ℕ → ℕ := fun u => if φ u = v then (if U u then 17 else v) else φ u
        apply hbad
        refine ⟨fun u => A (gU u), fun c hc => ?_⟩
        by_cases hin_c : varIn Cl₀ (πt c) v = true
        · rcases hvar_in_Cp c hc v hv hin_c with ⟨p, hp, hpv, _, _, _⟩
          apply (hcollapse v U A c hc).2 p hp hpv
          by_cases hcd0 : πt c = d0
          · rw [hcd0]
            split_ifs
            · exact hA0s
            · exact hA0
          · have hd_in : πt c ∈ D_v v :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hπt_lt c hc), hin_c⟩
            have hUeq : U ((Cp.getD c []).getD p 0 / 2) = side (πt c) := by
              rcases hD_part (πt c) hd_in with h1 | h2
              · have hnot2 : πt c ∉ D2 := fun h2 =>
                  hdisj_D (πt c) hd_in ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
                rw [(hU_on_D c hc p hp hpv).1 h1]
                simp [side, hnot2]
              · rw [(hU_on_D c hc p hp hpv).2 h2]
                simp [side, h2]
            rw [hUeq]
            exact hAin (πt c) (hπt_lt c hc) hcd0 hin_c
        · have hnot : varIn Cl₀ (πt c) v = false := Bool.eq_false_iff.mpr hin_c
          exact (hcollapse v U A c hc).1 hnot (hAout (πt c) (hπt_lt c hc) hnot)
  have hF_bound : ∀ v < 17, (F v).card - 1 ≤ ∑ d ∈ D_v v, ((M d).card - 1) := by
    intro v hv
    have h1 := subtree_growth_bound (F v) (D_v v) (S_v v)
      (Finset.card_pos.mp (by have := hF_pos v hv; omega))
      (fun d _ => hS_sub v d)
      (hnocut v hv)
    exact h1.trans (Finset.sum_le_sum (fun d hd => by
      have := hS_card_le_M v hv d hd; omega))
  have hh1_unique : ∀ v < 17, ∀ d0 < 18, varIn Cl₀ d0 v = true →
      (∀ d < 18, d ≠ d0 → varIn Cl₀ d v = true → (M d).card = 1) →
      ∃ u_star ∈ F v, ∀ c < m, πt c ≠ d0 → ∀ p < 3,
        (Cl₀.getD (πt c) []).getD p 0 / 2 = v → (Cp.getD c []).getD p 0 / 2 = u_star := by
    intro v hv d0 hd0 hd0_in huniq_M
    rcases cl0_var_deg_ge_two v hv d0 hd0 with ⟨d1, hd1, hd10, hd1_in⟩
    rcases hπ_surj d1 hd1 with ⟨c1, hc1, hcd1⟩
    rcases hvar_in_Cp c1 hc1 v hv (by rw [hcd1]; exact hd1_in) with ⟨p1, hp1, hp1v, hφ1, hm1, _⟩
    set u_star := (Cp.getD c1 []).getD p1 0 / 2
    refine ⟨u_star, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1, hφ1⟩, ?_⟩
    intro c2 hc2 hcd2 p2 hp2 hp2v
    by_contra hne_u
    let U : ℕ → Bool := fun u => decide (u ≠ u_star)
    let side : ℕ → Bool := fun d =>
      if h : ∃ c < m, πt c = d ∧ varIn Cp c u_star = true then false else true
    have hside_d1 : side d1 = false := by
      have hex : ∃ c < m, πt c = d1 ∧ varIn Cp c u_star = true :=
        ⟨c1, hc1, hcd1, (varIn_iff Cp c1 u_star).mpr ⟨p1, by rw [hcl_len c1 hc1]; exact hp1, rfl⟩⟩
      simp [side, hex]
    have hd2_in : varIn Cl₀ (πt c2) v = true :=
      (varIn_iff Cl₀ (πt c2) v).mpr ⟨p2, by rw [cl0_clause_len _ (hπt_lt c2 hc2)]; exact hp2, hp2v⟩
    have hside_d2 : side (πt c2) = true := by
      have hno : ¬ ∃ c < m, πt c = πt c2 ∧ varIn Cp c u_star = true := by
        rintro ⟨c, hc, hcc2, hcu⟩
        have hM1 : (M (πt c2)).card = 1 := huniq_M (πt c2) (hπt_lt c2 hc2) hcd2 hd2_in
        have hc_eq : c = c2 := Finset.card_le_one.mp (by omega : (M (πt c2)).card ≤ 1)
          c (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hcc2⟩)
          c2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc2, rfl⟩)
        subst c
        rcases (varIn_iff Cp c2 u_star).mp hcu with ⟨q, hq, hqu⟩
        rw [hcl_len c2 hc2] at hq
        have hqp : q = p2 := by
          rcases hvar_in_Cp c2 hc2 v hv hd2_in with ⟨p', hp', hp'v, _, _, huniq⟩
          have h1 := huniq q hq (by rw [hqu]; exact hφ1)
          have h2 := huniq p2 hp2 (by rw [hπt_var c2 hc2 p2 hp2]; exact hp2v)
          exact h1.trans h2.symm
        subst q
        exact hne_u hqu
      simp [side, hno]
    have hf : ∃ d ∈ othersOf v d0, side d = false :=
      ⟨d1, by simp [othersOf, List.mem_filter, List.mem_range, hd1, hd10, hd1_in], hside_d1⟩
    have ht : ∃ d ∈ othersOf v d0, side d = true :=
      ⟨πt c2, by simp [othersOf, List.mem_filter, List.mem_range, hπt_lt c2 hc2, hcd2, hd2_in], hside_d2⟩
    rcases h1_sat v d0 hv hd0 hd0_in side hf ht with ⟨A, hA0, hA0s, hAout, hAin⟩
    let gU : ℕ → ℕ := fun u => if φ u = v then (if U u then 17 else v) else φ u
    apply hbad
    refine ⟨fun u => A (gU u), fun c hc => ?_⟩
    by_cases hin_c : varIn Cl₀ (πt c) v = true
    · rcases hvar_in_Cp c hc v hv hin_c with ⟨p, hp, hpv, _, _, _⟩
      apply (hcollapse v U A c hc).2 p hp hpv
      by_cases hcd0 : πt c = d0
      · rw [hcd0]
        split_ifs
        · exact hA0s
        · exact hA0
      · have hU_eq : U ((Cp.getD c []).getD p 0 / 2) = side (πt c) := by
          have hM1 : (M (πt c)).card = 1 := huniq_M (πt c) (hπt_lt c hc) hcd0 hin_c
          by_cases hstar : (Cp.getD c []).getD p 0 / 2 = u_star
          · have hex : ∃ c' < m, πt c' = πt c ∧ varIn Cp c' u_star = true :=
              ⟨c, hc, rfl, (varIn_iff Cp c u_star).mpr ⟨p, by rw [hcl_len c hc]; exact hp, hstar⟩⟩
            have hU0 : U ((Cp.getD c []).getD p 0 / 2) = false := by
              dsimp only [U]; rw [hstar]; exact decide_eq_false (not_not.mpr rfl)
            have hS0 : side (πt c) = false := by simp [side, hex]
            exact hU0.trans hS0.symm
          · have hno : ¬ ∃ c' < m, πt c' = πt c ∧ varIn Cp c' u_star = true := by
              rintro ⟨c', hc', hcc', hcu⟩
              have heq : c' = c := Finset.card_le_one.mp (by omega : (M (πt c)).card ≤ 1)
                c' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc', hcc'⟩)
                c (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, rfl⟩)
              subst c'
              rcases (varIn_iff Cp c u_star).mp hcu with ⟨q, hq, hqu⟩
              rw [hcl_len c hc] at hq
              have hqp : q = p := by
                rcases hvar_in_Cp c hc v hv hin_c with ⟨p', hp', _, _, _, huniq⟩
                have h1 := huniq q hq (by rw [hqu]; exact hφ1)
                have h2 := huniq p hp (by rw [hπt_var c hc p hp]; exact hpv)
                exact h1.trans h2.symm
              subst q
              exact hstar hqu
            have hU1 : U ((Cp.getD c []).getD p 0 / 2) = true := by
              dsimp only [U]; exact decide_eq_true hstar
            have hS1 : side (πt c) = true := by simp [side, hno]
            exact hU1.trans hS1.symm
        rw [hU_eq]
        exact hAin (πt c) (hπt_lt c hc) hcd0 hin_c
    · have hnot : varIn Cl₀ (πt c) v = false := Bool.eq_false_iff.mpr hin_c
      exact (hcollapse v U A c hc).1 hnot (hAout (πt c) (hπt_lt c hc) hnot)
  have hsingle_dup_no_split : ∀ v < 17, ∀ d0 < 18, varIn Cl₀ d0 v = true →
      (M d0).card = 2 →
      (∀ d < 18, d ≠ d0 → varIn Cl₀ d v = true → (M d).card = 1) →
      (F v).card = 1 := by
    intro v hv d0 hd0 hd0_in hMd0 huniq_M
    rcases hh1_unique v hv d0 hd0 hd0_in huniq_M with ⟨u_star, hu_star_F, hu_star_out⟩
    by_contra hne1
    have hge2 : 2 ≤ (F v).card := by have := hF_pos v hv; omega
    rcases Finset.exists_mem_ne (by omega : 1 < (F v).card) u_star with ⟨u', hu'F, hu'_ne⟩
    have hu'_only_d0 : ∀ c < m, varIn Cp c u' = true → πt c = d0 := by
      intro c hc hcu
      by_contra hcd0
      rcases (varIn_iff Cp c u').mp hcu with ⟨p, hp, hpu⟩
      rw [hcl_len c hc] at hp
      have hφu' : φ u' = v := (Finset.mem_filter.mp hu'F).2
      have hpv : (Cl₀.getD (πt c) []).getD p 0 / 2 = v := by
        rw [← hπt_var c hc p hp, hpu, hφu']
      exact hu'_ne (hpu.symm.trans (hu_star_out c hc hcd0 p hp hpv))
    rcases hdeg2 u' (Finset.mem_range.mp (Finset.mem_filter.mp hu'F).1) with
      ⟨c1, hc1, c2, hc2, hc12, hcu1, hcu2⟩
    have hc1M : c1 ∈ M d0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc1, hu'_only_d0 c1 hc1 hcu1⟩
    have hc2M : c2 ∈ M d0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc2, hu'_only_d0 c2 hc2 hcu2⟩
    have hMd0_eq : M d0 = {c1, c2} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact hc1M
        · rw [Finset.mem_singleton.mp hx2]; exact hc2M
      · rw [hMd0, Finset.card_pair hc12]
    have hXsub : ({u'} : Finset ℕ) ⊆ F v := Finset.singleton_subset_iff.mpr hu'F
    have hXneq : ({u'} : Finset ℕ) ≠ F v := by
      intro heq; rw [← heq] at hge2; simp at hge2
    rcases hnocut v hv {u'} hXsub (Finset.singleton_nonempty u') hXneq with
      ⟨d, _, hcap, hsdiff⟩
    rcases hcap with ⟨w, hw⟩
    rcases Finset.mem_inter.mp hw with ⟨hwS, hwX⟩
    rw [Finset.mem_singleton] at hwX; subst w
    rcases (Finset.mem_filter.mp hwS).2 with ⟨c, hcM, hcu⟩
    have hc_lt := Finset.mem_range.mp (Finset.mem_filter.mp hcM).1
    have hcd : d = d0 := (Finset.mem_filter.mp hcM).2.symm.trans (hu'_only_d0 c hc_lt hcu)
    subst d
    rcases hsdiff with ⟨w2, hw2⟩
    rcases Finset.mem_sdiff.mp hw2 with ⟨hw2S, hw2X⟩
    rw [Finset.mem_singleton] at hw2X
    have hw2_φ : φ w2 = v := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2S).1).2
    rcases (Finset.mem_filter.mp hw2S).2 with ⟨cw, hcwM, hcw⟩
    rw [hMd0_eq] at hcwM
    have hboth : ∀ c_i, c_i < m → πt c_i = d0 → varIn Cp c_i u' = true → varIn Cp c_i w2 = true → False := by
      intro c_i hci hcid hi1 hi2
      rcases (varIn_iff Cp c_i u').mp hi1 with ⟨p1, hp1, h1⟩
      rcases (varIn_iff Cp c_i w2).mp hi2 with ⟨p2, hp2, h2⟩
      rw [hcl_len c_i hci] at hp1 hp2
      rcases hvar_in_Cp c_i hci v hv (by rw [hcid]; exact hd0_in) with ⟨p, _, _, _, _, huniq⟩
      have hu'φ : φ u' = v := (Finset.mem_filter.mp hu'F).2
      have e1 := huniq p1 hp1 (by rw [h1]; exact hu'φ)
      have e2 := huniq p2 hp2 (by rw [h2]; exact hw2_φ)
      exact hw2X (h2.symm.trans (by rw [e2, ← e1]; exact h1))
    rcases Finset.mem_insert.mp hcwM with rfl | hcw2
    · exact hboth cw hc1 (hu'_only_d0 cw hc1 hcu1) hcu1 hcw
    · rw [Finset.mem_singleton.mp hcw2] at hcw
      exact hboth c2 hc2 (hu'_only_d0 c2 hc2 hcu2) hcu2 hcw
  let Dup : Finset ℕ := (Finset.range 18).filter (fun d => 2 ≤ (M d).card)
  have hDup_sum : ∑ d ∈ Dup, ((M d).card - 1) = m - 18 := by
    rw [← hM_excess]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun d hd hnd => ?_)
    simp only [Dup, Finset.mem_filter, not_and, not_le] at hnd
    have := hnd hd
    omega
  have hDup_card : Dup.card ≤ m - 18 := by
    calc Dup.card = ∑ _d ∈ Dup, 1 := by simp
      _ ≤ ∑ d ∈ Dup, ((M d).card - 1) :=
          Finset.sum_le_sum (fun d hd => by
            have := (Finset.mem_filter.mp hd).2; omega)
      _ = m - 18 := hDup_sum
  have hDup_lt : Dup.card = 0 ∨ Dup.card = 1 ∨ Dup.card = 2 := by omega
  rcases hDup_lt with hDup0 | hDup1 | hDup2
  · have hD_empty : Dup = ∅ := Finset.card_eq_zero.mp hDup0
    have hm18 : m = 18 := by rw [hD_empty] at hDup_sum; simp at hDup_sum; omega
    have hF1 : ∀ v ∈ Finset.range 17, (F v).card - 1 = 0 := by
      intro v hv
      have hb := hF_bound v (Finset.mem_range.mp hv)
      have hzero : ∑ d ∈ D_v v, ((M d).card - 1) = 0 := by
        refine Finset.sum_eq_zero (fun d hd => ?_)
        have hd_lt := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
        have hnot : d ∉ Dup := by rw [hD_empty]; simp
        simp only [Dup, Finset.mem_filter, Finset.mem_range, hd_lt, true_and, not_le] at hnot
        omega
      omega
    have hsum0 : ∑ v ∈ Finset.range 17, ((F v).card - 1) = 0 := Finset.sum_eq_zero hF1
    omega
  · rcases Finset.card_eq_one.mp hDup1 with ⟨d0, hDup_eq⟩
    have hd0_mem : d0 ∈ Dup := by rw [hDup_eq]; exact Finset.mem_singleton_self d0
    have hd0_lt : d0 < 18 := Finset.mem_range.mp (Finset.mem_filter.mp hd0_mem).1
    have hMd0 : (M d0).card - 1 = m - 18 := by
      rw [hDup_eq, Finset.sum_singleton] at hDup_sum; exact hDup_sum
    have hother_M : ∀ d < 18, d ≠ d0 → (M d).card = 1 := by
      intro d hd hne
      have hnot : d ∉ Dup := by rw [hDup_eq, Finset.mem_singleton]; exact hne
      simp only [Dup, Finset.mem_filter, Finset.mem_range, hd, true_and, not_le] at hnot
      have := hM_pos d hd; omega
    have hm_cases : m = 19 ∨ m = 20 := by
      have := (Finset.mem_filter.mp hd0_mem).2; omega
    rcases hm_cases with hm19 | hm20
    · have hF0 : ∀ v ∈ Finset.range 17, (F v).card - 1 = 0 := by
        intro v hv
        have hv_lt := Finset.mem_range.mp hv
        by_cases hin : varIn Cl₀ d0 v = true
        · have := hsingle_dup_no_split v hv_lt d0 hd0_lt hin (by omega)
            (fun d hd hne _ => hother_M d hd hne)
          omega
        · have hb := hF_bound v hv_lt
          have hzero : ∑ d ∈ D_v v, ((M d).card - 1) = 0 := by
            refine Finset.sum_eq_zero (fun d hd => ?_)
            have hd_lt := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
            have hd_in := (Finset.mem_filter.mp hd).2
            have hne : d ≠ d0 := fun heq => by subst heq; exact hin hd_in
            have := hother_M d hd_lt hne; omega
          omega
      have hsum0 : ∑ v ∈ Finset.range 17, ((F v).card - 1) = 0 := Finset.sum_eq_zero hF0
      omega
    · have hMd0_3 : (M d0).card = 3 := by omega
      rcases Finset.card_eq_three.mp hMd0_3 with ⟨c0, c1, c2, hc01, hc02, hc12, hMd0_eq⟩
      have hc0_lt : c0 < m := Finset.mem_range.mp (Finset.mem_filter.mp (by rw [hMd0_eq]; simp : c0 ∈ M d0)).1
      have hc1_lt : c1 < m := Finset.mem_range.mp (Finset.mem_filter.mp (by rw [hMd0_eq]; simp : c1 ∈ M d0)).1
      have hc2_lt : c2 < m := Finset.mem_range.mp (Finset.mem_filter.mp (by rw [hMd0_eq]; simp : c2 ∈ M d0)).1
      have hc0_π : πt c0 = d0 := (Finset.mem_filter.mp (by rw [hMd0_eq]; simp : c0 ∈ M d0)).2
      have hc1_π : πt c1 = d0 := (Finset.mem_filter.mp (by rw [hMd0_eq]; simp : c1 ∈ M d0)).2
      have hc2_π : πt c2 = d0 := (Finset.mem_filter.mp (by rw [hMd0_eq]; simp : c2 ∈ M d0)).2
      have hF_out : ∀ v < 17, varIn Cl₀ d0 v = false → (F v).card - 1 = 0 := by
        intro v hv hnot
        have hb := hF_bound v hv
        have hzero : ∑ d ∈ D_v v, ((M d).card - 1) = 0 := by
          refine Finset.sum_eq_zero (fun d hd => ?_)
          have hd_lt := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
          have hd_in := (Finset.mem_filter.mp hd).2
          have hne : d ≠ d0 := fun heq => by subst heq; simp [hnot] at hd_in
          have := hother_M d hd_lt hne; omega
        omega
      have hF_in_le2 : ∀ v < 17, varIn Cl₀ d0 v = true → (F v).card ≤ 2 := by
        intro v hv hin
        rcases hh1_unique v hv d0 hd0_lt hin (fun d hd hne _ => hother_M d hd hne) with
          ⟨u_star, hu_star_F, hu_star_out⟩
        rcases (varIn_iff Cl₀ d0 v).mp hin with ⟨p, hp, hpv⟩
        rw [cl0_clause_len d0 hd0_lt] at hp
        let w : ℕ → ℕ := fun c => (Cp.getD c []).getD p 0 / 2
        have hocc_at_p : ∀ u ∈ F v, u ≠ u_star →
            (u = w c0 ∧ u = w c1) ∨ (u = w c0 ∧ u = w c2) ∨ (u = w c1 ∧ u = w c2) := by
          intro u huF hne
          have hu_lt := Finset.mem_range.mp (Finset.mem_filter.mp huF).1
          have hu_φ := (Finset.mem_filter.mp huF).2
          rcases hdeg2 u hu_lt with ⟨ca, hca, cb, hcb, hcab, hau, hbu⟩
          have hget_w : ∀ c < m, varIn Cp c u = true → c ∈ M d0 ∧ u = w c := by
            intro c hc hcu
            rcases (varIn_iff Cp c u).mp hcu with ⟨q, hq, hqu⟩
            rw [hcl_len c hc] at hq
            have hqv : (Cl₀.getD (πt c) []).getD q 0 / 2 = v := by
              rw [← hπt_var c hc q hq, hqu, hu_φ]
            have hcd0 : πt c = d0 := by
              by_contra hne0
              exact hne (hqu.symm.trans (hu_star_out c hc hne0 q hq hqv))
            have hqp : q = p := by
              rcases hvar_in_Cp c hc v hv (by rw [hcd0]; exact hin) with ⟨p', _, _, _, _, huniq⟩
              have e1 := huniq q hq (by rw [hqu]; exact hu_φ)
              have e2 := huniq p hp (by rw [hπt_var c hc p hp, hcd0]; exact hpv)
              exact e1.trans e2.symm
            subst q
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hcd0⟩, hqu.symm⟩
          have ⟨haM, haW⟩ := hget_w ca hca hau
          have ⟨hbM, hbW⟩ := hget_w cb hcb hbu
          rw [hMd0_eq] at haM hbM
          simp only [Finset.mem_insert, Finset.mem_singleton] at haM hbM
          rcases haM with rfl | rfl | rfl <;> rcases hbM with rfl | rfl | rfl <;>
            first | exact absurd rfl hcab | exact Or.inl ⟨haW, hbW⟩ |
              exact Or.inr (Or.inl ⟨haW, hbW⟩) | exact Or.inr (Or.inr ⟨haW, hbW⟩) |
              exact Or.inl ⟨hbW, haW⟩ | exact Or.inr (Or.inl ⟨hbW, haW⟩) |
              exact Or.inr (Or.inr ⟨hbW, haW⟩)
        by_contra hgt2
        have hgt1 : 1 < (F v \ {u_star}).card := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu_star_F), Finset.card_singleton]
          omega
        rcases Finset.one_lt_card.mp hgt1 with ⟨u1, hu1, u2, hu2, hu12⟩
        rcases Finset.mem_sdiff.mp hu1 with ⟨hu1F, hu1s⟩
        rcases Finset.mem_sdiff.mp hu2 with ⟨hu2F, hu2s⟩
        rw [Finset.mem_singleton] at hu1s hu2s
        have h1 := hocc_at_p u1 hu1F hu1s
        have h2 := hocc_at_p u2 hu2F hu2s
        rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
          rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
          exact hu12 (by first | exact a1.trans a2.symm | exact a1.trans b2.symm |
            exact b1.trans a2.symm | exact b1.trans b2.symm)
      let v_of : Fin 3 → ℕ := fun i => (Cl₀.getD d0 []).getD i.val 0 / 2
      have hv_lt : ∀ i : Fin 3, v_of i < 17 := fun i =>
        ((cl0_vars_wf d0 (by rw [cl0_len]; exact hd0_lt)).2 i.val
          (by rw [cl0_clause_len d0 hd0_lt]; exact i.isLt)).1
      have hv_in : ∀ i : Fin 3, varIn Cl₀ d0 (v_of i) = true := fun i =>
        (varIn_iff Cl₀ d0 (v_of i)).mpr ⟨i.val, by rw [cl0_clause_len d0 hd0_lt]; exact i.isLt, rfl⟩
      have hv_inj : ∀ i j : Fin 3, i ≠ j → v_of i ≠ v_of j := by
        intro i j hij heq
        have hwf := (cl0_vars_wf d0 (by rw [cl0_len]; exact hd0_lt)).2
        have hcl := cl0_clause_len d0 hd0_lt
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact (hwf j.val (by rw [hcl]; exact j.isLt)).2 i.val hlt heq
        · exact (hwf i.val (by rw [hcl]; exact i.isLt)).2 j.val hgt heq.symm
      have hv01 : v_of 0 ≠ v_of 1 := hv_inj 0 1 (by decide)
      have hv02 : v_of 0 ≠ v_of 2 := hv_inj 0 2 (by decide)
      have hv12 : v_of 1 ≠ v_of 2 := hv_inj 1 2 (by decide)
      let V0 : Finset ℕ := {v_of 0, v_of 1, v_of 2}
      have hV0_sub : V0 ⊆ Finset.range 17 := by
        intro v hv
        simp only [V0, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (hv_lt _)
      have hV0_sum : ∑ v ∈ V0, ((F v).card - 1) = 3 := by
        have heq_sum : ∑ v ∈ V0, ((F v).card - 1) = ∑ v ∈ Finset.range 17, ((F v).card - 1) := by
          refine Finset.sum_subset hV0_sub (fun v hv hnV => ?_)
          have hnot : varIn Cl₀ d0 v = false := by
            by_contra h
            simp only [Bool.not_eq_false] at h
            rcases (varIn_iff Cl₀ d0 v).mp h with ⟨p, hp, hpv⟩
            rw [cl0_clause_len d0 hd0_lt] at hp
            apply hnV
            have : v = v_of ⟨p, hp⟩ := hpv.symm
            rw [this]
            interval_cases p <;> simp [V0, v_of]
          exact hF_out v (Finset.mem_range.mp hv) hnot
        rw [heq_sum, hF_excess, hm20]
      have hV0_expand : ∑ v ∈ V0, ((F v).card - 1) =
          ((F (v_of 0)).card - 1) + ((F (v_of 1)).card - 1) + ((F (v_of 2)).card - 1) := by
        simp only [V0]
        rw [Finset.sum_insert (by simp [hv01, hv02]),
            Finset.sum_insert (by simp [hv12]), Finset.sum_singleton]
        omega
      have hF_eq2 : ∀ i : Fin 3, (F (v_of i)).card = 2 := by
        have le0 := hF_in_le2 (v_of 0) (hv_lt 0) (hv_in 0)
        have le1 := hF_in_le2 (v_of 1) (hv_lt 1) (hv_in 1)
        have le2 := hF_in_le2 (v_of 2) (hv_lt 2) (hv_in 2)
        have hsum3 : ((F (v_of 0)).card - 1) + ((F (v_of 1)).card - 1) + ((F (v_of 2)).card - 1) = 3 :=
          hV0_expand.symm.trans hV0_sum
        intro i
        fin_cases i
        · exact (by omega : (F (v_of 0)).card = 2)
        · exact (by omega : (F (v_of 1)).card = 2)
        · exact (by omega : (F (v_of 2)).card = 2)
      let c_of : Fin 3 → ℕ := fun j => match j with | 0 => c0 | 1 => c1 | 2 => c2
      have hc_of_lt : ∀ j : Fin 3, c_of j < m := by intro j; fin_cases j <;> assumption
      have hc_of_π : ∀ j : Fin 3, πt (c_of j) = d0 := by intro j; fin_cases j <;> assumption
      have hc_of_inj : ∀ j1 j2 : Fin 3, j1 ≠ j2 → c_of j1 ≠ c_of j2 := by
        intro j1 j2 hne
        fin_cases j1 <;> fin_cases j2 <;>
          first | exact absurd rfl hne | assumption | exact Ne.symm ‹_›
      have hstruct : ∀ i : Fin 3, ∃ (u_star u_prime : ℕ) (p_i : Fin 3),
          u_star ∈ F (v_of i) ∧ u_prime ∈ F (v_of i) ∧ u_prime ≠ u_star ∧
          (∀ c < m, πt c ≠ d0 → ∀ p < 3, (Cl₀.getD (πt c) []).getD p 0 / 2 = v_of i →
            (Cp.getD c []).getD p 0 / 2 = u_star) ∧
          (∀ j : Fin 3, (Cp.getD (c_of j) []).getD i.val 0 / 2 =
            if j = p_i then u_star else u_prime) := by
        intro i
        rcases hh1_unique (v_of i) (hv_lt i) d0 hd0_lt (hv_in i)
          (fun d hd hne _ => hother_M d hd hne) with ⟨u_star, hu_star_F, hu_star_out⟩
        have hcard2 := hF_eq2 i
        rcases Finset.exists_mem_ne (by omega : 1 < (F (v_of i)).card) u_star with
          ⟨u_prime, hu_prime_F, hu_ne⟩
        have hF_pair : F (v_of i) = {u_star, u_prime} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact hu_star_F
            · rw [Finset.mem_singleton.mp hx2]; exact hu_prime_F
          · rw [hcard2, Finset.card_pair hu_ne.symm]
        have hprime_ge2 : ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧
            (Cp.getD (c_of j1) []).getD i.val 0 / 2 = u_prime ∧
            (Cp.getD (c_of j2) []).getD i.val 0 / 2 = u_prime := by
          have hu_lt := Finset.mem_range.mp (Finset.mem_filter.mp hu_prime_F).1
          have hu_φ := (Finset.mem_filter.mp hu_prime_F).2
          rcases hdeg2 u_prime hu_lt with ⟨ca, hca, cb, hcb, hcab, hau, hbu⟩
          have hloc : ∀ c < m, varIn Cp c u_prime = true →
              ∃ j : Fin 3, c = c_of j ∧ (Cp.getD (c_of j) []).getD i.val 0 / 2 = u_prime := by
            intro c hc hcu
            rcases (varIn_iff Cp c u_prime).mp hcu with ⟨q, hq, hqu⟩
            rw [hcl_len c hc] at hq
            have hqv : (Cl₀.getD (πt c) []).getD q 0 / 2 = v_of i := by
              rw [← hπt_var c hc q hq, hqu, hu_φ]
            have hcd0 : πt c = d0 := by
              by_contra hne0
              exact hu_ne (hqu.symm.trans (hu_star_out c hc hne0 q hq hqv))
            have hqi : q = i.val := by
              rcases hvar_in_Cp c hc (v_of i) (hv_lt i) (by rw [hcd0]; exact hv_in i) with
                ⟨p', _, _, _, _, huniq⟩
              have e1 := huniq q hq (by rw [hqu]; exact hu_φ)
              have e2 := huniq i.val i.isLt (by rw [hπt_var c hc i.val i.isLt, hcd0])
              exact e1.trans e2.symm
            subst q
            have hcM : c ∈ M d0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hcd0⟩
            rw [hMd0_eq] at hcM
            simp only [Finset.mem_insert, Finset.mem_singleton] at hcM
            rcases hcM with rfl | rfl | rfl
            · exact ⟨0, rfl, hqu⟩
            · exact ⟨1, rfl, hqu⟩
            · exact ⟨2, rfl, hqu⟩
          rcases hloc ca hca hau with ⟨ja, rfl, hja⟩
          rcases hloc cb hcb hbu with ⟨jb, rfl, hjb⟩
          exact ⟨ja, jb, fun h => hcab (by rw [h]), hja, hjb⟩
        have hstar_ge1 : ∃ j : Fin 3, (Cp.getD (c_of j) []).getD i.val 0 / 2 = u_star := by
          have hXsub : ({u_prime} : Finset ℕ) ⊆ F (v_of i) := Finset.singleton_subset_iff.mpr hu_prime_F
          have hXneq : ({u_prime} : Finset ℕ) ≠ F (v_of i) := by
            intro heq; rw [← heq] at hcard2; simp at hcard2
          rcases hnocut (v_of i) (hv_lt i) {u_prime} hXsub (Finset.singleton_nonempty u_prime) hXneq with
            ⟨d, _, hcap, hsdiff⟩
          rcases hcap with ⟨w, hw⟩
          rcases Finset.mem_inter.mp hw with ⟨hwS, hwX⟩
          rw [Finset.mem_singleton] at hwX; subst w
          rcases (Finset.mem_filter.mp hwS).2 with ⟨c, hcM, hcu⟩
          have hc_lt := Finset.mem_range.mp (Finset.mem_filter.mp hcM).1
          have hcd : d = d0 := by
            by_contra hne0
            rcases (varIn_iff Cp c u_prime).mp hcu with ⟨q, hq, hqu⟩
            rw [hcl_len c hc_lt] at hq
            have hu_φ := (Finset.mem_filter.mp hu_prime_F).2
            have hqv : (Cl₀.getD (πt c) []).getD q 0 / 2 = v_of i := by
              rw [← hπt_var c hc_lt q hq, hqu, hu_φ]
            have hcd_eq := (Finset.mem_filter.mp hcM).2
            exact hu_ne (hqu.symm.trans (hu_star_out c hc_lt (by rw [hcd_eq]; exact hne0) q hq hqv))
          subst d
          rcases hsdiff with ⟨w2, hw2⟩
          rcases Finset.mem_sdiff.mp hw2 with ⟨hw2S, hw2X⟩
          rw [Finset.mem_singleton] at hw2X
          have hw2_F := (Finset.mem_filter.mp hw2S).1
          rw [hF_pair, Finset.mem_insert, Finset.mem_singleton] at hw2_F
          have hw2_eq : w2 = u_star := by rcases hw2_F with h | h; exact h; exact absurd h hw2X
          subst w2
          rcases (Finset.mem_filter.mp hw2S).2 with ⟨cw, hcwM, hcw⟩
          have hcw_lt := Finset.mem_range.mp (Finset.mem_filter.mp hcwM).1
          have hcw_d0 := (Finset.mem_filter.mp hcwM).2
          rcases (varIn_iff Cp cw u_star).mp hcw with ⟨q, hq, hqu⟩
          rw [hcl_len cw hcw_lt] at hq
          have hqi : q = i.val := by
            rcases hvar_in_Cp cw hcw_lt (v_of i) (hv_lt i) (by rw [hcw_d0]; exact hv_in i) with
              ⟨p', _, _, _, _, huniq⟩
            have hu_φ := (Finset.mem_filter.mp hu_star_F).2
            have e1 := huniq q hq (by rw [hqu]; exact hu_φ)
            have e2 := huniq i.val i.isLt (by rw [hπt_var cw hcw_lt i.val i.isLt, hcw_d0])
            exact e1.trans e2.symm
          subst q
          rw [hMd0_eq] at hcwM
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcwM
          rcases hcwM with rfl | rfl | rfl
          · exact ⟨0, hqu⟩
          · exact ⟨1, hqu⟩
          · exact ⟨2, hqu⟩
        rcases hstar_ge1 with ⟨p_i, hp_i⟩
        rcases hprime_ge2 with ⟨j1, j2, hj12, hj1, hj2⟩
        refine ⟨u_star, u_prime, p_i, hu_star_F, hu_prime_F, hu_ne, hu_star_out, ?_⟩
        intro j
        by_cases hjp : j = p_i
        · rw [hjp, if_pos rfl]; exact hp_i
        · rw [if_neg hjp]
          have hj1p : j1 ≠ p_i := fun h => hu_ne (hj1.symm.trans (by rw [h]; exact hp_i))
          have hj2p : j2 ≠ p_i := fun h => hu_ne (hj2.symm.trans (by rw [h]; exact hp_i))
          rcases fin3_ne_pair j p_i j1 j2 hjp hj12 hj1p hj2p with rfl | rfl <;> assumption
      choose u_star u_prime p_of hstarF hprimeF hne_sp hout hcp_pos using hstruct
      by_cases hall_eq : p_of 0 = p_of 1 ∧ p_of 1 = p_of 2
      · rcases hall_eq with ⟨hp01, hp12⟩
        rcases fin3_exists_two_ne (p_of 0) with ⟨j1, j2, hj12, hj1, hj2⟩
        apply hno_dup (c_of j1) (hc_of_lt j1) (c_of j2) (hc_of_lt j2) (hc_of_inj j1 j2 hj12)
        apply List.ext_getElem (by rw [hcl_len _ (hc_of_lt j1), hcl_len _ (hc_of_lt j2)])
        intro k hk1 hk2
        have hk3 : k < 3 := by rw [hcl_len _ (hc_of_lt j1)] at hk1; exact hk1
        rw [← getD_nat_eq _ k hk1, ← getD_nat_eq _ k hk2]
        have hdiv : (Cp.getD (c_of j1) []).getD k 0 / 2 = (Cp.getD (c_of j2) []).getD k 0 / 2 := by
          have h1 := hcp_pos ⟨k, hk3⟩ j1
          have h2 := hcp_pos ⟨k, hk3⟩ j2
          have hne1 : j1 ≠ p_of ⟨k, hk3⟩ := by
            interval_cases k
            · exact hj1
            · change j1 ≠ p_of 1; rw [← hp01]; exact hj1
            · change j1 ≠ p_of 2; rw [← hp12, ← hp01]; exact hj1
          have hne2 : j2 ≠ p_of ⟨k, hk3⟩ := by
            interval_cases k
            · exact hj2
            · change j2 ≠ p_of 1; rw [← hp01]; exact hj2
            · change j2 ≠ p_of 2; rw [← hp12, ← hp01]; exact hj2
          rw [if_neg hne1] at h1
          rw [if_neg hne2] at h2
          exact h1.trans h2.symm
        have hmod : (Cp.getD (c_of j1) []).getD k 0 % 2 = (Cp.getD (c_of j2) []).getD k 0 % 2 := by
          rw [hπt_mod _ (hc_of_lt j1) k hk3, hπt_mod _ (hc_of_lt j2) k hk3,
            hc_of_π j1, hc_of_π j2]
        omega
      · rcases cl0_minl d0 (by rw [cl0_len]; exact hd0_lt) with ⟨A0, hA0⟩
        let s_of : Fin 3 → Bool := fun i => ((Cl₀.getD d0 []).getD i.val 0 % 2 == 1)
        let a_of : Fin 3 → Bool := fun i => A0 (v_of i) != s_of i
        rcases three_copies_sat (p_of 0) (p_of 1) (p_of 2) hall_eq (a_of 0) (a_of 1) (a_of 2) with
          ⟨x0, x1, x2, hsat3⟩
        let b_of : Fin 3 → Bool := fun i => (match i with | 0 => x0 | 1 => x1 | 2 => x2) != s_of i
        let A : ℕ → Bool := fun u =>
          if u = u_prime 0 then b_of 0
          else if u = u_prime 1 then b_of 1
          else if u = u_prime 2 then b_of 2
          else A0 (φ u)
        have hprime_φ : ∀ i : Fin 3, φ (u_prime i) = v_of i := fun i =>
          (Finset.mem_filter.mp (hprimeF i)).2
        have hstar_φ : ∀ i : Fin 3, φ (u_star i) = v_of i := fun i =>
          (Finset.mem_filter.mp (hstarF i)).2
        have hprime_ne : ∀ i j : Fin 3, i ≠ j → u_prime i ≠ u_prime j := fun i j hij heq =>
          hv_inj i j hij (by rw [← hprime_φ i, ← hprime_φ j, heq])
        have hstar_ne_prime : ∀ i j : Fin 3, u_star i ≠ u_prime j := by
          intro i j heq
          by_cases hij : i = j
          · subst hij; exact (hne_sp i) heq.symm
          · exact hv_inj i j hij (by rw [← hstar_φ i, ← hprime_φ j, heq])
        apply hbad
        refine ⟨A, fun c hc => ?_⟩
        by_cases hcd0 : πt c = d0
        · have hcM : c ∈ M d0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hcd0⟩
          rw [hMd0_eq] at hcM
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcM
          have hex_j : ∃ j : Fin 3, c = c_of j := by
            rcases hcM with rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
          rcases hex_j with ⟨j, rfl⟩
          have hev_i : ∀ i : Fin 3,
              (A ((Cp.getD (c_of j) []).getD i.val 0 / 2) !=
                ((Cp.getD (c_of j) []).getD i.val 0 % 2 == 1)) =
              (if j = p_of i then a_of i else match i with | 0 => x0 | 1 => x1 | 2 => x2) := by
            intro i
            rw [hcp_pos i j, hπt_mod (c_of j) (hc_of_lt j) i.val i.isLt, hc_of_π j]
            change (A (if j = p_of i then u_star i else u_prime i) != s_of i) = _
            by_cases hjp : j = p_of i
            · rw [if_pos hjp, if_pos hjp]
              dsimp only [A, a_of]
              rw [if_neg (hstar_ne_prime i 0), if_neg (hstar_ne_prime i 1),
                if_neg (hstar_ne_prime i 2), hstar_φ i]
            · rw [if_neg hjp, if_neg hjp]
              have hAu : A (u_prime i) = b_of i := by
                fin_cases i
                · simp [A]
                · simp [A, hprime_ne 1 0 (by decide)]
                · simp [A, hprime_ne 2 0 (by decide), hprime_ne 2 1 (by decide)]
              rw [hAu]
              fin_cases i <;> simp only [b_of] <;>
                cases s_of _ <;> first | cases x0 <;> rfl | cases x1 <;> rfl | cases x2 <;> rfl
          have hs3 := hsat3 j
          rcases hs3 with h01 | h02
          · refine ⟨0, by rw [hcl_len _ (hc_of_lt j)]; decide,
              1, by rw [hcl_len _ (hc_of_lt j)]; decide, ?_⟩
            have e0 := hev_i 0
            have e1 := hev_i 1
            dsimp at e0 e1
            rw [e0, e1]; exact h01
          · refine ⟨0, by rw [hcl_len _ (hc_of_lt j)]; decide,
              2, by rw [hcl_len _ (hc_of_lt j)]; decide, ?_⟩
            have e0 := hev_i 0
            have e2 := hev_i 2
            dsimp at e0 e2
            rw [e0, e2]; exact h02
        · have hA_eq : ∀ r < 3, A ((Cp.getD c []).getD r 0 / 2) = A0 (φ ((Cp.getD c []).getD r 0 / 2)) := by
            intro r hr
            have hne_pr : ∀ i : Fin 3, (Cp.getD c []).getD r 0 / 2 ≠ u_prime i := by
              intro i heq
              have hrv : (Cl₀.getD (πt c) []).getD r 0 / 2 = v_of i := by
                rw [← hπt_var c hc r hr, heq, hprime_φ i]
              exact (hne_sp i) (heq.symm.trans (hout i c hc hcd0 r hr hrv))
            dsimp only [A]
            rw [if_neg (hne_pr 0), if_neg (hne_pr 1), if_neg (hne_pr 2)]
          rcases hpull_φ A0 c hc (hA0 (πt c) (by rw [cl0_len]; exact hπt_lt c hc) hcd0) with
            ⟨p, hp, q, hq, hne⟩
          rw [hcl_len c hc] at hp hq
          refine ⟨p, by rw [hcl_len c hc]; exact hp, q, by rw [hcl_len c hc]; exact hq, ?_⟩
          rw [hA_eq p hp, hA_eq q hq]
          exact hne
  · rcases Finset.card_eq_two.mp hDup2 with ⟨d1, d2, hd12, hDup_eq⟩
    have hd1_mem : d1 ∈ Dup := by rw [hDup_eq]; simp
    have hd2_mem : d2 ∈ Dup := by rw [hDup_eq]; simp
    have hd1_lt : d1 < 18 := Finset.mem_range.mp (Finset.mem_filter.mp hd1_mem).1
    have hd2_lt : d2 < 18 := Finset.mem_range.mp (Finset.mem_filter.mp hd2_mem).1
    have hMd1_ge : 2 ≤ (M d1).card := (Finset.mem_filter.mp hd1_mem).2
    have hMd2_ge : 2 ≤ (M d2).card := (Finset.mem_filter.mp hd2_mem).2
    have hsum_pair : ((M d1).card - 1) + ((M d2).card - 1) = m - 18 := by
      rw [hDup_eq, Finset.sum_pair hd12] at hDup_sum; exact hDup_sum
    have hMd1 : (M d1).card = 2 := by omega
    have hMd2 : (M d2).card = 2 := by omega
    have hm20 : m = 20 := by omega
    have hother_M : ∀ d < 18, d ≠ d1 → d ≠ d2 → (M d).card = 1 := by
      intro d hd h1 h2
      have hnot : d ∉ Dup := by rw [hDup_eq]; simp [h1, h2]
      simp only [Dup, Finset.mem_filter, Finset.mem_range, hd, true_and, not_le] at hnot
      have := hM_pos d hd; omega
    let Shared : Finset ℕ := (Finset.range 17).filter (fun v => varIn Cl₀ d1 v && varIn Cl₀ d2 v)
    have hF_nonshared : ∀ v ∈ Finset.range 17, v ∉ Shared → (F v).card - 1 = 0 := by
      intro v hv hns
      have hv_lt := Finset.mem_range.mp hv
      simp only [Shared, Finset.mem_filter, hv, true_and, Bool.and_eq_true, not_and] at hns
      by_cases h1 : varIn Cl₀ d1 v = true
      · have h2 : varIn Cl₀ d2 v = false := Bool.eq_false_iff.mpr (hns h1)
        have := hsingle_dup_no_split v hv_lt d1 hd1_lt h1 hMd1
          (fun d hd hne1 hdin => hother_M d hd hne1 (fun heq => by subst heq; simp [h2] at hdin))
        omega
      · by_cases h2 : varIn Cl₀ d2 v = true
        · have h1f : varIn Cl₀ d1 v = false := Bool.eq_false_iff.mpr h1
          have := hsingle_dup_no_split v hv_lt d2 hd2_lt h2 hMd2
            (fun d hd hne2 hdin => hother_M d hd (fun heq => by subst heq; simp [h1f] at hdin) hne2)
          omega
        · have h1f : varIn Cl₀ d1 v = false := Bool.eq_false_iff.mpr h1
          have h2f : varIn Cl₀ d2 v = false := Bool.eq_false_iff.mpr h2
          have hb := hF_bound v hv_lt
          have hzero : ∑ d ∈ D_v v, ((M d).card - 1) = 0 := by
            refine Finset.sum_eq_zero (fun d hd => ?_)
            have hd_lt := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
            have hd_in := (Finset.mem_filter.mp hd).2
            have hne1 : d ≠ d1 := fun heq => by subst heq; simp [h1f] at hd_in
            have hne2 : d ≠ d2 := fun heq => by subst heq; simp [h2f] at hd_in
            have := hother_M d hd_lt hne1 hne2; omega
          omega
    have hF_shared_le2 : ∀ v ∈ Shared, (F v).card - 1 ≤ 2 := by
      intro v hv
      have hv_lt := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have hb := hF_bound v hv_lt
      have hsub_dup : ∑ d ∈ D_v v, ((M d).card - 1) ≤ ∑ d ∈ Finset.range 18, ((M d).card - 1) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    have hShared_le1 : Shared.card ≤ 1 := by
      by_contra hgt1
      rcases Finset.one_lt_card.mp (by omega : 1 < Shared.card) with ⟨v1, hv1, v2, hv2, hv12⟩
      have hv1_in := (Finset.mem_filter.mp hv1).2
      have hv2_in := (Finset.mem_filter.mp hv2).2
      simp only [Bool.and_eq_true] at hv1_in hv2_in
      have hlin := cl0_linear ⟨d1, hd1_lt⟩ ⟨d2, hd2_lt⟩ (fun h => hd12 (congrArg Fin.val h))
      let flt := (Cl₀.getD d1 []).filter (fun l =>
        (Cl₀.getD d2 []).any (fun l' => l / 2 == l' / 2))
      have hmem_flt : ∀ v, varIn Cl₀ d1 v = true → varIn Cl₀ d2 v = true →
          ∃ l ∈ flt, l / 2 = v := by
        intro v h1 h2
        rcases (List.any_eq_true).mp h1 with ⟨l, hl, hlv⟩
        rcases (List.any_eq_true).mp h2 with ⟨l', hl', hl'v⟩
        simp only [beq_iff_eq] at hlv hl'v
        refine ⟨l, List.mem_filter.mpr ⟨hl, List.any_eq_true.mpr
          ⟨l', hl', by simp [hlv, hl'v]⟩⟩, hlv⟩
      rcases hmem_flt v1 hv1_in.1 hv1_in.2 with ⟨l1, hl1, hl1v⟩
      rcases hmem_flt v2 hv2_in.1 hv2_in.2 with ⟨l2, hl2, hl2v⟩
      have hl12 : l1 ≠ l2 := fun h => hv12 (by rw [← hl1v, ← hl2v, h])
      have hpos : 0 < flt.length := List.length_pos_of_mem hl1
      have hflt_le : flt.length ≤ 1 := hlin
      have hlen1 : flt.length = 1 := by omega
      rcases List.length_eq_one_iff.mp hlen1 with ⟨x, hx⟩
      rw [hx] at hl1 hl2
      simp at hl1 hl2
      exact hl12 (hl1.trans hl2.symm)
    have hsum_le2 : ∑ v ∈ Finset.range 17, ((F v).card - 1) ≤ 2 := by
      have heq : ∑ v ∈ Finset.range 17, ((F v).card - 1) = ∑ v ∈ Shared, ((F v).card - 1) := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) hF_nonshared
      rw [heq]
      calc ∑ v ∈ Shared, ((F v).card - 1)
          ≤ ∑ _v ∈ Shared, 2 := Finset.sum_le_sum hF_shared_le2
        _ = Shared.card * 2 := by simp
        _ ≤ 1 * 2 := Nat.mul_le_mul_right 2 hShared_le1
        _ = 2 := by decide
    omega

private lemma cl0_no_fold :
    ¬ ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl₀ f ∧ Cp.length ≤ Cl₀.length + 2 := by
  rintro ⟨Cp, f, hfold, hlen⟩
  rw [cl0_len] at hlen
  rcases normalize_fold Cp f hfold with ⟨Cp', φ, hlen', hsq, hbad, hminl, honto⟩
  exact no_norm_fold Cp' φ (by omega) hsq hbad hminl honto

end PEqualNP.Outside.L_lib_26139

theorem PEqualNP.Outside.L_lib_26139 : (∃ (Cl : List (List ℕ)) (n : ℕ),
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
  n ≤ 17 ∧
  (∀ c : ℕ, c < Cl.length → (((Cl.getD c []).length = 2 ∨ (Cl.getD c []).length = 3) ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) ∧
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) ∧
  bad Cl ∧ minl Cl ∧ Cl.length = n + 1 ∧
  ¬ ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ Cl.length + 2) := by
  refine ⟨PEqualNP.Outside.L_lib_26139.Cl₀, 17, by decide, PEqualNP.Outside.L_lib_26139.cl0_vars_wf,
    PEqualNP.Outside.L_lib_26139.cl0_var_occurs, PEqualNP.Outside.L_lib_26139.cl0_bad, PEqualNP.Outside.L_lib_26139.cl0_minl,
    PEqualNP.Outside.L_lib_26139.cl0_len, PEqualNP.Outside.L_lib_26139.cl0_no_fold⟩
