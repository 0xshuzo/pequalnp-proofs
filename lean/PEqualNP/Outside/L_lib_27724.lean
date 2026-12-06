import Mathlib
import PEqualNP.Defs

-- Adapted from the local finite refutation draft by nr6.

namespace PEqualNP.Outside.L_lib_27724_aux
open Finset

private def source : List (List ℕ) :=
  [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 2, 20], [18, 8, 4], [22, 24, 14], [22, 12, 8], [18, 14, 10], [2, 8, 16], [4, 10, 12], [0, 24, 8], [4, 20, 6], [4, 16, 22], [8, 14, 20], [10, 16, 24], [20, 16, 0]]

private def orig (i : Fin 16) (p : Fin 3) : Fin 13 :=
  ⟨((source.getD i.val []).getD p.val 0 / 2) % 13, Nat.mod_lt _ (by decide)⟩

private theorem src_len : ∀ i : Fin 16, (source.getD i.val []).length = 3 := by decide +kernel
private theorem src_even : ∀ (i : Fin 16) (p : Fin 3),
    (source.getD i.val []).getD p.val 0 = 2 * (orig i p).val := by decide +kernel
private theorem src_inj : ∀ (i : Fin 16), Function.Injective (orig i) := by decide +kernel

private def NAE {α : Type} (L : Fin 3 → α) (A : α → Bool) : Prop :=
  ∃ p q, A (L p) ≠ A (L q)

private def rowOk (X : Fin 3 → Bool) : Bool :=
  (X 0 != X 1) || (X 1 != X 2)

private theorem row_iff : ∀ X : Fin 3 → Bool, rowOk X = true ↔ ∃ p q : Fin 3, X p ≠ X q := by
  decide +kernel

private def originalVar (S : List (Fin 16)) (i : ℕ) (p : Fin 3) : Fin 13 :=
  orig (S.getD i 0) p

private def pos (c : Fin 16) (v : Fin 13) : Fin 3 :=
  if orig c 0 = v then 0 else if orig c 1 = v then 1 else 2

private theorem pos_spec : ∀ c v p, orig c p = v → pos c v = p := by decide +kernel

private def fiberRows (S : List (Fin 16)) (v : Fin 13) : List ℕ :=
  (List.range S.length).filter (fun i => decide (∃ p, originalVar S i p = v))

private theorem fiber_mem {S : List (Fin 16)} {v : Fin 13} {i : ℕ} :
    i ∈ fiberRows S v ↔ i < S.length ∧ ∃ p, originalVar S i p = v := by
  simp [fiberRows]

private theorem fiber_nodup (S : List (Fin 16)) (v : Fin 13) : (fiberRows S v).Nodup :=
  (List.nodup_range).filter _

private def packParts : ℕ → List ℕ → List (List (List ℕ))
  | 0, xs => if xs.isEmpty then [[]] else []
  | _+1, [] => [[]]
  | k+1, x::xs =>
    xs.sublists.flatMap fun ys => if ys.isEmpty then [] else
      (packParts k (xs.filter (fun y => !ys.contains y))).map (fun ps => (x::ys)::ps)

private def Pack {α : Type} (key : ℕ → α) (xs : List ℕ) (ps : List (List ℕ)) : Prop :=
  (∀ g ∈ ps, ∀ x ∈ g, x ∈ xs) ∧
  (∀ x ∈ xs, ∃ g ∈ ps, x ∈ g) ∧
  (∀ g ∈ ps, ∀ x ∈ xs, ∀ y ∈ xs, key x = key y → (x ∈ g ↔ y ∈ g)) ∧
  (∀ g ∈ ps, ∀ x ∈ g, key x = key (g.headD 0))

private theorem part_complete {α : Type} [DecidableEq α] (key : ℕ → α) (n : ℕ) :
    ∀ xs : List ℕ, xs.Nodup → xs.length ≤ n →
      (∀ x ∈ xs, ∃ y ∈ xs, y ≠ x ∧ key y = key x) →
      ∃ ps ∈ packParts n xs, Pack key xs ps := by
  induction n with
  | zero =>
    intro xs _ hn _
    have he : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact ⟨[],by simp [packParts],by simp [Pack]⟩
  | succ n ih =>
    intro xs hnd hlen htwice
    cases xs with
    | nil => exact ⟨[],by simp [packParts],by simp [Pack]⟩
    | cons x xs =>
      have hx := htwice x (by simp)
      let y := xs.filter (fun z => decide (key z = key x))
      let others := xs.filter (fun z => !y.contains z)
      have inY (z : ℕ) : z ∈ y ↔ z ∈ xs ∧ key z = key x := by simp [y]
      have inO (z : ℕ) : z ∈ others ↔ z ∈ xs ∧ key z ≠ key x := by
        have hn : (!y.contains z) = true ↔ z ∉ y := by
          rw [← List.contains_iff_mem]
          cases y.contains z <;> decide
        simp only [others,List.mem_filter,hn,inY]
        tauto
      have hn : y.isEmpty = false := by
        obtain ⟨z,hz,hne,he⟩ := hx
        have hz' := (List.mem_cons.mp hz).resolve_left hne
        have h : z ∈ y := (inY _).mpr ⟨hz',he⟩
        exact List.isEmpty_eq_false_iff.mpr (fun hh => by rw [hh] at h; cases h)
      have ho (z : ℕ) (hz : z ∈ others) : ∃ t ∈ others, t ≠ z ∧ key t = key z := by
        obtain ⟨hz,hzne⟩ := (inO z).mp hz
        obtain ⟨t,ht,htne,he⟩ := htwice z (List.mem_cons_of_mem _ hz)
        have hne : key t ≠ key x := he ▸ hzne
        have ht' : t ∈ xs := (List.mem_cons.mp ht).resolve_left (fun eq => hne (congrArg key eq))
        exact ⟨t,(inO _).mpr ⟨ht',hne⟩,htne,he⟩
      have hOlen : others.length ≤ n := (List.length_filter_le _ _).trans (Nat.le_of_succ_le_succ hlen)
      obtain ⟨ps,hps,hPack⟩ := ih others ((List.nodup_cons.mp hnd).2.filter _) hOlen ho
      have has (z : ℕ) (hz : z ∈ x::xs) : z ∈ x::y ↔ key z = key x := by
        rw [List.mem_cons,inY]
        rcases List.mem_cons.mp hz with rfl | h
        · simp
        · have hne : z ≠ x := fun he => (List.nodup_cons.mp hnd).1 (he ▸ h)
          simp [hne,h]
      have hasO (z : ℕ) (hz : z ∈ x::xs) : z ∈ others ↔ key z ≠ key x := by
        rw [inO]
        rcases List.mem_cons.mp hz with rfl | h <;> simp [*]
      refine ⟨(x::y)::ps,?_ ,?_ ,?_ ,?_ ,?_⟩
      · simp only [packParts,List.mem_flatMap]
        refine ⟨y,List.mem_sublists.mpr List.filter_sublist,?_⟩
        simp only [hn,Bool.false_eq_true,ite_false]
        exact List.mem_map.mpr ⟨ps,hps,rfl⟩
      · intro g hg z hz
        rcases List.mem_cons.mp hg with rfl | hg
        · exact (List.mem_cons.mp hz).elim (fun e => e.symm ▸ List.mem_cons_self)
            (fun h => List.mem_cons_of_mem _ ((inY z).mp h).1)
        · exact List.mem_cons_of_mem _ ((inO z).mp (hPack.1 g hg z hz)).1
      · intro z hz
        by_cases he : key z = key x
        · exact ⟨x::y,by simp,(has z hz).mpr he⟩
        · obtain ⟨g,hg,h⟩ := hPack.2.1 z ((hasO z hz).mpr he)
          exact ⟨g,List.mem_cons_of_mem _ hg,h⟩
      · intro g hg a ha b hb he
        rcases List.mem_cons.mp hg with rfl | hg
        · rw [has a ha,has b hb,he]
        · by_cases h : key a = key x
          · have h₁ : a ∉ others := fun ha => ((inO _).mp ha).2 h
            have h₂ : b ∉ others := fun hb => ((inO _).mp hb).2 (he.symm.trans h)
            exact ⟨fun hx => (h₁ (hPack.1 g hg _ hx)).elim,fun hx => (h₂ (hPack.1 g hg _ hx)).elim⟩
          · exact hPack.2.2.1 g hg a ((hasO a ha).mpr h) b ((hasO b hb).mpr (he ▸ h)) he
      · intro g hg a ha
        rcases List.mem_cons.mp hg with rfl | hg
        · change key a = key x
          exact (List.mem_cons.mp ha).elim (fun e => congrArg key e) (fun h => ((inY _).mp h).2)
        · exact hPack.2.2.2 g hg a ha

private theorem pack_limit {α : Type} [DecidableEq α] {key : ℕ → α} {xs : List ℕ} {ps : List (List ℕ)}
    (hp : Pack key xs ps) : ((xs.map key).toFinset).card ≤ ps.length := by
  have hsub : (xs.map key).toFinset ⊆ (ps.map (fun g => key (g.headD 0))).toFinset := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    obtain ⟨g,hg,hxg⟩ := hp.2.1 x hx
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g,hg,(hp.2.2.2 g hg x hxg).symm⟩)
  exact (card_le_card hsub).trans ((List.toFinset_card_le _).trans_eq (List.length_map _))

private abbrev Witness := ℕ × List (Fin 16) × List (Fin 16)

private def touches (S : List (Fin 16)) (g : List ℕ) (c : List (Fin 16)) : Bool :=
  g.any (fun i => c.contains (S.getD i 0))

private def selection (S : List (Fin 16)) (P : List (List ℕ)) (w : Witness) (i : ℕ) :=
  touches S ((P.find? (fun g => g.contains i)).getD []) w.2.1

private def forPart (S : List (Fin 16)) (v : Fin 13) (P : List (List ℕ))
    (w : Witness) (i : ℕ) (u : Fin 13) : Bool :=
  if u = v then selection S P w i else w.1.testBit u.val

private def passes (S : List (Fin 16)) (P : List (List ℕ)) (w : Witness) : Bool :=
  P.all (fun g => !(touches S g w.2.1 && touches S g w.2.2))

private theorem forPart_eq {S : List (Fin 16)} {v : Fin 13} {P : List (List ℕ)} {w : Witness}
    {i j : ℕ} {u : Fin 13}
    (h : ∀ g ∈ P, i ∈ g ↔ j ∈ g) : forPart S v P w i u = forPart S v P w j u := by
  unfold forPart selection
  split
  · have he : P.find? (fun g => g.contains i) = P.find? (fun g => g.contains j) := by
      induction P with
      | nil => rfl
      | cons g ps ih =>
        have hh : g.contains i = g.contains j := by
          apply Bool.eq_iff_iff.mpr
          simpa only [List.contains_iff_mem] using h g (by simp)
        simp only [List.find?_cons,hh]
        split
        · rfl
        · exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    rw [he]
  · rfl

private def witnesses (v : Fin 13) : List Witness := ([[(182, [15], [0]), (3238, [10], [0])], [(181, [3], [0]), (404, [3], [8]), (3237, [8], [0])], [(921, [9], [4]), (2219, [4], [0]), (2227, [11], [0]), (2865, [11], [4, 12]), (2953, [9], [12]), (3376, [0], [12])], [(2227, [11], [1])], [(909, [6], [4]), (2219, [4], [1]), (2857, [13], [1]), (2889, [13], [6]), (3235, [4], [13]), (3237, [8], [13]), (3238, [10], [13]), (3362, [4, 10], [8]), (3681, [8], [6])], [(2763, [14], [7]), (2841, [9], [1]), (2953, [9], [7])], [(909, [6], [2]), (921, [9], [2]), (2841, [9], [6])], [(857, [5], [2]), (1332, [5], [13]), (2667, [13], [7]), (2889, [13], [2])], [(182, [15], [8]), (2701, [8, 14], [12]), (2763, [14], [2]), (3121, [2], [15]), (3122, [2], [8]), (3124, [2], [12])], [(404, [3], [4]), (2219, [4], [7])], [(181, [3], [13]), (182, [15], [13]), (2227, [11], [13]), (2865, [11], [15])], [(857, [5], [6]), (909, [6], [12]), (1332, [5], [12])], [(857, [5], [10]), (1332, [5], [14])]] : List (List Witness)).getD v.val []

private theorem witness_good : ∀ (v : Fin 13) (i : Fin (witnesses v).length) (c : Fin 16) (b : Bool),
    let w := (witnesses v).getD i.val (0,[],[])
    (w.2.1.contains c = true → b = true) → (w.2.2.contains c = true → b = false) →
    rowOk (fun p => if orig c p = v then b else w.1.testBit (orig c p).val) = true := by decide +kernel

private theorem witness_pos : ∀ (v : Fin 13) (i : Fin (witnesses v).length) (c : Fin 16),
    let w := (witnesses v).getD i.val (0,[],[])
    (w.2.1.contains c = true ∨ w.2.2.contains c = true) → ∃ p, orig c p = v := by decide +kernel

private theorem passes_good {K : ℕ} {S : List (Fin 16)} {v : Fin 13} {key : ℕ → Fin K}
    {P : List (List ℕ)} {w : Witness} (hP : Pack key (fiberRows S v) P)
    (hw : w ∈ witnesses v) (h : passes S P w = true) (j : ℕ) (hj : j < S.length) :
    rowOk (fun p => forPart S v P w j (originalVar S j p)) = true := by
  obtain ⟨i,hi,hwi⟩ := List.mem_iff_getElem.mp hw
  have he : (witnesses v).getD i (0,[],[]) = w := by rwa [List.getD_eq_getElem _ _ hi]
  have keySpec (hc : w.2.1.contains (S.getD j 0) = true ∨ w.2.2.contains (S.getD j 0) = true) :
      ∃ g, P.find? (fun g => g.contains j) = some g ∧ g ∈ P ∧ j ∈ g := by
    have hx : ∃ p, orig (S.getD j 0) p = v := witness_pos v ⟨i,hi⟩ _ (by rwa [he])
    obtain ⟨g,hg,hjg⟩ := hP.2.1 j (fiber_mem.mpr ⟨hj,hx⟩)
    cases hF : P.find? (fun g => g.contains j) with
    | none =>
      have hno := List.find?_eq_none.mp hF g hg
      have hyes : g.contains j = true := List.contains_iff_mem.mpr hjg
      rw [hyes] at hno
      simp at hno
    | some g =>
      have hy : g.contains j = true := List.find?_some (p := fun ys : List ℕ => ys.contains j) hF
      exact ⟨g,rfl,List.mem_of_find?_eq_some hF,List.contains_iff_mem.mp hy⟩
  have hTrue (hT : w.2.1.contains (S.getD j 0) = true) : selection S P w j = true := by
    obtain ⟨g,hg,_,hjg⟩ := keySpec (Or.inl hT)
    simp only [selection,hg,Option.getD_some]
    exact List.any_eq_true.mpr ⟨j,hjg,hT⟩
  have hFalse (hF : w.2.2.contains (S.getD j 0) = true) : selection S P w j = false := by
    obtain ⟨g,hg,hgP,hjg⟩ := keySpec (Or.inr hF)
    have ha := List.all_eq_true.mp h g hgP
    have he : touches S g w.2.2 = true := List.any_eq_true.mpr ⟨j,hjg,hF⟩
    rw [selection,hg]
    simpa only [Option.getD_some, he,Bool.and_true,Bool.not_eq_true'] using ha
  have hgood := witness_good v ⟨i,hi⟩ (S.getD j 0) (selection S P w j)
  rw [he] at hgood
  exact hgood hTrue hFalse

private def upper (S : List (Fin 16)) (v : Fin 13) : ℕ :=
  ((packParts (fiberRows S v).length (fiberRows S v)).filter
      (fun P => !(witnesses v).any (passes S P))).foldr (fun P z => max P.length z) 0

private theorem le_fold_bound (P : List (List ℕ)) (L : List (List (List ℕ))) (h : P ∈ L) :
    P.length ≤ L.foldr (fun K z => max K.length z) 0 := by
  induction L with
  | nil => simp at h
  | cons K L ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private def stdRows (extra : List (Fin 16)) := List.finRange 16 ++ extra

private theorem pack_sub (n : ℕ) : ∀ {xs : List ℕ} {P}, P ∈ packParts n xs → ∀ g ∈ P, ∀ i ∈ g, i ∈ xs := by
  induction n with
  | zero =>
    intro xs P h
    cases xs <;> simp_all [packParts]
  | succ n ih =>
    intro xs P h
    cases xs with
    | nil =>
      obtain rfl : P = [] := by simpa [packParts] using h
      simp
    | cons a xs =>
      obtain ⟨ys,hs,hP⟩ := List.mem_flatMap.mp h
      by_cases he : ys.isEmpty = true
      · simp [he] at hP
      · have hh : ys.isEmpty = false := Bool.eq_false_iff.mpr he
        rw [if_neg he] at hP
        obtain ⟨ps,hps,rfl⟩ := List.mem_map.mp hP
        intro g hg i hi
        rcases List.mem_cons.mp hg with rfl | hg
        · rcases List.mem_cons.mp hi with rfl | hi
          · simp
          · exact List.mem_cons_of_mem _ ((List.mem_sublists.mp hs).subset hi)
        · exact List.mem_cons_of_mem _ (List.mem_filter.mp (ih hps g hg i hi)).1

private theorem local_any {α : Type} {L : List α} {f g : α → Bool}
    (h : ∀ x ∈ L, f x = g x) : L.any f = L.any g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, h x (by simp), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem local_all {α : Type} {L : List α} {f g : α → Bool}
    (h : ∀ x ∈ L, f x = g x) : L.all f = L.all g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x (by simp), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem upper_congr (S T : List (Fin 16)) (v : Fin 13)
    (hs : fiberRows S v = fiberRows T v)
    (hv : ∀ i ∈ fiberRows T v, S.getD i 0 = T.getD i 0) :
    upper S v = upper T v := by
  unfold upper
  rw [hs]
  congr 1
  apply List.filter_congr
  intro P hP
  apply congrArg Bool.not
  apply local_any
  intro w _
  unfold passes
  apply local_all
  intro g hg
  have he (xs : List (Fin 16)) : touches S g xs = touches T g xs := by
    unfold touches
    apply local_any
    intro i hi
    rw [hv i (pack_sub _ hP g hg i hi)]
  simp only [he]

private def active (v : Fin 13) (a : Fin 16) : Bool := decide (∃ p, orig a p = v)

private def opts (v : Fin 13) : List (Fin 16) :=
  ((List.finRange 16).find? (fun a => !active v a)).getD 0 :: (List.finRange 16).filter (active v)

private def idx (v : Fin 13) (a : Fin 16) : Fin (opts v).length :=
  ⟨((opts v).idxOf a) % (opts v).length, Nat.mod_lt _ (by simp [opts])⟩

private def turn (v : Fin 13) (i : Fin (opts v).length) := (opts v).getD i.val 0

private theorem idx_spec : ∀ v a,
    active v (turn v (idx v a)) = active v a ∧
      (active v a = true → turn v (idx v a) = a) := by decide +kernel

private theorem upper_clip (a b : Fin 16) (v : Fin 13) :
    upper (stdRows [a,b]) v = upper (stdRows [turn v (idx v a),turn v (idx v b)]) v := by
  let S := stdRows [a,b]
  let T := stdRows [turn v (idx v a),turn v (idx v b)]
  have hS : S.length = 18 := by simp [S,stdRows]
  have hT : T.length = 18 := by simp [T,stdRows]
  have data (i : ℕ) (hi : i < 18) :
      active v (S.getD i 0) = active v (T.getD i 0) ∧
        (active v (S.getD i 0) = true → S.getD i 0 = T.getD i 0) := by
    by_cases h : i < 16
    · have h' : i < (List.finRange 16).length := by simpa
      have eq : S.getD i 0 = T.getD i 0 := by
        change (List.finRange 16 ++ [a,b]).getD i 0 = (List.finRange 16 ++ _).getD i 0
        rw [List.getD_append _ _ _ _ h',List.getD_append _ _ _ _ h']
      exact ⟨congrArg (active v) eq,fun _ => eq⟩
    · have he : i = 16 ∨ i = 17 := by omega
      rcases he with rfl | rfl
      · exact ⟨(idx_spec v a).1.symm,fun h => ((idx_spec v a).2 h).symm⟩
      · exact ⟨(idx_spec v b).1.symm,fun h => ((idx_spec v b).2 h).symm⟩
  apply upper_congr S T v
  · unfold fiberRows
    rw [hS,hT]
    apply List.filter_congr
    intro i hi
    exact (data i (List.mem_range.mp hi)).1
  · intro i hi
    obtain ⟨hlt,hv⟩ := fiber_mem.mp hi
    have h := data i (hT ▸ hlt)
    exact h.2 (h.1.symm ▸ (decide_eq_true hv : active v (T.getD i 0) = true))

private theorem checked0 : (∑ v : Fin 13, upper (stdRows []) v) < 16 := by decide +kernel

private theorem checked1 : ∀ a : Fin 16, (∑ v : Fin 13, upper (stdRows [a]) v) < 17 := by decide +kernel

private def caps : List (List ℕ) := [[2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1], [3, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1], [2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

private def cap (v : Fin 13) (a b : Fin 16) : ℕ :=
  let row := caps.getD v.val []
  if active v a then if active v b then row.getD 0 0 else row.getD (a.val+1) 0
  else if active v b then row.getD (b.val+1) 0 else 1

private theorem cap_clip : ∀ v a b, cap v (turn v (idx v a)) (turn v (idx v b)) = cap v a b := by decide +kernel


private theorem chk0 : ∀ i j : Fin (opts 0).length, upper (stdRows [turn 0 i,turn 0 j]) 0 ≤ cap 0 (turn 0 i) (turn 0 j) := by decide +kernel

private theorem chk1 : ∀ i j : Fin (opts 1).length, upper (stdRows [turn 1 i,turn 1 j]) 1 ≤ cap 1 (turn 1 i) (turn 1 j) := by decide +kernel

private theorem chk2 : ∀ i j : Fin (opts 2).length, upper (stdRows [turn 2 i,turn 2 j]) 2 ≤ cap 2 (turn 2 i) (turn 2 j) := by decide +kernel

private theorem chk3 : ∀ i j : Fin (opts 3).length, upper (stdRows [turn 3 i,turn 3 j]) 3 ≤ cap 3 (turn 3 i) (turn 3 j) := by decide +kernel

private theorem chk4_0 : ∀ j : Fin (opts 4).length,
    upper (stdRows [turn 4 ⟨0,by decide +kernel⟩,turn 4 j]) 4 ≤
      cap 4 (turn 4 ⟨0,by decide +kernel⟩) (turn 4 j) := by
  decide +kernel

private theorem chk4_1 : ∀ j : Fin (opts 4).length,
    upper (stdRows [turn 4 ⟨1,by decide +kernel⟩,turn 4 j]) 4 ≤
      cap 4 (turn 4 ⟨1,by decide +kernel⟩) (turn 4 j) := by
  decide +kernel

private theorem chk4_2 : ∀ j : Fin (opts 4).length,
    upper (stdRows [turn 4 ⟨2,by decide +kernel⟩,turn 4 j]) 4 ≤
      cap 4 (turn 4 ⟨2,by decide +kernel⟩) (turn 4 j) := by
  decide +kernel

private theorem chk4_3 : ∀ j : Fin (opts 4).length,
    upper (stdRows [turn 4 ⟨3,by decide +kernel⟩,turn 4 j]) 4 ≤
      cap 4 (turn 4 ⟨3,by decide +kernel⟩) (turn 4 j) := by
  decide +kernel

private theorem chk4_4 : ∀ j : Fin (opts 4).length,
    upper (stdRows [turn 4 ⟨4,by decide +kernel⟩,turn 4 j]) 4 ≤
      cap 4 (turn 4 ⟨4,by decide +kernel⟩) (turn 4 j) := by
  decide +kernel

private theorem chk4_5 : ∀ j : Fin (opts 4).length,
    upper (stdRows [turn 4 ⟨5,by decide +kernel⟩,turn 4 j]) 4 ≤
      cap 4 (turn 4 ⟨5,by decide +kernel⟩) (turn 4 j) := by
  decide +kernel

private theorem chk4_6 : ∀ j : Fin (opts 4).length,
    upper (stdRows [turn 4 ⟨6,by decide +kernel⟩,turn 4 j]) 4 ≤
      cap 4 (turn 4 ⟨6,by decide +kernel⟩) (turn 4 j) := by
  decide +kernel

private theorem chk4 (i : Fin (opts 4).length) : ∀ j : Fin (opts 4).length,
    upper (stdRows [turn 4 i,turn 4 j]) 4 ≤ cap 4 (turn 4 i) (turn 4 j) := by
  fin_cases i
  · exact chk4_0
  · exact chk4_1
  · exact chk4_2
  · exact chk4_3
  · exact chk4_4
  · exact chk4_5
  · exact chk4_6

private theorem chk5 : ∀ i j : Fin (opts 5).length, upper (stdRows [turn 5 i,turn 5 j]) 5 ≤ cap 5 (turn 5 i) (turn 5 j) := by decide +kernel

private theorem chk6 : ∀ i j : Fin (opts 6).length, upper (stdRows [turn 6 i,turn 6 j]) 6 ≤ cap 6 (turn 6 i) (turn 6 j) := by decide +kernel

private theorem chk7 : ∀ i j : Fin (opts 7).length, upper (stdRows [turn 7 i,turn 7 j]) 7 ≤ cap 7 (turn 7 i) (turn 7 j) := by decide +kernel

private theorem chk8 : ∀ i j : Fin (opts 8).length, upper (stdRows [turn 8 i,turn 8 j]) 8 ≤ cap 8 (turn 8 i) (turn 8 j) := by decide +kernel

private theorem chk9 : ∀ i j : Fin (opts 9).length, upper (stdRows [turn 9 i,turn 9 j]) 9 ≤ cap 9 (turn 9 i) (turn 9 j) := by decide +kernel

private theorem chk10 : ∀ i j : Fin (opts 10).length, upper (stdRows [turn 10 i,turn 10 j]) 10 ≤ cap 10 (turn 10 i) (turn 10 j) := by decide +kernel

private theorem chk11 : ∀ i j : Fin (opts 11).length, upper (stdRows [turn 11 i,turn 11 j]) 11 ≤ cap 11 (turn 11 i) (turn 11 j) := by decide +kernel

private theorem chk12 : ∀ i j : Fin (opts 12).length, upper (stdRows [turn 12 i,turn 12 j]) 12 ≤ cap 12 (turn 12 i) (turn 12 j) := by decide +kernel

private theorem cert (v : Fin 13) : ∀ i j : Fin (opts v).length, upper (stdRows [turn v i,turn v j]) v ≤ cap v (turn v i) (turn v j) := by
  fin_cases v
  · exact chk0
  · exact chk1
  · exact chk2
  · exact chk3
  · exact chk4
  · exact chk5
  · exact chk6
  · exact chk7
  · exact chk8
  · exact chk9
  · exact chk10
  · exact chk11
  · exact chk12

private theorem capsum : ∀ a b : Fin 16, (∑ v : Fin 13, cap v a b) < 18 := by decide +kernel

private theorem checked2 (a b : Fin 16) : (∑ v : Fin 13, upper (stdRows [a,b]) v) < 18 := by
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) (capsum a b)
  intro v _
  rw [upper_clip,← cap_clip v a b]
  exact cert v (idx v a) (idx v b)

private theorem doubleOcc {K : ℕ} {S : List (Fin 16)} {L : ℕ → Fin 3 → Fin K}
    {o : Fin K → Fin 13}
    (hproj : ∀ i < S.length, ∀ p, o (L i p) = originalVar S i p)
    (hbad : ¬∃ B, ∀ i < S.length, NAE (L i) B)
    (hmin : ∀ i < S.length, ∃ B, ∀ j < S.length, j ≠ i → NAE (L j) B)
    (i : ℕ) (hi : i < S.length) (p : Fin 3) :
    ∃ j < S.length, j ≠ i ∧ ∃ q, L j q = L i p := by
  classical
  by_contra! h
  obtain ⟨B,hB⟩ := hmin i hi
  let q : Fin 3 := if p = 0 then 1 else 0
  have hpq : q ≠ p := by
    dsimp [q]
    split_ifs with hh
    · subst p
      decide
    · exact Ne.symm hh
  have hne : L i q ≠ L i p := by
    intro he
    apply hpq
    apply src_inj (S.getD i 0)
    change originalVar S i q = originalVar S i p
    rw [← hproj i hi q,← hproj i hi p,he]
  let A (z : Fin K) := if z = L i p then !(B (L i q)) else B z
  apply hbad
  refine ⟨A,fun j hj => ?_⟩
  by_cases he : j = i
  · subst j
    refine ⟨p,q,?_⟩
    simp only [A,if_pos rfl,if_neg hne]
    cases B (L i q) <;> decide
  · obtain ⟨a,b,hne⟩ := hB j hj he
    exact ⟨a,b,by simpa [A,h j hj he a,h j hj he b] using hne⟩

private theorem enough {K : ℕ} (S : List (Fin 16)) (L : ℕ → Fin 3 → Fin K) (o : Fin K → Fin 13)
    (hproj : ∀ i < S.length, ∀ p, o (L i p) = originalVar S i p)
    (hocc : ∀ x, ∃ i < S.length, ∃ p, L i p = x)
    (hbad : ¬∃ B, ∀ i < S.length, NAE (L i) B)
    (hmin : ∀ i < S.length, ∃ B, ∀ j < S.length, j ≠ i → NAE (L j) B) :
    K ≤ ∑ v : Fin 13, upper S v := by
  classical
  let F (v : Fin 13) := (univ : Finset (Fin K)).filter (fun x => o x = v)
  have hcard : K = ∑ v : Fin 13, (F v).card := by
    simpa [F] using (Finset.card_eq_sum_card_fiberwise (f := o) (s := univ) (t := univ) (by simp))
  rw [hcard]
  apply sum_le_sum
  intro v _
  let xs := fiberRows S v
  let key (i : ℕ) := L i (pos (S.getD i 0) v)
  have key_eq (i : ℕ) (p : Fin 3) (h : originalVar S i p = v) : key i = L i p := by
    exact congrArg (L i) (pos_spec _ _ _ h)
  have splitDistinct (i : ℕ) (hi : i ∈ xs) : ∃ j ∈ xs, j ≠ i ∧ key j = key i := by
    obtain ⟨hi,⟨p,hp⟩⟩ := fiber_mem.mp hi
    obtain ⟨j,hj,hji,q,hq⟩ := doubleOcc hproj hbad hmin i hi p
    have hq' : originalVar S j q = v := (hproj j hj q).symm.trans ((congrArg o hq).trans ((hproj i hi p).trans hp))
    exact ⟨j,fiber_mem.mpr ⟨hj,q,hq'⟩,hji,by rw [key_eq _ _ hp,key_eq _ _ hq',hq]⟩
  obtain ⟨P,hP,hPack⟩ := part_complete key xs.length xs (fiber_nodup S v) le_rfl splitDistinct
  have hsub : F v ⊆ (xs.map key).toFinset := by
    intro x hx
    have hv := (mem_filter.mp hx).2
    obtain ⟨i,hi,p,hp⟩ := hocc x
    have he : originalVar S i p = v := (hproj i hi p).symm.trans ((congrArg o hp).trans hv)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,fiber_mem.mpr ⟨hi,p,he⟩,(key_eq _ _ he).trans hp⟩)
  have rejects : (witnesses v).any (passes S P) = false := by
    by_contra! ht
    have ht' : (witnesses v).any (passes S P) = true := Bool.eq_true_of_ne_false ht
    obtain ⟨w,hw,hm⟩ := List.any_eq_true.mp ht'
    have hex (x : Fin K) : ∃ i, i < S.length ∧ ∃ p, L i p = x := hocc x
    let i (x : Fin K) := Classical.choose (hex x)
    let p (x : Fin K) := Classical.choose ((Classical.choose_spec (hex x)).2)
    have hi (x : Fin K) : i x < S.length := (Classical.choose_spec (hex x)).1
    have dip (x : Fin K) : L (i x) (p x) = x := Classical.choose_spec ((Classical.choose_spec (hex x)).2)
    let b (x : Fin K) := forPart S v P w (i x) (o x)
    have bval (j : ℕ) (hj : j < S.length) (a : Fin 3) :
        b (L j a) = forPart S v P w j (originalVar S j a) := by
      let x := L j a
      have hp : originalVar S (i x) (p x) = o x :=
        (hproj (i x) (hi x) (p x)).symm.trans (congrArg o (dip x))
      have ha : originalVar S j a = o x := (hproj j hj a).symm
      change forPart S v P w (i x) (o x) = forPart S v P w j (originalVar S j a)
      rw [ha]
      by_cases hx : o x = v
      · have hiX : i x ∈ xs := fiber_mem.mpr ⟨hi x, p x, hp.trans hx⟩
        have hjX : j ∈ xs := fiber_mem.mpr ⟨hj,a,ha.trans hx⟩
        have hkey : key (i x) = key j := by
          rw [key_eq _ _ (hp.trans hx), key_eq _ _ (ha.trans hx), dip x]
        exact forPart_eq (fun g hg => hPack.2.2.1 g hg _ hiX _ hjX hkey)
      · simp [forPart,hx]
    apply hbad
    refine ⟨b,fun j hj => ?_⟩
    have hb := passes_good hPack hw hm j hj
    obtain ⟨a,d,he⟩ := (row_iff _).mp hb
    exact ⟨a,d,by rwa [bval _ hj _,bval _ hj _]⟩
  have hP' : P ∈ (packParts xs.length xs).filter (fun P => !(witnesses v).any (passes S P)) :=
    List.mem_filter.mpr ⟨hP,by rw [rejects]; rfl⟩
  exact (card_le_card hsub).trans ((pack_limit hPack).trans (le_fold_bound _ _ hP'))

private theorem count_standard (extra : List (Fin 16)) (h : extra.length ≤ 2) :
    (∑ v : Fin 13, upper (stdRows extra) v) < (stdRows extra).length := by
  rcases extra with _ | ⟨a, _ | ⟨b, _ | ⟨c, extra⟩⟩⟩
  · simpa [stdRows] using checked0
  · simpa [stdRows] using checked1 a
  · simpa [stdRows] using checked2 a b
  · simp at h

private theorem renameRows {K : ℕ} (src : Fin K → Fin 16) (hsrc : Function.Surjective src)
    (hK : K ≤ 18) :
    ∃ (extra : List (Fin 16)) (enum : List (Fin K)), enum.length = K ∧ extra.length ≤ 2 ∧
      enum.map src = stdRows extra ∧ ∀ i : Fin K, i ∈ enum := by
  classical
  choose reps hrep using hsrc
  let E : Fin 16 ↪ Fin K := ⟨reps,fun a b h => by simpa [hrep] using congrArg src h⟩
  let P := (univ : Finset (Fin 16)).map E
  let rest := ((univ : Finset (Fin K)) \ P).toList
  let fixed := List.ofFn reps
  let enum := fixed ++ rest
  have hp : P.card = 16 := by simp [P]
  have hrest : rest.length = K - 16 := by
    rw [show rest.length = ((univ : Finset (Fin K)) \ P).card by simp [rest],card_sdiff_of_subset (subset_univ P),hp]
    simp
  have h16 : 16 ≤ K := by have h := card_le_card (subset_univ P); simpa [hp] using h
  have he : enum.length = K := by simp [enum,fixed,hrest]; omega
  refine ⟨rest.map src,enum,he,by simp [hrest]; omega,?_ ,?_⟩
  · simp only [enum,List.map_append,stdRows]
    have hf : fixed.map src = List.finRange 16 := by
      rw [show fixed = List.ofFn reps by rfl,List.map_ofFn]
      exact congrArg List.ofFn (funext hrep)
    rw [hf]
  · intro i
    by_cases hi : i ∈ P
    · obtain ⟨j,_,hj⟩ := mem_map.mp hi
      exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,hj⟩)
    · exact List.mem_append_right _ (by simp [rest,hi])

private def litImage (f : ℕ → ℕ) (l : ℕ) :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private theorem img_info (f : ℕ → ℕ) (l v : ℕ) (h : litImage f l = 2*v) :
    f (l / 2) / 2 = v ∧ l % 2 = f (l / 2) % 2 := by
  unfold litImage at h
  omega

private def deleteMasks : List ℕ := [183, 2235, 969, 181, 916, 857, 909, 2731, 406, 921, 3238, 2227, 2957, 1204, 2763, 182]

private theorem delete_check (a : Fin 16) : ∀ i : Fin 16, i ≠ a →
    rowOk (fun p => (deleteMasks.getD a.val 0).testBit (orig i p).val) = true := by
  have h : ∀ a i : Fin 16, i ≠ a →
      rowOk (fun p => (deleteMasks.getD a.val 0).testBit (orig i p).val) = true := by decide +kernel
  exact h a

private def naeL (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

private theorem noShortFold (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hbd : ∀ c < Cp.length, ∀ p < (Cp.getD c []).length, (Cp.getD c []).getD p 0 / 2 < Cp.length)
    (hvar : ∀ v < Cp.length, ∃ c < Cp.length, ∃ p < (Cp.getD c []).length, (Cp.getD c []).getD p 0 / 2 = v)
    (hbad : ¬∃ A, ∀ c < Cp.length, naeL Cp A c)
    (hmin : ∀ c < Cp.length, ∃ A, ∀ d < Cp.length, d ≠ c → naeL Cp A d)
    (hmap : ∀ c < Cp.length, ∃ d < source.length, (Cp.getD c []).map (litImage f) = source.getD d [])
    (hle : Cp.length ≤ 18) : False := by
  classical
  let K := Cp.length
  have hK : 0 < K := by
    by_contra! hn
    exact hbad ⟨fun _ => false,fun c hc => (by omega : False).elim⟩
  let defi : Fin K := ⟨0,hK⟩
  have h (c : Fin K) : ∃ d : Fin 16, (Cp.getD c.val []).map (litImage f) = source.getD d.val [] := by
    obtain ⟨d,hd,h⟩ := hmap c.val c.isLt
    exact ⟨⟨d,hd⟩,h⟩
  choose src hsrc using h
  have llen (c : Fin K) : (Cp.getD c.val []).length = 3 := by
    simpa only [List.length_map,src_len] using congrArg List.length (hsrc c)
  let l (c : Fin K) (p : Fin 3) := (Cp.getD c.val []).getD p.val 0
  let L (c : Fin K) (p : Fin 3) : Fin K := ⟨l c p / 2,hbd c.val c.isLt p.val (by rw [llen]; exact p.isLt)⟩
  have li (c : Fin K) (p : Fin 3) :
      f (L c p).val / 2 = (orig (src c) p).val ∧ l c p % 2 = f (L c p).val % 2 := by
    have hP : p.val < (Cp.getD c.val []).length := by rw [llen]; exact p.isLt
    have hp' : p.val < ((Cp.getD c.val []).map (litImage f)).length := by simpa
    have hl := congrArg (fun row : List ℕ => row.getD p.val 0) (hsrc c)
    change ((Cp.getD c.val []).map (litImage f)).getD p.val 0 = (source.getD (src c).val []).getD p.val 0 at hl
    rw [List.getD_eq_getElem _ _ hp',List.getElem_map,← List.getD_eq_getElem _ _ hP,src_even] at hl
    exact img_info f (l c p) _ hl
  have allvars (x : Fin K) : ∃ (c : Fin K) (p : Fin 3), L c p = x := by
    obtain ⟨c,hc,p,hp,h⟩ := hvar x.val x.isLt
    let ci : Fin K := ⟨c,hc⟩
    have hp' : p < 3 := by change p < (Cp.getD ci.val []).length at hp; rwa [llen] at hp
    exact ⟨ci,⟨p,hp'⟩,Fin.ext h⟩
  have hfb (x : Fin K) : f x.val / 2 < 13 := by
    obtain ⟨c,p,rfl⟩ := allvars x
    rw [(li c p).1]
    exact (orig (src c) p).isLt
  let o (x : Fin K) : Fin 13 := ⟨f x.val / 2,hfb x⟩
  have hproj (c : Fin K) (p : Fin 3) : o (L c p) = orig (src c) p := Fin.ext (li c p).1
  let T (B : Fin K → Bool) (x : ℕ) : Bool :=
    (if hx : x < K then B ⟨x,hx⟩ else false) != (f x % 2 == 1)
  have flip (b c : Bool) : ((b != c) != c) = b := by cases b <;> cases c <;> decide
  have Tval (B : Fin K → Bool) (c : Fin K) (p : Fin 3) :
      (T B (l c p / 2) != (l c p % 2 == 1)) = B (L c p) := by
    have hb : l c p / 2 < K := (L c p).isLt
    have hpar : l c p % 2 = f (l c p / 2) % 2 := (li c p).2
    simp only [T,dif_pos hb,hpar,flip]
    rfl
  have reflect (B : Fin K → Bool) (c : Fin K) : NAE (L c) B → naeL Cp (T B) c.val := by
    rintro ⟨p,q,h⟩
    refine ⟨p.val,by rw [llen]; exact p.isLt,q.val,by rw [llen]; exact q.isLt,?_⟩
    exact fun he => h ((Tval B c p).symm ▸ (Tval B c q).symm ▸ he)
  have unsat : ¬∃ B, ∀ c : Fin K, NAE (L c) B :=
    fun ⟨B,hB⟩ => hbad ⟨T B,fun c hc => reflect B ⟨c,hc⟩ (hB ⟨c,hc⟩)⟩
  have small (c : Fin K) : ∃ B, ∀ d : Fin K, d ≠ c → NAE (L d) B := by
    obtain ⟨A,hA⟩ := hmin c.val c.isLt
    let B (x : Fin K) := A x.val != (f x.val % 2 == 1)
    refine ⟨B,fun d hd => ?_⟩
    obtain ⟨p,hp,q,hq,h⟩ := hA d.val d.isLt (fun h => hd (Fin.ext h))
    let P : Fin 3 := ⟨p,by change p < (Cp.getD d.val []).length at hp; rwa [llen] at hp⟩
    let Q : Fin 3 := ⟨q,by change q < (Cp.getD d.val []).length at hq; rwa [llen] at hq⟩
    refine ⟨P,Q,?_⟩
    change (A (l d P / 2) != (l d P % 2 == 1)) ≠ (A (l d Q / 2) != (l d Q % 2 == 1)) at h
    simpa only [(li d P).2,(li d Q).2] using h
  have srcOnto : Function.Surjective src := by
    intro a
    by_contra! ha
    apply unsat
    let b (v : Fin 13) := (deleteMasks.getD a.val 0).testBit v.val
    refine ⟨b ∘ o,fun i => ?_⟩
    obtain ⟨p,q,hpq⟩ := (row_iff _).mp (delete_check a (src i) (ha i))
    exact ⟨p,q,by simpa only [Function.comp_apply,hproj] using hpq⟩
  obtain ⟨extra,es,he,he2,hrows,hAll⟩ := renameRows src srcOnto hle
  let S := stdRows extra
  have hlen : S.length = K := by dsimp only [S]; rw [← hrows,List.length_map,he]
  let e (i : ℕ) := es.getD i defi
  have eMap (i : ℕ) : i < S.length → src (e i) = S.getD i 0 := by
    intro hi
    have h' : i < es.length := by omega
    have h'' : (es.map src).getD i 0 = src (es.getD i defi) := by
      rw [List.getD_eq_getElem _ _ (by simp; exact h'), List.getElem_map, List.getD_eq_getElem _ _ h']
    rw [hrows] at h''
    exact h''.symm
  have esurj (x : Fin K) : ∃ i < S.length, e i = x := by
    obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp (hAll x)
    exact ⟨i,by omega,by dsimp only [e]; rwa [List.getD_eq_getElem _ _ hi]⟩
  have eInj (i j : ℕ) (hi : i < S.length) (hj : j < S.length) (h : e i = e j) : i = j := by
    have hsurf : Function.Surjective (fun i : Fin K => e i.val) := by
      intro x
      obtain ⟨i,hi,he⟩ := esurj x
      exact ⟨⟨i,by omega⟩,he⟩
    have inj : Function.Injective (fun i : Fin K => e i.val) := Finite.injective_iff_surjective.mpr hsurf
    exact congrArg Fin.val (inj (a₁ := ⟨i,by omega⟩) (a₂ := ⟨j,by omega⟩) h)
  let L' i := L (e i)
  have lb : K ≤ ∑ v : Fin 13, upper S v := by
    apply enough S L' o
    · intro i hi p
      exact (hproj (e i) p).trans (congrArg (fun c => orig c p) (eMap i hi))
    · intro x
      obtain ⟨c,p,h⟩ := allvars x
      obtain ⟨i,hi,he⟩ := esurj c
      exact ⟨i,hi,p,by dsimp only [L']; rwa [he]⟩
    · rintro ⟨B,hB⟩
      apply unsat
      refine ⟨B,fun c => ?_⟩
      obtain ⟨i,hi,he⟩ := esurj c
      simpa only [L',he] using hB i hi
    · intro i hi
      obtain ⟨B,hB⟩ := small (e i)
      exact ⟨B,fun j hj hne => hB (e j) (fun h => hne (eInj j i hj hi h))⟩
  exact (not_lt_of_ge lb) (hlen ▸ count_standard extra he2)

end PEqualNP.Outside.L_lib_27724_aux

theorem PEqualNP.Outside.L_lib_27724 :
    ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 2, 20], [18, 8, 4], [22, 24, 14], [22, 12, 8], [18, 14, 10], [2, 8, 16], [4, 10, 12], [0, 24, 8], [4, 20, 6], [4, 16, 22], [8, 14, 20], [10, 16, 24], [20, 16, 0]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 18) := by
  open L_lib_27724_aux in
  intro h
  obtain ⟨Cp,f,hfold,hlen⟩ := h source rfl
  obtain ⟨hsq,hbad,hmin,hmap⟩ := hfold
  obtain ⟨hb,hv⟩ := hsq
  exact noShortFold Cp f hb hv hbad hmin hmap hlen
