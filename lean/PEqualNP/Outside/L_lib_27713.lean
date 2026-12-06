import PEqualNP.Defs

-- Same formal statement as the checked proof for L-lib-25885.

namespace PEqualNP.Outside.L_lib_27713_aux

abbrev Formula := List (List ℕ)

def lit (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

def mixed (A : ℕ → Bool) (C : List ℕ) : Prop :=
  ∃ i : ℕ, i < C.length ∧ ∃ j : ℕ, j < C.length ∧ lit A (C.getD i 0) ≠ lit A (C.getD j 0)

def good (F : Formula) (A : ℕ → Bool) (c : ℕ) : Prop := mixed A (F.getD c [])

def checkRow (A : ℕ → Bool) (C : List ℕ) : Bool :=
  C.any (lit A) && C.any (fun l => !(lit A l))

lemma getMem {C : List ℕ} {i : ℕ} (hi : i < C.length) : C.getD i 0 ∈ C := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

lemma checkRow_sound {A : ℕ → Bool} {C : List ℕ} (h : checkRow A C = true) : mixed A C := by
  obtain ⟨p, hp, ht⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).1
  obtain ⟨q, hq, hf⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, he'⟩ := List.mem_iff_getElem.mp hq
  refine ⟨i, hi, j, hj, ?_⟩
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, he, he', ht]
  cases hb : lit A q <;> simp_all

def checkExcept (F : Formula) (A : ℕ → Bool) (skip : Option ℕ) : Bool :=
  F.zipIdx.all (fun x => (some x.2 == skip) || checkRow A x.1)

lemma checkExcept_sound {F : Formula} {A : ℕ → Bool} {skip : Option ℕ}
    (hv : checkExcept F A skip = true) (i : ℕ) (hi : i < F.length) (hd : some i ≠ skip) :
    good F A i := by
  have hlen : i < F.zipIdx.length := by simpa using hi
  have hmem : (F.getD i [], i) ∈ F.zipIdx := by
    have hm := List.getElem_mem (l := F.zipIdx) hlen
    rwa [List.getElem_zipIdx, Nat.zero_add, ← List.getD_eq_getElem _ _ hi] at hm
  have h := List.all_eq_true.mp hv (F.getD i [], i) hmem
  have he : (some i == skip) = false := by simpa using hd
  rw [he, Bool.false_or] at h
  exact checkRow_sound h

lemma assignment_sound {F : Formula} {w : ℕ} (h : checkExcept F w.testBit none = true) :
    ∃ A : ℕ → Bool, ∀ i : ℕ, i < F.length → good F A i :=
  ⟨w.testBit, fun i hi => checkExcept_sound h i hi (by simp)⟩

def checkDeletes (F : Formula) (rows : List ℕ) : Bool :=
  (List.range F.length).all (fun i => checkExcept F (rows.getD i 0).testBit (some i))

lemma deletions_sound {F : Formula} {rows : List ℕ} (h : checkDeletes F rows = true) :
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → good F A d := by
  intro c hc
  refine ⟨(rows.getD c 0).testBit, fun d hd hne => ?_⟩
  exact checkExcept_sound (List.all_eq_true.mp h c (List.mem_range.mpr hc))
    d hd (fun e => hne (Option.some.inj e))

def image (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def mapsInto (C F : Formula) (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, c < C.length → ∃ d : ℕ, d < F.length ∧ (C.getD c []).map (image f) = F.getD d []

def square (F : Formula) : Prop :=
  (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
  (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧
    (F.getD c []).getD p 0 / 2 = v)

def checkSquare (F : Formula) : Bool :=
  F.all (fun C => C.all (fun l => decide (l / 2 < F.length))) &&
    (List.range F.length).all (fun v => F.any (fun C => C.any (fun l => decide (l / 2 = v))))

lemma checkSquare_sound {F : Formula} (h : checkSquare F = true) : square F := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro c hc p hp
    have hm : F.getD c [] ∈ F := by
      rw [List.getD_eq_getElem _ _ hc]
      exact List.getElem_mem hc
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ha _ hm) _ (getMem hp))
  · intro v hv
    obtain ⟨C, hC, htest⟩ := List.any_eq_true.mp (List.all_eq_true.mp hb v (List.mem_range.mpr hv))
    obtain ⟨l, hl, he⟩ := List.any_eq_true.mp htest
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hC
    obtain ⟨p, hp, he'⟩ := List.mem_iff_getElem.mp hl
    have hh : F.getD c [] = F[c] := List.getD_eq_getElem _ _ hc
    refine ⟨c, hc, p, hh.symm ▸ hp, ?_⟩
    rw [hh, List.getD_eq_getElem _ _ hp, he']
    exact of_decide_eq_true he

def checkMap (C F : Formula) (f : ℕ → ℕ) (origins : List ℕ) : Bool :=
  (List.range C.length).all fun c =>
    let d := origins.getD c 0
    decide (d < F.length) && decide ((C.getD c []).map (image f) = F.getD d [])

lemma checkMap_sound {C F : Formula} {f : ℕ → ℕ} {origins : List ℕ}
    (h : checkMap C F f origins = true) : mapsInto C F f := by
  intro c hc
  have e := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h c (List.mem_range.mpr hc))
  exact ⟨origins.getD c 0, of_decide_eq_true e.1, of_decide_eq_true e.2⟩

def pull (A : ℕ → Bool) (f : ℕ → ℕ) (v : ℕ) : Bool :=
  A (f v / 2) != (f v % 2 == 1)

lemma image_var (f : ℕ → ℕ) (l : ℕ) : image f l / 2 = f (l / 2) / 2 := by
  unfold image
  omega

lemma image_lit (A : ℕ → Bool) (f : ℕ → ℕ) (l : ℕ) :
    lit (pull A f) l = lit A (image f l) := by
  have hp : image f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold image; omega
  have r : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
  have s : l % 2 = 0 ∨ l % 2 = 1 := by omega
  unfold lit pull
  rw [image_var, hp]
  rcases r with h | h <;> rcases s with j | j <;> rw [h, j] <;> cases A (f (l / 2) / 2) <;> decide

lemma map_good {F : Formula} {A : ℕ → Bool} {f : ℕ → ℕ} {c d : ℕ} {C : Formula}
    (he : (C.getD c []).map (image f) = F.getD d []) (h : good F A d) :
    good C (pull A f) c := by
  have len : (F.getD d []).length = (C.getD c []).length := by
    rw [← he, List.length_map]
  obtain ⟨p, hp, q, hq, hne⟩ := h
  have hP : p < (C.getD c []).length := len ▸ hp
  have hQ : q < (C.getD c []).length := len ▸ hq
  have atIndex (i : ℕ) (hi : i < (C.getD c []).length) :
      image f ((C.getD c []).getD i 0) = (F.getD d []).getD i 0 := by
    have hi' : i < ((C.getD c []).map (image f)).length := by simpa using hi
    calc
      _ = ((C.getD c []).map (image f)).getD i 0 := by
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi', List.getElem_map]
      _ = _ := by rw [he]
  refine ⟨p, hP, q, hQ, ?_⟩
  simpa only [image_lit, atIndex p hP, atIndex q hQ] using (show
      lit A ((F.getD d []).getD p 0) ≠ lit A ((F.getD d []).getD q 0) from hne)

lemma pullback {C F : Formula} {f : ℕ → ℕ} {A : ℕ → Bool}
    (hm : mapsInto C F f) (hg : ∀ d : ℕ, d < F.length → good F A d) :
    ∀ c : ℕ, c < C.length → good C (pull A f) c := by
  intro c hc
  obtain ⟨d, hd, he⟩ := hm c hc
  exact map_good he (hg d hd)

def clauseLit (F : Formula) (c p : ℕ) : ℕ := (F.getD c []).getD p 0

def clauseVar (F : Formula) (c p : ℕ) : ℕ := clauseLit F c p / 2

def Shape (F : Formula) : Prop :=
  ∀ d : Fin F.length, (F.getD d.val []).length = 3 ∧
    ∀ p q : Fin 3, clauseVar F d.val p.val = clauseVar F d.val q.val → p = q

instance (F : Formula) : Decidable (Shape F) := by unfold Shape; infer_instance

structure Lift (C F : Formula) (f : ℕ → ℕ) where
  origin : Fin C.length → Fin F.length
  agree : ∀ c : Fin C.length, (C.getD c.val []).map (image f) = F.getD (origin c).val []

noncomputable def availableLift {C F : Formula} {f : ℕ → ℕ} (hm : mapsInto C F f) : Lift C F f :=
  ⟨fun c => ⟨(hm c.val c.isLt).choose, (hm c.val c.isLt).choose_spec.1⟩,
    fun c => (hm c.val c.isLt).choose_spec.2⟩

abbrev Occ (C : Formula) := Fin C.length × Fin 3

def origPos {C F : Formula} {f : ℕ → ℕ} (L : Lift C F f) (z : Occ C) : ℕ × ℕ :=
  ((L.origin z.1).val, z.2.val)

def localVar {C : Formula} (z : Occ C) : ℕ := clauseVar C z.1.val z.2.val

lemma liftedWidth {C F : Formula} {f : ℕ → ℕ} (L : Lift C F f) (sh : Shape F) (c : Fin C.length) :
    (C.getD c.val []).length = 3 := by
  have e := congrArg List.length (L.agree c)
  simpa only [List.length_map, (sh (L.origin c)).1] using e

lemma liftedVar {C F : Formula} {f : ℕ → ℕ} (L : Lift C F f) (sh : Shape F) (z : Occ C) :
    f (localVar z) / 2 = clauseVar F (L.origin z.1).val z.2.val := by
  have hp : z.2.val < (C.getD z.1.val []).length := by rw [liftedWidth L sh]; exact z.2.isLt
  have hp' : z.2.val < ((C.getD z.1.val []).map (image f)).length := by simpa using hp
  have e := congrArg (fun xs : List ℕ => xs.getD z.2.val 0) (L.agree z.1)
  change ((C.getD z.1.val []).map (image f)).getD z.2.val 0 = _ at e
  rw [List.getD_eq_getElem _ _ hp', List.getElem_map] at e
  have eg : image f (clauseLit C z.1.val z.2.val) = clauseLit F (L.origin z.1).val z.2.val := by
    simpa only [clauseLit, List.getD_eq_getElem _ _ hp] using e
  change f (clauseLit C z.1.val z.2.val / 2) / 2 = _
  rw [← image_var f, eg]
  rfl

structure Edge where
  axis : ℕ
  lo : ℕ
  lp : Fin 3
  hi : ℕ
  hp : Fin 3
  mask : ℕ
  hiChild : Bool

def zeroEdge : Edge := ⟨0, 0, 0, 0, 0, 0, false⟩

def Edge.left (e : Edge) : ℕ × ℕ := (e.lo, e.lp.val)

def Edge.right (e : Edge) : ℕ × ℕ := (e.hi, e.hp.val)

def Edge.child (e : Edge) : ℕ × ℕ := if e.hiChild then e.right else e.left

def Edge.parent (e : Edge) : ℕ × ℕ := if e.hiChild then e.left else e.right

def Rank := ℕ × ℕ → ℕ

def edgeModel (e : Edge) (v : Bool) (i : ℕ) : Bool :=
  if i = e.axis then v else e.mask.testBit i

def ValidEdge (F : Formula) (rank : Rank) (e : Edge) : Prop :=
  e.lo ≠ e.hi ∧ clauseVar F e.lo e.lp.val = e.axis ∧ clauseVar F e.hi e.hp.val = e.axis ∧
    rank e.parent < rank e.child ∧
    checkExcept F (edgeModel e false) (some e.lo) = true ∧
    checkExcept F (edgeModel e true) (some e.hi) = true

instance (F : Formula) (R : Rank) (e : Edge) : Decidable (ValidEdge F R e) := by
  unfold ValidEdge
  infer_instance

def checkedEdges (F : Formula) (R : Rank) (E : List Edge) : Bool :=
  E.all (fun e => decide (ValidEdge F R e))

lemma checkedEdges_append {F : Formula} {R : Rank} {a b : List Edge}
    (ha : checkedEdges F R a = true) (hb : checkedEdges F R b = true) :
    checkedEdges F R (a ++ b) = true := by
  unfold checkedEdges at *
  simp [List.all_append, ha, hb]

lemma checkedEdges_sound {F : Formula} {R : Rank} {E : List Edge} (h : checkedEdges F R E = true)
    (i : Fin E.length) : ValidEdge F R E[i.val] :=
  of_decide_eq_true (List.all_eq_true.mp h E[i.val] (List.getElem_mem i.isLt))

lemma sharing {C F : Formula} {f : ℕ → ℕ} (L : Lift C F f) (sh : Shape F)
    (unsat : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < C.length → good C A c)
    (e : Edge) {R : Rank} (he : ValidEdge F R e) :
    ∃ c d : Fin C.length, (L.origin c).val = e.lo ∧ (L.origin d).val = e.hi ∧
      localVar (c, e.lp) = localVar (d, e.hp) := by
  classical
  obtain ⟨hne, hlo, hhi, _, h0, h1⟩ := he
  by_contra no
  let mark (v : ℕ) : Bool :=
    decide (∃ c : Fin C.length, (L.origin c).val = e.lo ∧ localVar (c, e.lp) = v)
  let A (v : ℕ) := (if f v / 2 = e.axis then mark v else e.mask.testBit (f v / 2)) != (f v % 2 == 1)
  have proves (c : Fin C.length) (b : Bool) (hgood : good F (edgeModel e b) (L.origin c).val)
      (hm : ∀ p : Fin 3, clauseVar F (L.origin c).val p.val = e.axis → mark (localVar (c, p)) = b) :
      good C A c.val := by
    obtain ⟨p, hp, q, hq, hn⟩ := map_good (L.agree c) hgood
    have atPos (i : ℕ) (hi : i < (C.getD c.val []).length) :
        lit A (clauseLit C c.val i) = lit (pull (edgeModel e b) f) (clauseLit C c.val i) := by
      let j : Fin 3 := ⟨i, (liftedWidth L sh c) ▸ hi⟩
      have hmap : f (clauseLit C c.val i / 2) / 2 = clauseVar F (L.origin c).val i := liftedVar L sh (c, j)
      by_cases h : f (clauseLit C c.val i / 2) / 2 = e.axis
      · have hbit : mark (clauseLit C c.val i / 2) = b := hm j (hmap.symm.trans h)
        simp [lit, A, pull, edgeModel, h, hbit]
      · simp [lit, A, pull, edgeModel, h]
    refine ⟨p, hp, q, hq, ?_⟩
    change lit A (clauseLit C c.val p) ≠ lit A (clauseLit C c.val q)
    rw [atPos p hp, atPos q hq]
    exact hn
  apply unsat
  refine ⟨A, fun c hc => ?_⟩
  let i : Fin C.length := ⟨c, hc⟩
  let d := L.origin i
  change good C A i.val
  by_cases a : d.val = e.lo
  · apply proves i true (checkExcept_sound h1 d.val d.isLt (by simp [a, hne]))
    intro p hp
    have ep : p = e.lp := (sh d).2 p e.lp (hp.trans (by simpa [a] using hlo.symm))
    subst p
    exact decide_eq_true ⟨i, a, rfl⟩
  by_cases b : d.val = e.hi
  · apply proves i false (checkExcept_sound h0 d.val d.isLt (by simp [a]))
    intro p hp
    have ep : p = e.hp := (sh d).2 p e.hp (hp.trans (by simpa [b] using hhi.symm))
    subst p
    apply decide_eq_false
    rintro ⟨j, hj, hv⟩
    exact no ⟨j, i, hj, b, hv⟩
  · by_cases hmem : ∃ p : Fin 3, clauseVar F d.val p.val = e.axis
    · obtain ⟨p, hp⟩ := hmem
      let z := mark (localVar (i, p))
      have hg : good F (edgeModel e z) d.val := by
        cases h : z
        · exact checkExcept_sound h0 d.val d.isLt (by simp [a])
        · exact checkExcept_sound h1 d.val d.isLt (by simp [b])
      apply proves i z hg
      intro q hq
      have hqp : q = p := (sh d).2 q p (hq.trans hp.symm)
      rw [hqp]
    · apply proves i false (checkExcept_sound h0 d.val d.isLt (by simp [a]))
      intro p hp
      exact (hmem ⟨p, hp⟩).elim

lemma edgeOccurrence {C F : Formula} {f : ℕ → ℕ} (L : Lift C F f) (sh : Shape F)
    (unsat : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < C.length → good C A c)
    (R : Rank) (e : Edge) (he : ValidEdge F R e) :
    ∃ a b : Occ C, origPos L a = e.parent ∧ origPos L b = e.child ∧ localVar a = localVar b := by
  obtain ⟨i, j, hi, hj, h⟩ := sharing L sh unsat e he
  have ei : origPos L (i, e.lp) = e.left := by simp [origPos, Edge.left, hi]
  have ej : origPos L (j, e.hp) = e.right := by simp [origPos, Edge.right, hj]
  cases p : e.hiChild
  · exact ⟨(j, e.hp), (i, e.lp), by simpa [Edge.parent, p] using ej,
      by simpa [Edge.child, p] using ei, h.symm⟩
  · exact ⟨(i, e.lp), (j, e.hp), by simpa [Edge.parent, p] using ei,
      by simpa [Edge.child, p] using ej, h⟩

lemma charge_bound {C F : Formula} {f : ℕ → ℕ} (R : Rank) (E : List Edge)
    (nodes : (E.map Edge.child).Nodup)
    (edges : ∀ i : Fin E.length, ValidEdge F R E[i.val])
    (sh : Shape F) (sq : square C)
    (bad : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < C.length → good C A c)
    (hm : mapsInto C F f) : E.length ≤ 2 * C.length := by
  classical
  let L := availableLift hm
  let rank (z : Occ C) := R (origPos L z)
  have used (u : Fin C.length) : ∃ z : Occ C, localVar z = u.val := by
    obtain ⟨c, hc, p, hp, h⟩ := sq.2 u.val u.isLt
    exact ⟨(⟨c, hc⟩, ⟨p, (liftedWidth L sh ⟨c, hc⟩) ▸ hp⟩), h⟩
  have low (u : Fin C.length) :
      ∃ z : Occ C, localVar z = u.val ∧ ∀ w : Occ C, localVar w = u.val → rank z ≤ rank w := by
    have existsRank : ∃ k : ℕ, ∃ z : Occ C, localVar z = u.val ∧ rank z = k := by
      obtain ⟨z, hz⟩ := used u
      exact ⟨rank z, z, hz, rfl⟩
    obtain ⟨z, hz, hrank⟩ := Nat.find_spec existsRank
    refine ⟨z, hz, fun w hw => ?_⟩
    rw [hrank]
    exact Nat.find_min' existsRank ⟨w, hw, rfl⟩
  choose root hr hmin using low
  have pick (i : Fin E.length) :
      ∃ a b : Occ C, origPos L a = (E[i.val]).parent ∧ origPos L b = (E[i.val]).child ∧
        localVar a = localVar b := edgeOccurrence L sh bad R E[i.val] (edges i)
  choose pa ch hp hc hv using pick
  let enc : Sum (Fin C.length) (Fin E.length) → Occ C := Sum.elim root ch
  have inject : Function.Injective enc := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        have hh : root i = root j := h
        exact congrArg Sum.inl (Fin.ext ((hr i).symm.trans ((congrArg localVar hh).trans (hr j))))
      | inr j =>
        have hh : root i = ch j := h
        have hs : localVar (pa j) = i.val := (hv j).trans (by rw [← hh]; exact hr i)
        have hl : rank (pa j) < rank (ch j) := by
          simpa only [rank, hp j, hc j] using (edges j).2.2.2.1
        have hg := hmin i _ hs
        rw [hh] at hg
        exact (hl.not_ge hg).elim
    | inr i =>
      cases b with
      | inl j =>
        have hh : root j = ch i := h.symm
        have hs : localVar (pa i) = j.val := (hv i).trans (by rw [← hh]; exact hr j)
        have hl : rank (pa i) < rank (ch i) := by
          simpa only [rank, hp i, hc i] using (edges i).2.2.2.1
        have hg := hmin j _ hs
        rw [hh] at hg
        exact (hl.not_ge hg).elim
      | inr j =>
        have hh : ch i = ch j := h
        have keys : (E[i.val]).child = (E[j.val]).child :=
          (hc i).symm.trans ((congrArg (origPos L) hh).trans (hc j))
        have i' : i.val < (E.map Edge.child).length := by simpa using i.isLt
        have j' : j.val < (E.map Edge.child).length := by simpa using j.isLt
        have heq : (E.map Edge.child)[i.val]'i' = (E.map Edge.child)[j.val]'j' := by
          simpa only [List.getElem_map] using keys
        have he := List.nodup_iff_injective_getElem.mp nodes
          (a₁ := ⟨i.val, i'⟩) (a₂ := ⟨j.val, j'⟩) heq
        have he' : i.val = j.val :=
          congrArg (fun q : Fin (E.map Edge.child).length => q.val) he
        exact congrArg Sum.inr (Fin.ext he')
  have hc := Fintype.card_le_of_injective enc inject
  simp [Occ] at hc
  omega

def instanceRows : Formula := [
  [0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 0], [28, 6, 30], [24, 32, 6], [28, 18, 34], 
  [28, 36, 14], [38, 34, 40], [28, 42, 44], [4, 26, 36], [4, 32, 46], [2, 20, 16], [2, 30, 48], 
  [4, 50, 52], [2, 54, 40], [4, 56, 42], [0, 42, 38], [58, 6, 54], [26, 22, 52], [58, 52, 38], [8, 14, 56], 
  [8, 60, 16], [10, 22, 62], [10, 50, 42], [8, 34, 24], [10, 64, 0], [14, 60, 48], [12, 18, 66], 
  [12, 36, 44], [14, 54, 24], [16, 56, 18], [16, 48, 0], [62, 68, 66], [40, 32, 42], [62, 18, 44], 
  [60, 34, 4], [62, 52, 30], [40, 48, 36], [40, 64, 58], [32, 22, 28], [44, 30, 22], [68, 46, 30], 
  [22, 50, 0], [20, 34, 26], [30, 54, 26], [36, 42, 34], [50, 64, 46], [48, 64, 62]
]

def levels : List (List ℕ) := [
  [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 1], [0, 1, 0], [1, 0, 1], [2, 1, 0], [1, 0, 1], 
  [0, 1, 0], [3, 0, 0], [1, 2, 2], [2, 1, 0], [1, 1, 1], [1, 1, 0], [1, 0, 0], [2, 0, 1], [2, 0, 2], 
  [3, 0, 1], [0, 2, 2], [1, 1, 1], [2, 2, 1], [2, 1, 1], [1, 0, 2], [1, 1, 0], [1, 1, 3], [2, 2, 2], 
  [2, 0, 1], [1, 1, 2], [2, 2, 0], [1, 1, 1], [0, 2, 1], [1, 1, 1], [1, 1, 2], [1, 0, 1], [1, 1, 1], 
  [1, 1, 1], [1, 2, 2], [1, 1, 1], [1, 1, 3], [2, 1, 1], [2, 1, 1], [1, 1, 1], [1, 2, 2], [1, 1, 2], 
  [1, 2, 3], [2, 1, 2], [3, 1, 1], [1, 1, 1], [3, 1, 2]
]

def rank : Rank := fun p => (levels.getD p.1 []).getD p.2 0

def trees0 : List Edge := [
  ⟨0, 0, 0, 4, 2, 21241918816, true⟩,
  ⟨0, 0, 0, 27, 2, 23069578864, true⟩,
  ⟨0, 4, 2, 33, 2, 26003769772, true⟩,
  ⟨0, 4, 2, 44, 2, 30573267338, true⟩,
  ⟨0, 18, 0, 33, 2, 9182618548, false⟩,
  ⟨1, 0, 1, 13, 0, 31663682848, true⟩,
  ⟨1, 0, 1, 14, 0, 23069578848, true⟩,
  ⟨1, 14, 0, 16, 0, 25177640025, true⟩,
  ⟨2, 0, 2, 11, 0, 21241918816, true⟩,
  ⟨2, 0, 2, 15, 0, 31663674656, true⟩,
  ⟨2, 11, 0, 12, 0, 9359820465, true⟩,
  ⟨2, 11, 0, 17, 0, 19825577049, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees0OK : checkedEdges instanceRows rank trees0 = true := by
  decide +kernel
def trees1 : List Edge := [
  ⟨2, 11, 0, 37, 2, 18753936481, true⟩,
  ⟨3, 1, 0, 5, 1, 25134161220, true⟩,
  ⟨3, 1, 0, 6, 2, 25269484418, true⟩,
  ⟨3, 5, 1, 19, 1, 12830835875, true⟩,
  ⟨4, 1, 1, 23, 0, 25269482370, true⟩,
  ⟨4, 22, 0, 23, 0, 24733317454, false⟩,
  ⟨4, 23, 0, 26, 0, 18217065573, true⟩,
  ⟨5, 1, 2, 24, 0, 25134161220, true⟩,
  ⟨5, 1, 2, 25, 0, 23122000770, true⟩,
  ⟨5, 24, 0, 27, 0, 31646483595, true⟩,
  ⟨6, 2, 0, 30, 0, 9626420273, true⟩,
  ⟨6, 29, 0, 30, 0, 25204032651, false⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees1OK : checkedEdges instanceRows rank trees1 = true := by
  decide +kernel
def trees2 : List Edge := [
  ⟨7, 2, 1, 8, 2, 12830852131, true⟩,
  ⟨7, 2, 1, 22, 1, 26831455281, true⟩,
  ⟨7, 2, 1, 28, 0, 27905197089, true⟩,
  ⟨8, 2, 2, 13, 2, 31663805474, true⟩,
  ⟨8, 2, 2, 32, 0, 23073858090, true⟩,
  ⟨8, 2, 2, 33, 0, 27905180705, true⟩,
  ⟨8, 23, 2, 32, 0, 30589788842, false⟩,
  ⟨9, 3, 0, 7, 1, 19314991203, true⟩,
  ⟨9, 3, 0, 32, 2, 30590050602, true⟩,
  ⟨9, 3, 0, 36, 1, 11313324469, true⟩,
  ⟨9, 29, 1, 36, 1, 25204032651, false⟩,
  ⟨10, 3, 1, 13, 1, 31982481698, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees2OK : checkedEdges instanceRows rank trees2 = true := by
  decide +kernel
def trees3 : List Edge := [
  ⟨10, 3, 1, 45, 0, 31663550562, true⟩,
  ⟨11, 3, 2, 20, 1, 31663792426, true⟩,
  ⟨11, 3, 2, 24, 1, 11589853610, true⟩,
  ⟨11, 3, 2, 41, 1, 31647027490, true⟩,
  ⟨11, 3, 2, 42, 2, 31647043874, true⟩,
  ⟨11, 3, 2, 44, 0, 12664119435, true⟩,
  ⟨12, 4, 0, 6, 0, 31647009066, true⟩,
  ⟨12, 4, 0, 31, 2, 26003770284, true⟩,
  ⟨12, 6, 0, 26, 2, 9627126901, true⟩,
  ⟨13, 4, 1, 20, 0, 30590044586, true⟩,
  ⟨13, 11, 1, 20, 0, 12309253209, false⟩,
  ⟨13, 11, 1, 45, 2, 11271357529, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees3OK : checkedEdges instanceRows rank trees3 = true := by
  decide +kernel
def trees4 : List Edge := [
  ⟨13, 20, 0, 46, 2, 25670043219, true⟩,
  ⟨14, 5, 0, 8, 0, 12864390307, true⟩,
  ⟨14, 5, 0, 41, 2, 31613458722, true⟩,
  ⟨14, 7, 0, 8, 0, 11286125973, false⟩,
  ⟨14, 7, 0, 10, 0, 13118479644, true⟩,
  ⟨15, 5, 2, 14, 1, 9225577139, true⟩,
  ⟨15, 5, 2, 38, 2, 12830835875, true⟩,
  ⟨15, 5, 2, 42, 1, 14441978146, true⟩,
  ⟨15, 38, 2, 43, 2, 17745607540, true⟩,
  ⟨15, 38, 2, 46, 0, 21629533044, true⟩,
  ⟨16, 6, 1, 12, 1, 26806994037, true⟩,
  ⟨16, 6, 1, 35, 1, 19900982997, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees4OK : checkedEdges instanceRows rank trees4 = true := by
  decide +kernel
def trees5 : List Edge := [
  ⟨16, 35, 1, 41, 0, 30287879476, true⟩,
  ⟨17, 7, 2, 9, 1, 15048653198, true⟩,
  ⟨17, 7, 2, 47, 2, 11286125965, true⟩,
  ⟨17, 26, 1, 47, 2, 7552738186, false⟩,
  ⟨17, 37, 1, 47, 2, 6478998426, false⟩,
  ⟨17, 45, 1, 47, 2, 14037584539, false⟩,
  ⟨18, 8, 1, 30, 1, 23073596010, true⟩,
  ⟨18, 11, 2, 30, 1, 10733470833, false⟩,
  ⟨18, 11, 2, 39, 2, 12846128209, true⟩,
  ⟨18, 11, 2, 47, 0, 21703625435, true⟩,
  ⟨19, 9, 0, 18, 2, 20973986451, true⟩,
  ⟨19, 9, 0, 21, 2, 19310954097, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees5OK : checkedEdges instanceRows rank trees5 = true := by
  decide +kernel
def trees6 : List Edge := [
  ⟨20, 9, 2, 16, 2, 21418499155, true⟩,
  ⟨20, 9, 2, 35, 0, 20973986515, true⟩,
  ⟨20, 9, 2, 39, 0, 12845341777, true⟩,
  ⟨20, 16, 2, 40, 0, 22064724820, true⟩,
  ⟨21, 10, 1, 35, 2, 4061373131, true⟩,
  ⟨21, 10, 1, 47, 1, 4060586699, true⟩,
  ⟨21, 17, 2, 25, 2, 14534161314, true⟩,
  ⟨21, 17, 2, 47, 1, 9357985457, false⟩,
  ⟨22, 10, 2, 30, 2, 18237326961, true⟩,
  ⟨22, 10, 2, 36, 2, 21241242339, true⟩,
  ⟨22, 10, 2, 42, 0, 13422795686, true⟩,
  ⟨23, 12, 2, 48, 2, 24999917898, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees6OK : checkedEdges instanceRows rank trees6 = true := by
  decide +kernel
def trees7 : List Edge := [
  ⟨23, 43, 1, 48, 2, 16413305226, false⟩,
  ⟨24, 14, 2, 33, 1, 12864410913, true⟩,
  ⟨24, 14, 2, 39, 1, 12292742217, true⟩,
  ⟨24, 28, 2, 33, 1, 11285880149, false⟩,
  ⟨24, 28, 2, 49, 0, 15169543508, true⟩,
  ⟨25, 15, 1, 25, 1, 31678380962, true⟩,
  ⟨25, 15, 1, 44, 1, 19891694299, true⟩,
  ⟨25, 15, 1, 48, 0, 25244220298, true⟩,
  ⟨26, 15, 2, 20, 2, 24707349386, true⟩,
  ⟨26, 15, 2, 38, 1, 4038384723, true⟩,
  ⟨26, 20, 2, 21, 1, 19244373617, true⟩,
  ⟨27, 16, 1, 46, 1, 22031170420, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees7OK : checkedEdges instanceRows rank trees7 = true := by
  decide +kernel
def trees8 : List Edge := [
  ⟨27, 19, 2, 46, 1, 21495348084, false⟩,
  ⟨27, 31, 1, 46, 1, 21241390193, false⟩,
  ⟨28, 17, 1, 22, 2, 26563020465, true⟩,
  ⟨28, 17, 1, 32, 1, 30187398058, true⟩,
  ⟨29, 19, 0, 40, 2, 21495348052, true⟩,
  ⟨29, 21, 0, 40, 2, 15048255902, false⟩,
  ⟨30, 23, 1, 28, 1, 30455571114, true⟩,
  ⟨30, 23, 1, 37, 0, 26806998117, true⟩,
  ⟨31, 24, 2, 34, 0, 31647007883, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees8OK : checkedEdges instanceRows rank trees8 = true := by
  decide +kernel

def forest : List Edge := trees0 ++ trees1 ++ trees2 ++ trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem verifiedForest : checkedEdges instanceRows rank forest = true :=
  checkedEdges_append (a := trees0) (b := trees1 ++ trees2 ++ trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8) trees0OK (checkedEdges_append (a := trees1) (b := trees2 ++ trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8) trees1OK (checkedEdges_append (a := trees2) (b := trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8) trees2OK (checkedEdges_append (a := trees3) (b := trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8) trees3OK (checkedEdges_append (a := trees4) (b := trees5 ++ trees6 ++ trees7 ++ trees8) trees4OK (checkedEdges_append (a := trees5) (b := trees6 ++ trees7 ++ trees8) trees5OK (checkedEdges_append (a := trees6) (b := trees7 ++ trees8) trees6OK (checkedEdges_append (a := trees7) (b := trees8) trees7OK (trees8OK))))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem shapeOK : Shape instanceRows := by
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem childrenOK : (forest.map Edge.child).Nodup := by
  decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem tooMany : 2 * 52 < forest.length := by
  decide +kernel

end PEqualNP.Outside.L_lib_27713_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27713 :
    ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 0], [28, 6, 30], [24, 32, 6], [28, 18, 34], [28, 36, 14], [38, 34, 40], [28, 42, 44], [4, 26, 36], [4, 32, 46], [2, 20, 16], [2, 30, 48], [4, 50, 52], [2, 54, 40], [4, 56, 42], [0, 42, 38], [58, 6, 54], [26, 22, 52], [58, 52, 38], [8, 14, 56], [8, 60, 16], [10, 22, 62], [10, 50, 42], [8, 34, 24], [10, 64, 0], [14, 60, 48], [12, 18, 66], [12, 36, 44], [14, 54, 24], [16, 56, 18], [16, 48, 0], [62, 68, 66], [40, 32, 42], [62, 18, 44], [60, 34, 4], [62, 52, 30], [40, 48, 36], [40, 64, 58], [32, 22, 28], [44, 30, 22], [68, 46, 30], [22, 50, 0], [20, 34, 26], [30, 54, 26], [36, 42, 34], [50, 64, 46], [48, 64, 62]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 52) := by
  intro h
  obtain ⟨C, f, ⟨hSquare, hBad, _, hMap⟩, hSize⟩ := h PEqualNP.Outside.L_lib_27713_aux.instanceRows rfl
  have bound := PEqualNP.Outside.L_lib_27713_aux.charge_bound PEqualNP.Outside.L_lib_27713_aux.rank PEqualNP.Outside.L_lib_27713_aux.forest
    PEqualNP.Outside.L_lib_27713_aux.childrenOK (PEqualNP.Outside.L_lib_27713_aux.checkedEdges_sound PEqualNP.Outside.L_lib_27713_aux.verifiedForest) PEqualNP.Outside.L_lib_27713_aux.shapeOK hSquare hBad hMap
  have excess := PEqualNP.Outside.L_lib_27713_aux.tooMany
  omega
