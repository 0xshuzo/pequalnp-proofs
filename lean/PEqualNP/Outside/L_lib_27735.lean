import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27735_aux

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
  [0, 2, 4], [7, 8, 11], [12, 5, 15], [17, 12, 18], [21, 23, 24], [26, 29, 30], [18, 32, 34], [11, 35, 4], 
  [2, 8, 4], [36, 38, 40], [1, 40, 32], [43, 34, 45], [19, 14, 46], [48, 46, 30], [50, 52, 20], 
  [12, 41, 54], [4, 12, 55], [57, 14, 58], [25, 45, 3], [39, 5, 61], [33, 4, 47], [16, 47, 63], 
  [49, 11, 64], [29, 16, 37], [63, 0, 67], [2, 11, 45], [62, 28, 56], [10, 6, 30], [37, 14, 1], 
  [4, 42, 58], [17, 52, 66], [38, 27, 56], [68, 13, 58], [49, 69, 36], [56, 40, 15], [60, 71, 73], 
  [45, 24, 71], [25, 56, 19], [63, 31, 18], [42, 60, 7], [66, 60, 47], [49, 12, 15], [35, 47, 58], 
  [33, 11, 72], [65, 24, 6], [65, 10, 50], [15, 73, 50], [57, 36, 6], [46, 44, 30], [23, 51, 65], 
  [19, 48, 34], [57, 49, 30], [12, 34, 53]
]

def levels : List (List ℕ) := [
  [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [2, 0, 0], [0, 1, 2], [2, 1, 3], 
  [0, 0, 0], [2, 1, 1], [0, 1, 0], [4, 0, 0], [0, 2, 1], [0, 0, 1], [1, 2, 0], [2, 1, 1], [0, 1, 0], 
  [1, 1, 3], [1, 3, 0], [1, 4, 3], [2, 3, 0], [2, 0, 0], [1, 3, 1], [2, 1, 0], [1, 1, 1], [1, 1, 1], 
  [2, 2, 0], [2, 1, 3], [1, 1, 2], [1, 1, 1], [2, 1, 3], [0, 2, 1], [1, 1, 1], [2, 1, 0], [1, 0, 0], 
  [1, 1, 1], [2, 3, 3], [1, 2, 1], [2, 1, 3], [1, 1, 1], [3, 1, 0], [1, 3, 1], [1, 1, 1], [1, 2, 1], 
  [2, 3, 1], [0, 1, 1], [3, 0, 0], [4, 1, 1], [1, 2, 2], [5, 1, 2], [2, 1, 1], [1, 2, 2]
]

def rank : Rank := fun p => (levels.getD p.1 []).getD p.2 0

def trees0 : List Edge := [
  ⟨0, 0, 0, 24, 1, 125949023448, true⟩,
  ⟨0, 10, 0, 24, 1, 126082192612, false⟩,
  ⟨0, 10, 0, 28, 2, 128003151204, true⟩,
  ⟨1, 0, 1, 25, 0, 108500997144, true⟩,
  ⟨1, 8, 0, 18, 2, 38509386689, true⟩,
  ⟨1, 8, 0, 25, 0, 42969201665, false⟩,
  ⟨2, 2, 1, 29, 0, 11508804441, true⟩,
  ⟨2, 7, 2, 8, 2, 94469759994, true⟩,
  ⟨2, 7, 2, 19, 1, 70410463266, true⟩,
  ⟨2, 7, 2, 29, 0, 47792682018, false⟩,
  ⟨2, 8, 2, 20, 1, 55806696385, true⟩,
  ⟨2, 16, 0, 29, 0, 11508804377, false⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees0OK : checkedEdges instanceRows rank trees0 = true := by
  decide +kernel
def trees1 : List Edge := [
  ⟨3, 1, 0, 44, 2, 42969193489, true⟩,
  ⟨3, 27, 1, 39, 2, 28937956293, true⟩,
  ⟨3, 27, 1, 44, 2, 64371440581, false⟩,
  ⟨4, 1, 1, 8, 1, 81800028206, true⟩,
  ⟨5, 7, 0, 25, 1, 76425527325, true⟩,
  ⟨5, 7, 0, 43, 1, 64881005765, true⟩,
  ⟨5, 25, 1, 27, 0, 59444069338, true⟩,
  ⟨5, 27, 0, 45, 1, 78027383814, true⟩,
  ⟨6, 2, 0, 15, 0, 52045518980, true⟩,
  ⟨6, 2, 0, 16, 1, 51911301252, true⟩,
  ⟨6, 2, 0, 52, 0, 26180295813, true⟩,
  ⟨6, 3, 1, 41, 1, 9342445862, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees1OK : checkedEdges instanceRows rank trees1 = true := by
  decide +kernel
def trees2 : List Edge := [
  ⟨6, 32, 1, 41, 1, 89872796454, false⟩,
  ⟨7, 2, 2, 17, 1, 11508804441, true⟩,
  ⟨7, 12, 1, 28, 1, 879421978, true⟩,
  ⟨8, 3, 0, 30, 0, 128231773913, true⟩,
  ⟨8, 21, 0, 23, 1, 119916270717, true⟩,
  ⟨8, 21, 0, 30, 0, 111191549498, false⟩,
  ⟨9, 3, 2, 38, 2, 9209276698, true⟩,
  ⟨9, 6, 0, 37, 2, 128539956596, true⟩,
  ⟨9, 6, 0, 38, 2, 82169062458, false⟩,
  ⟨9, 12, 0, 37, 2, 136559531509, false⟩,
  ⟨9, 12, 0, 50, 0, 134663738869, true⟩,
  ⟨10, 4, 0, 14, 2, 128296784869, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees2OK : checkedEdges instanceRows rank trees2 = true := by
  decide +kernel
def trees3 : List Edge := [
  ⟨11, 4, 1, 49, 0, 128296784885, true⟩,
  ⟨12, 4, 2, 18, 0, 94502480934, true⟩,
  ⟨12, 4, 2, 36, 1, 94498286630, true⟩,
  ⟨12, 18, 0, 37, 0, 49555203901, true⟩,
  ⟨12, 18, 0, 44, 1, 55779404761, true⟩,
  ⟨13, 5, 0, 31, 1, 134395024437, true⟩,
  ⟨14, 5, 1, 23, 0, 26079046298, true⟩,
  ⟨14, 5, 1, 26, 1, 19703704474, true⟩,
  ⟨15, 5, 2, 13, 2, 117768803381, true⟩,
  ⟨15, 5, 2, 51, 2, 113423506485, true⟩,
  ⟨15, 27, 2, 48, 2, 28937948101, true⟩,
  ⟨15, 38, 1, 48, 2, 26790464486, false⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees3OK : checkedEdges instanceRows rank trees3 = true := by
  decide +kernel
def trees4 : List Edge := [
  ⟨16, 6, 1, 10, 2, 128003085684, true⟩,
  ⟨16, 6, 1, 20, 0, 109010514994, true⟩,
  ⟨16, 6, 1, 43, 0, 38674158642, true⟩,
  ⟨17, 6, 2, 7, 1, 109297824826, true⟩,
  ⟨17, 6, 2, 11, 1, 43630754869, true⟩,
  ⟨17, 6, 2, 42, 0, 43095981109, true⟩,
  ⟨17, 7, 1, 50, 2, 81794290693, true⟩,
  ⟨17, 7, 1, 52, 1, 26178067653, true⟩,
  ⟨18, 9, 0, 23, 2, 108498375732, true⟩,
  ⟨18, 9, 0, 33, 2, 109295244348, true⟩,
  ⟨18, 23, 2, 28, 0, 119916270949, true⟩,
  ⟨19, 9, 1, 19, 0, 109295268924, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees4OK : checkedEdges instanceRows rank trees4 = true := by
  decide +kernel
def trees5 : List Edge := [
  ⟨19, 19, 0, 31, 0, 19719947202, true⟩,
  ⟨20, 9, 2, 10, 1, 108632593446, true⟩,
  ⟨20, 9, 2, 34, 1, 118019421245, true⟩,
  ⟨20, 10, 1, 15, 1, 11356760859, true⟩,
  ⟨21, 11, 0, 29, 1, 43629837348, true⟩,
  ⟨21, 29, 1, 39, 0, 59543691251, true⟩,
  ⟨22, 11, 2, 18, 1, 47925853222, true⟩,
  ⟨22, 11, 2, 25, 2, 47925853220, true⟩,
  ⟨22, 11, 2, 36, 0, 55777307622, true⟩,
  ⟨22, 11, 2, 48, 1, 26786302950, true⟩,
  ⟨23, 12, 2, 40, 2, 2775214874, true⟩,
  ⟨23, 13, 1, 20, 2, 70368583706, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees5OK : checkedEdges instanceRows rank trees5 = true := by
  decide +kernel
def trees6 : List Edge := [
  ⟨23, 13, 1, 21, 1, 72650785821, true⟩,
  ⟨23, 13, 1, 40, 2, 20240540634, false⟩,
  ⟨23, 13, 1, 42, 1, 28025971675, true⟩,
  ⟨23, 20, 2, 48, 0, 63322889157, true⟩,
  ⟨24, 13, 0, 33, 0, 28160189387, true⟩,
  ⟨24, 13, 0, 50, 1, 2355832846, true⟩,
  ⟨24, 13, 0, 51, 1, 19670117322, true⟩,
  ⟨24, 22, 0, 33, 0, 64730297561, false⟩,
  ⟨24, 22, 0, 41, 0, 47549379737, true⟩,
  ⟨25, 14, 0, 45, 2, 77859481638, true⟩,
  ⟨25, 14, 0, 46, 2, 9142167578, true⟩,
  ⟨25, 45, 2, 49, 1, 59411569625, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees6OK : checkedEdges instanceRows rank trees6 = true := by
  decide +kernel
def trees7 : List Edge := [
  ⟨26, 14, 1, 30, 1, 77994813478, true⟩,
  ⟨26, 30, 1, 52, 2, 76836004666, true⟩,
  ⟨27, 15, 2, 16, 2, 119247759163, true⟩,
  ⟨28, 17, 0, 26, 2, 11525579739, true⟩,
  ⟨28, 26, 2, 34, 0, 117752009789, true⟩,
  ⟨28, 26, 2, 51, 0, 109043848228, true⟩,
  ⟨28, 31, 2, 34, 0, 117752034365, false⟩,
  ⟨28, 37, 1, 51, 0, 59283609574, false⟩,
  ⟨28, 47, 0, 51, 0, 59285702651, false⟩,
  ⟨29, 17, 2, 32, 2, 52953586692, true⟩,
  ⟨29, 17, 2, 42, 2, 108733504550, true⟩,
  ⟨29, 29, 2, 42, 2, 125930149090, false⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees7OK : checkedEdges instanceRows rank trees7 = true := by
  decide +kernel
def trees8 : List Edge := [
  ⟨30, 19, 2, 35, 0, 28973605849, true⟩,
  ⟨30, 19, 2, 39, 1, 58472044529, true⟩,
  ⟨30, 19, 2, 40, 1, 67028424665, true⟩,
  ⟨31, 21, 2, 26, 0, 64746289113, true⟩,
  ⟨31, 21, 2, 38, 0, 60636502469, true⟩,
  ⟨31, 24, 0, 38, 0, 108500997145, false⟩,
  ⟨32, 22, 2, 44, 0, 124244986726, true⟩,
  ⟨32, 44, 0, 45, 0, 42969193497, true⟩,
  ⟨32, 44, 0, 49, 2, 55149173721, true⟩,
  ⟨33, 24, 2, 30, 2, 86408403141, true⟩,
  ⟨33, 24, 2, 40, 0, 126065415397, true⟩,
  ⟨34, 32, 0, 33, 1, 119449084923, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees8OK : checkedEdges instanceRows rank trees8 = true := by
  decide +kernel
def trees9 : List Edge := [
  ⟨35, 35, 1, 36, 2, 29879577563, true⟩,
  ⟨36, 35, 2, 43, 2, 29913129945, true⟩,
  ⟨36, 35, 2, 46, 1, 21421755366, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees9OK : checkedEdges instanceRows rank trees9 = true := by
  decide +kernel

def forest : List Edge := trees0 ++ trees1 ++ trees2 ++ trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem verifiedForest : checkedEdges instanceRows rank forest = true :=
  checkedEdges_append (a := trees0) (b := trees1 ++ trees2 ++ trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9) trees0OK (checkedEdges_append (a := trees1) (b := trees2 ++ trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9) trees1OK (checkedEdges_append (a := trees2) (b := trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9) trees2OK (checkedEdges_append (a := trees3) (b := trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9) trees3OK (checkedEdges_append (a := trees4) (b := trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9) trees4OK (checkedEdges_append (a := trees5) (b := trees6 ++ trees7 ++ trees8 ++ trees9) trees5OK (checkedEdges_append (a := trees6) (b := trees7 ++ trees8 ++ trees9) trees6OK (checkedEdges_append (a := trees7) (b := trees8 ++ trees9) trees7OK (checkedEdges_append (a := trees8) (b := trees9) trees8OK (trees9OK)))))))))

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
theorem tooMany : 2 * 55 < forest.length := by
  decide +kernel

end PEqualNP.Outside.L_lib_27735_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27735 :
    ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [7, 8, 11], [12, 5, 15], [17, 12, 18], [21, 23, 24], [26, 29, 30], [18, 32, 34], [11, 35, 4], [2, 8, 4], [36, 38, 40], [1, 40, 32], [43, 34, 45], [19, 14, 46], [48, 46, 30], [50, 52, 20], [12, 41, 54], [4, 12, 55], [57, 14, 58], [25, 45, 3], [39, 5, 61], [33, 4, 47], [16, 47, 63], [49, 11, 64], [29, 16, 37], [63, 0, 67], [2, 11, 45], [62, 28, 56], [10, 6, 30], [37, 14, 1], [4, 42, 58], [17, 52, 66], [38, 27, 56], [68, 13, 58], [49, 69, 36], [56, 40, 15], [60, 71, 73], [45, 24, 71], [25, 56, 19], [63, 31, 18], [42, 60, 7], [66, 60, 47], [49, 12, 15], [35, 47, 58], [33, 11, 72], [65, 24, 6], [65, 10, 50], [15, 73, 50], [57, 36, 6], [46, 44, 30], [23, 51, 65], [19, 48, 34], [57, 49, 30], [12, 34, 53]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 55) := by
  intro h
  obtain ⟨C, f, ⟨hSquare, hBad, _, hMap⟩, hSize⟩ := h PEqualNP.Outside.L_lib_27735_aux.instanceRows rfl
  have bound := PEqualNP.Outside.L_lib_27735_aux.charge_bound PEqualNP.Outside.L_lib_27735_aux.rank PEqualNP.Outside.L_lib_27735_aux.forest
    PEqualNP.Outside.L_lib_27735_aux.childrenOK (PEqualNP.Outside.L_lib_27735_aux.checkedEdges_sound PEqualNP.Outside.L_lib_27735_aux.verifiedForest) PEqualNP.Outside.L_lib_27735_aux.shapeOK hSquare hBad hMap
  have excess := PEqualNP.Outside.L_lib_27735_aux.tooMany
  omega
