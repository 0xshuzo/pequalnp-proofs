import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27719_aux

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
  [0, 2, 4], [2, 6, 8], [4, 10, 12], [2, 14, 10], [0, 16, 18], [4, 20, 22], [0, 24, 26], [0, 12, 28], 
  [2, 30, 32], [4, 8, 34], [2, 18, 36], [2, 38, 40], [4, 32, 42], [4, 40, 44], [46, 48, 18], [10, 50, 34], 
  [46, 22, 52], [6, 38, 54], [46, 34, 56], [10, 32, 44], [6, 52, 50], [46, 44, 2], [6, 56, 4], 
  [58, 20, 60], [48, 24, 62], [48, 60, 56], [14, 38, 64], [58, 66, 44], [16, 68, 28], [16, 42, 62], 
  [26, 70, 36], [20, 54, 68], [20, 66, 24], [62, 70, 40], [68, 12, 56], [62, 18, 50], [62, 38, 4], 
  [68, 34, 30], [62, 56, 72], [36, 64, 22], [54, 50, 44], [54, 66, 12], [54, 64, 48], [74, 30, 4], 
  [24, 60, 6], [74, 38, 10], [24, 34, 18], [12, 22, 6], [30, 18, 10], [8, 72, 46], [8, 66, 22], 
  [12, 34, 14], [30, 56, 20], [72, 64, 34], [60, 44, 62]
]

def levels : List (List ℕ) := [
  [0, 0, 0], [0, 0, 0], [3, 0, 0], [1, 0, 1], [0, 0, 0], [2, 0, 0], [1, 0, 0], [1, 3, 0], [1, 0, 0], 
  [2, 3, 0], [2, 1, 0], [3, 0, 0], [4, 1, 0], [4, 1, 0], [0, 0, 5], [2, 0, 4], [3, 3, 0], [0, 0, 0], 
  [1, 1, 0], [1, 1, 0], [3, 1, 2], [2, 1, 1], [2, 2, 1], [0, 2, 0], [1, 2, 0], [2, 1, 1], [1, 1, 0], 
  [1, 0, 0], [2, 0, 1], [1, 1, 2], [1, 0, 2], [1, 2, 2], [1, 2, 1], [0, 1, 0], [3, 2, 1], [1, 3, 1], 
  [3, 1, 4], [1, 2, 1], [1, 2, 0], [1, 2, 1], [1, 1, 1], [3, 1, 3], [2, 1, 3], [0, 2, 3], [4, 1, 1], 
  [1, 2, 1], [3, 3, 4], [1, 2, 1], [1, 2, 3], [1, 1, 2], [2, 1, 1], [1, 4, 1], [1, 1, 1], [2, 1, 2], 
  [2, 1, 1]
]

def rank : Rank := fun p => (levels.getD p.1 []).getD p.2 0

def trees0 : List Edge := [
  ⟨0, 0, 0, 6, 0, 162012428984, true⟩,
  ⟨0, 4, 0, 7, 0, 79548048458, true⟩,
  ⟨1, 1, 0, 3, 0, 113188329892, true⟩,
  ⟨1, 1, 0, 8, 0, 113188395396, true⟩,
  ⟨1, 1, 0, 21, 2, 129986499012, true⟩,
  ⟨1, 3, 0, 10, 0, 268524521033, true⟩,
  ⟨1, 10, 0, 11, 0, 40713623921, true⟩,
  ⟨2, 0, 2, 22, 2, 162010331832, true⟩,
  ⟨2, 2, 0, 5, 0, 267419020810, false⟩,
  ⟨2, 2, 0, 12, 0, 266379150985, true⟩,
  ⟨2, 2, 0, 13, 0, 234165323401, true⟩,
  ⟨2, 2, 0, 36, 2, 268524537481, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees0OK : checkedEdges instanceRows rank trees0 = true := by
  decide +kernel
def trees1 : List Edge := [
  ⟨2, 5, 0, 22, 2, 33228705977, false⟩,
  ⟨2, 5, 0, 43, 2, 146005135825, true⟩,
  ⟨2, 9, 0, 22, 2, 170600245929, false⟩,
  ⟨3, 1, 1, 44, 2, 89837066405, true⟩,
  ⟨3, 1, 1, 47, 2, 120861792453, true⟩,
  ⟨3, 20, 0, 22, 0, 162010331828, false⟩,
  ⟨3, 22, 0, 47, 2, 104243834690, false⟩,
  ⟨4, 1, 2, 49, 0, 122046495684, true⟩,
  ⟨4, 9, 1, 50, 0, 170602359465, false⟩,
  ⟨4, 49, 0, 50, 0, 154018212387, true⟩,
  ⟨5, 2, 1, 3, 2, 268525792907, true⟩,
  ⟨5, 2, 1, 19, 0, 169742657177, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees1OK : checkedEdges instanceRows rank trees1 = true := by
  decide +kernel
def trees2 : List Edge := [
  ⟨5, 2, 1, 45, 2, 234166578699, true⟩,
  ⟨5, 3, 2, 15, 0, 78443947337, true⟩,
  ⟨5, 15, 0, 48, 2, 144895441490, true⟩,
  ⟨6, 2, 2, 47, 0, 249465368330, true⟩,
  ⟨6, 2, 2, 51, 0, 232020453017, true⟩,
  ⟨6, 7, 1, 34, 1, 122314898310, false⟩,
  ⟨6, 34, 1, 41, 2, 153689195819, true⟩,
  ⟨6, 34, 1, 51, 0, 112806757773, false⟩,
  ⟨7, 3, 1, 26, 0, 40710803797, true⟩,
  ⟨7, 3, 1, 51, 2, 113905730889, true⟩,
  ⟨8, 4, 1, 29, 0, 7427127410, true⟩,
  ⟨8, 28, 0, 29, 0, 2239669369, false⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees2OK : checkedEdges instanceRows rank trees2 = true := by
  decide +kernel
def trees3 : List Edge := [
  ⟨9, 4, 2, 10, 1, 216987001930, true⟩,
  ⟨9, 10, 1, 48, 1, 40713115829, true⟩,
  ⟨9, 14, 2, 46, 2, 179254221875, false⟩,
  ⟨9, 35, 1, 46, 2, 104375957830, true⟩,
  ⟨9, 35, 1, 48, 1, 104109758641, false⟩,
  ⟨10, 5, 1, 31, 0, 170602595001, true⟩,
  ⟨10, 5, 1, 32, 0, 170501935289, true⟩,
  ⟨10, 5, 1, 52, 2, 144899952825, true⟩,
  ⟨10, 23, 1, 32, 0, 128914870445, false⟩,
  ⟨11, 5, 2, 39, 2, 145938026961, true⟩,
  ⟨11, 5, 2, 50, 2, 170600260281, true⟩,
  ⟨11, 16, 1, 47, 1, 111726724427, false⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees3OK : checkedEdges instanceRows rank trees3 = true := by
  decide +kernel
def trees4 : List Edge := [
  ⟨11, 39, 2, 47, 1, 268526356043, true⟩,
  ⟨12, 6, 1, 32, 2, 112867591494, true⟩,
  ⟨12, 24, 1, 32, 2, 271699224390, false⟩,
  ⟨12, 24, 1, 46, 0, 177509985874, true⟩,
  ⟨12, 44, 0, 46, 0, 176989824850, false⟩,
  ⟨13, 6, 2, 30, 0, 112865494342, true⟩,
  ⟨14, 7, 2, 28, 2, 272696949638, true⟩,
  ⟨15, 8, 1, 37, 2, 234167338169, true⟩,
  ⟨15, 8, 1, 48, 0, 57892952757, true⟩,
  ⟨15, 8, 1, 52, 0, 152831411385, true⟩,
  ⟨15, 37, 2, 43, 1, 143790275476, true⟩,
  ⟨16, 8, 2, 12, 1, 267452827277, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees4OK : checkedEdges instanceRows rank trees4 = true := by
  decide +kernel
def trees5 : List Edge := [
  ⟨16, 8, 2, 19, 1, 170011141817, true⟩,
  ⟨17, 9, 2, 18, 1, 171137133225, true⟩,
  ⟨17, 15, 2, 46, 1, 267838323334, false⟩,
  ⟨17, 18, 1, 37, 1, 130047316294, true⟩,
  ⟨17, 18, 1, 53, 2, 117162157894, true⟩,
  ⟨17, 37, 1, 46, 1, 176469661266, true⟩,
  ⟨17, 46, 1, 51, 1, 111734982093, true⟩,
  ⟨18, 10, 2, 39, 0, 7425030580, true⟩,
  ⟨18, 30, 2, 39, 0, 162012404409, false⟩,
  ⟨19, 11, 1, 36, 1, 234164283021, true⟩,
  ⟨19, 17, 1, 26, 1, 272032103046, true⟩,
  ⟨19, 26, 1, 45, 1, 234098929195, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees5OK : checkedEdges instanceRows rank trees5 = true := by
  decide +kernel
def trees6 : List Edge := [
  ⟨20, 11, 2, 13, 1, 234164266637, true⟩,
  ⟨21, 12, 2, 29, 1, 251344618827, true⟩,
  ⟨22, 19, 2, 21, 1, 121929242950, true⟩,
  ⟨22, 19, 2, 40, 2, 104944302406, true⟩,
  ⟨22, 27, 2, 54, 1, 145428211314, true⟩,
  ⟨23, 14, 0, 18, 0, 140533749945, true⟩,
  ⟨23, 16, 0, 21, 0, 111726724427, false⟩,
  ⟨23, 18, 0, 21, 0, 134258154054, true⟩,
  ⟨23, 18, 0, 49, 2, 130045219285, true⟩,
  ⟨24, 14, 1, 24, 0, 140600858801, true⟩,
  ⟨24, 24, 0, 25, 0, 177476366162, true⟩,
  ⟨24, 25, 0, 42, 2, 144562398585, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees6OK : checkedEdges instanceRows rank trees6 = true := by
  decide +kernel
def trees7 : List Edge := [
  ⟨25, 15, 1, 35, 2, 196427741846, true⟩,
  ⟨25, 15, 1, 40, 1, 194286484118, true⟩,
  ⟨25, 20, 2, 35, 2, 162010331828, false⟩,
  ⟨26, 16, 2, 20, 1, 250239419723, true⟩,
  ⟨27, 17, 2, 40, 0, 272032103046, true⟩,
  ⟨27, 31, 1, 40, 0, 104008948035, false⟩,
  ⟨27, 31, 1, 41, 0, 112833768262, true⟩,
  ⟨27, 40, 0, 42, 0, 144512066937, true⟩,
  ⟨28, 18, 2, 25, 2, 130047081094, true⟩,
  ⟨28, 18, 2, 34, 2, 120920275654, true⟩,
  ⟨28, 18, 2, 52, 1, 103740659156, true⟩,
  ⟨28, 22, 1, 25, 2, 241716326226, false⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees7OK : checkedEdges instanceRows rank trees7 = true := by
  decide +kernel
def trees8 : List Edge := [
  ⟨28, 38, 1, 52, 1, 4361852281, false⟩,
  ⟨29, 23, 0, 27, 0, 266680695430, true⟩,
  ⟨30, 23, 2, 25, 1, 266680695430, true⟩,
  ⟨30, 23, 2, 44, 1, 128914854093, true⟩,
  ⟨30, 44, 1, 54, 0, 144358663794, true⟩,
  ⟨31, 24, 2, 35, 0, 237340010318, true⟩,
  ⟨31, 24, 2, 38, 0, 216293141382, true⟩,
  ⟨31, 24, 2, 54, 2, 173347139410, true⟩,
  ⟨31, 29, 2, 35, 0, 195387554454, false⟩,
  ⟨31, 29, 2, 36, 0, 128938100365, true⟩,
  ⟨32, 26, 2, 42, 1, 140284200313, true⟩,
  ⟨32, 26, 2, 53, 1, 234167338091, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees8OK : checkedEdges instanceRows rank trees8 = true := by
  decide +kernel
def trees9 : List Edge := [
  ⟨32, 39, 1, 53, 1, 249467381578, false⟩,
  ⟨33, 27, 1, 41, 1, 145426179922, true⟩,
  ⟨33, 27, 1, 50, 1, 145426181938, true⟩,
  ⟨33, 32, 1, 41, 1, 104375970630, false⟩,
  ⟨34, 28, 1, 37, 0, 79548032075, true⟩,
  ⟨34, 31, 2, 34, 0, 104008825670, true⟩,
  ⟨34, 31, 2, 37, 0, 112833784390, false⟩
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
theorem tooMany : 2 * 57 < forest.length := by
  decide +kernel

end PEqualNP.Outside.L_lib_27719_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27719 :
    ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [2, 6, 8], [4, 10, 12], [2, 14, 10], [0, 16, 18], [4, 20, 22], [0, 24, 26], [0, 12, 28], [2, 30, 32], [4, 8, 34], [2, 18, 36], [2, 38, 40], [4, 32, 42], [4, 40, 44], [46, 48, 18], [10, 50, 34], [46, 22, 52], [6, 38, 54], [46, 34, 56], [10, 32, 44], [6, 52, 50], [46, 44, 2], [6, 56, 4], [58, 20, 60], [48, 24, 62], [48, 60, 56], [14, 38, 64], [58, 66, 44], [16, 68, 28], [16, 42, 62], [26, 70, 36], [20, 54, 68], [20, 66, 24], [62, 70, 40], [68, 12, 56], [62, 18, 50], [62, 38, 4], [68, 34, 30], [62, 56, 72], [36, 64, 22], [54, 50, 44], [54, 66, 12], [54, 64, 48], [74, 30, 4], [24, 60, 6], [74, 38, 10], [24, 34, 18], [12, 22, 6], [30, 18, 10], [8, 72, 46], [8, 66, 22], [12, 34, 14], [30, 56, 20], [72, 64, 34], [60, 44, 62]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 57) := by
  intro h
  obtain ⟨C, f, ⟨hSquare, hBad, _, hMap⟩, hSize⟩ := h PEqualNP.Outside.L_lib_27719_aux.instanceRows rfl
  have bound := PEqualNP.Outside.L_lib_27719_aux.charge_bound PEqualNP.Outside.L_lib_27719_aux.rank PEqualNP.Outside.L_lib_27719_aux.forest
    PEqualNP.Outside.L_lib_27719_aux.childrenOK (PEqualNP.Outside.L_lib_27719_aux.checkedEdges_sound PEqualNP.Outside.L_lib_27719_aux.verifiedForest) PEqualNP.Outside.L_lib_27719_aux.shapeOK hSquare hBad hMap
  have excess := PEqualNP.Outside.L_lib_27719_aux.tooMany
  omega
