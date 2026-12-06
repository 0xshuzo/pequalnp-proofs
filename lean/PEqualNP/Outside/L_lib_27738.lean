import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27738_aux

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
theorem template_credit_grayboywilliams_L_lib_27719 : True := trivial

def instanceRows : Formula := [
  [0, 3, 5], [7, 9, 11], [13, 14, 0], [16, 18, 20], [22, 24, 27], [28, 30, 32], [0, 35, 10], [37, 38, 1],
  [27, 40, 38], [43, 45, 46], [29, 41, 18], [48, 18, 50], [44, 52, 15], [52, 31, 18], [53, 55, 57], [59, 6, 40],
  [47, 55, 60], [63, 65, 35], [61, 50, 67], [68, 70, 73], [33, 37, 72], [74, 16, 18], [57, 28, 53], [77, 42, 73],
  [77, 50, 78], [63, 13, 19], [56, 21, 34], [53, 70, 30], [11, 75, 79], [40, 53, 68], [43, 80, 14], [47, 31, 73],
  [82, 85, 45], [47, 87, 89], [91, 6, 0], [48, 27, 84], [36, 47, 45], [53, 92, 51], [94, 21, 51], [0, 4, 35],
  [59, 5, 17], [57, 5, 95], [19, 90, 75], [60, 45, 22], [11, 80, 23], [29, 96, 88], [86, 4, 48], [36, 56, 44],
  [32, 41, 95], [77, 75, 57], [18, 56, 61], [25, 2, 12], [67, 60, 99], [31, 39, 1], [25, 11, 73], [0, 40, 100],
  [91, 18, 100], [89, 99, 22], [53, 101, 82], [100, 77, 52], [94, 92, 1], [94, 69, 48], [80, 22, 41], [50, 0, 81],
  [60, 1, 37], [58, 21, 82], [26, 12, 96], [6, 90, 68], [56, 96, 9], [17, 37, 0], [46, 58, 30], [64, 28, 46],
  [7, 19, 5]
]

def levels : List (List ℕ) := [
  [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 2], [0, 0, 3], [1, 0, 1],
  [0, 0, 0], [0, 1, 1], [0, 0, 0], [2, 0, 1], [2, 0, 3], [4, 0, 0], [0, 1, 1], [1, 1, 0], [0, 0, 2],
  [3, 0, 0], [0, 0, 0], [1, 3, 1], [0, 2, 0], [2, 1, 1], [0, 1, 2], [0, 2, 0], [1, 1, 2], [3, 1, 1],
  [4, 1, 2], [3, 1, 1], [4, 3, 0], [1, 0, 1], [1, 1, 2], [0, 0, 2], [2, 0, 0], [0, 1, 4], [1, 1, 1],
  [1, 1, 1], [3, 0, 1], [0, 1, 2], [5, 3, 2], [1, 2, 1], [1, 1, 1], [0, 1, 2], [2, 2, 1], [1, 1, 2],
  [1, 0, 1], [1, 2, 1], [1, 2, 1], [2, 2, 2], [1, 1, 4], [2, 2, 1], [2, 1, 2], [1, 3, 0], [1, 1, 3],
  [1, 2, 1], [4, 2, 0], [1, 1, 1], [1, 1, 1], [3, 1, 1], [1, 2, 1], [1, 1, 2], [1, 1, 1], [1, 1, 3],
  [1, 2, 1], [2, 1, 2], [1, 2, 1], [1, 1, 1], [0, 1, 2], [3, 1, 1], [1, 1, 2], [2, 0, 1], [1, 0, 2],
  [1, 1, 2]
]

def rank : Rank := fun p => (levels.getD p.1 []).getD p.2 0

def trees0 : List Edge := [
  ⟨0, 6, 0, 64, 1, 2114343779847380, true⟩,
  ⟨0, 60, 2, 64, 1, 236663548620004, false⟩,
  ⟨0, 63, 1, 64, 1, 636877178612964, false⟩,
  ⟨0, 64, 1, 69, 2, 2157385565132506, true⟩,
  ⟨0, 7, 2, 63, 1, 1335061362851274, false⟩,
  ⟨0, 53, 2, 63, 1, 1612136145046810, false⟩,
  ⟨0, 7, 2, 34, 2, 1854724008148426, true⟩,
  ⟨0, 7, 2, 55, 0, 1250396844140810, true⟩,
  ⟨0, 39, 0, 55, 0, 1881783733792298, false⟩,
  ⟨1, 0, 1, 51, 1, 1318567084492137, true⟩,
  ⟨2, 0, 2, 41, 1, 1318567621362793, true⟩,
  ⟨2, 40, 1, 41, 1, 2154786462791219, false⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees0OK : checkedEdges instanceRows rank trees0 = true := by
  decide +kernel

def trees1 : List Edge := [
  ⟨2, 41, 1, 46, 1, 2087716179334099, true⟩,
  ⟨2, 41, 1, 72, 2, 959018656123528, true⟩,
  ⟨2, 39, 1, 72, 2, 1881506708401896, false⟩,
  ⟨3, 1, 0, 15, 1, 90396299471300, true⟩,
  ⟨3, 1, 0, 34, 1, 160765009169861, true⟩,
  ⟨3, 1, 0, 72, 0, 581390082292420, true⟩,
  ⟨4, 1, 1, 68, 2, 653953017772997, true⟩,
  ⟨5, 1, 2, 44, 0, 653953017772997, true⟩,
  ⟨5, 6, 2, 44, 0, 706146945936588, false⟩,
  ⟨5, 44, 0, 54, 1, 190468692325899, true⟩,
  ⟨5, 6, 2, 28, 0, 1221437254726860, true⟩,
  ⟨6, 2, 0, 25, 1, 915639071986579, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees1OK : checkedEdges instanceRows rank trees1 = true := by
  decide +kernel

def trees2 : List Edge := [
  ⟨6, 2, 0, 66, 1, 935427994483607, true⟩,
  ⟨6, 51, 2, 66, 1, 847471233514132, false⟩,
  ⟨7, 2, 1, 12, 2, 1285565109257320, true⟩,
  ⟨7, 2, 1, 30, 2, 1329735469730408, true⟩,
  ⟨8, 3, 0, 40, 2, 88197813090508, true⟩,
  ⟨8, 3, 0, 69, 0, 91802912630948, true⟩,
  ⟨8, 21, 1, 69, 0, 1977869310651540, false⟩,
  ⟨9, 3, 1, 10, 2, 1328464159115464, true⟩,
  ⟨9, 3, 1, 72, 1, 1178930562017484, true⟩,
  ⟨9, 10, 2, 50, 0, 20371387513300, true⟩,
  ⟨9, 25, 2, 72, 1, 1327364648676396, false⟩,
  ⟨9, 13, 2, 50, 0, 1336059943300138, false⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees2OK : checkedEdges instanceRows rank trees2 = true := by
  decide +kernel

def trees3 : List Edge := [
  ⟨9, 21, 2, 56, 1, 1221299815773412, true⟩,
  ⟨10, 3, 2, 26, 1, 564017890142412, true⟩,
  ⟨10, 3, 2, 38, 1, 91802912630948, true⟩,
  ⟨10, 26, 1, 65, 1, 915052809830901, true⟩,
  ⟨11, 4, 0, 43, 2, 753272616855083, true⟩,
  ⟨11, 4, 0, 57, 2, 1281183153202216, true⟩,
  ⟨11, 4, 0, 62, 1, 1336159935096107, true⟩,
  ⟨11, 43, 2, 44, 2, 1533561110971381, true⟩,
  ⟨12, 4, 1, 54, 0, 190331253368363, true⟩,
  ⟨12, 51, 0, 54, 0, 1318567084492139, false⟩,
  ⟨13, 4, 2, 8, 0, 91012861189589, true⟩,
  ⟨13, 4, 2, 35, 1, 1328635958106824, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees3OK : checkedEdges instanceRows rank trees3 = true := by
  decide +kernel

def trees4 : List Edge := [
  ⟨13, 4, 2, 66, 0, 933228971219925, true⟩,
  ⟨14, 5, 0, 45, 0, 1175665470353962, true⟩,
  ⟨14, 10, 0, 22, 1, 1595779176137515, true⟩,
  ⟨15, 5, 1, 70, 2, 1175665470353962, true⟩,
  ⟨15, 13, 1, 31, 1, 847572167846548, true⟩,
  ⟨15, 13, 1, 53, 0, 958535059797559, true⟩,
  ⟨15, 27, 2, 53, 0, 95408767008213, false⟩,
  ⟨16, 5, 2, 20, 0, 1175665470353962, true⟩,
  ⟨16, 20, 0, 48, 0, 95511846223319, true⟩,
  ⟨17, 6, 1, 26, 2, 923335654437683, true⟩,
  ⟨17, 17, 2, 26, 2, 915636924502995, false⟩,
  ⟨17, 26, 2, 39, 2, 1881511003238120, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees4OK : checkedEdges instanceRows rank trees4 = true := by
  decide +kernel

def trees5 : List Edge := [
  ⟨18, 7, 0, 36, 0, 1150345536941068, true⟩,
  ⟨18, 7, 0, 47, 0, 1145945347140812, true⟩,
  ⟨18, 7, 0, 69, 1, 1220761098973676, true⟩,
  ⟨18, 36, 0, 64, 2, 232265522818533, true⟩,
  ⟨18, 20, 1, 64, 2, 95511846223319, false⟩,
  ⟨19, 7, 1, 8, 2, 467410330519091, true⟩,
  ⟨19, 7, 1, 53, 1, 923333507348023, true⟩,
  ⟨20, 8, 1, 10, 1, 95408766516693, true⟩,
  ⟨20, 8, 1, 15, 2, 1216502363634124, true⟩,
  ⟨20, 10, 1, 48, 1, 1593344455377450, true⟩,
  ⟨20, 10, 1, 55, 1, 2153087654374935, true⟩,
  ⟨20, 55, 1, 62, 2, 847466937632484, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees5OK : checkedEdges instanceRows rank trees5 = true := by
  decide +kernel

def trees6 : List Edge := [
  ⟨20, 29, 0, 62, 2, 961799075845095, false⟩,
  ⟨21, 9, 0, 23, 1, 1316265516545323, true⟩,
  ⟨21, 9, 0, 30, 0, 915639069889299, true⟩,
  ⟨22, 9, 1, 36, 2, 1318464002929963, true⟩,
  ⟨22, 9, 1, 47, 2, 2161882266752603, true⟩,
  ⟨22, 32, 2, 36, 2, 917835947890167, false⟩,
  ⟨22, 12, 0, 47, 2, 2162569463617243, false⟩,
  ⟨22, 43, 1, 47, 2, 657767088946391, false⟩,
  ⟨23, 9, 2, 16, 0, 1292180278684908, true⟩,
  ⟨23, 9, 2, 31, 0, 865130119490196, true⟩,
  ⟨23, 9, 2, 36, 1, 655052531497959, true⟩,
  ⟨23, 16, 0, 71, 2, 924437304103891, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees6OK : checkedEdges instanceRows rank trees6 = true := by
  decide +kernel

def trees7 : List Edge := [
  ⟨23, 33, 0, 36, 1, 2078920086311911, false⟩,
  ⟨23, 36, 1, 70, 0, 1175667743175210, true⟩,
  ⟨24, 11, 0, 35, 0, 1564358431790490, true⟩,
  ⟨24, 11, 0, 46, 2, 996385240616405, true⟩,
  ⟨24, 11, 0, 61, 2, 1898003900890443, true⟩,
  ⟨25, 11, 2, 37, 2, 1564358431790490, true⟩,
  ⟨25, 11, 2, 63, 0, 1898003900890443, true⟩,
  ⟨25, 24, 1, 37, 2, 1291264833025260, false⟩,
  ⟨25, 37, 2, 38, 2, 2084400521959029, true⟩,
  ⟨26, 12, 1, 22, 2, 17844276116682, true⟩,
  ⟨26, 12, 1, 59, 2, 1977182048775324, true⟩,
  ⟨26, 13, 0, 22, 2, 89076330965290, false⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees7OK : checkedEdges instanceRows rank trees7 = true := by
  decide +kernel

def trees8 : List Edge := [
  ⟨26, 13, 0, 29, 1, 1493972463702298, true⟩,
  ⟨26, 13, 0, 37, 0, 1564358387750170, true⟩,
  ⟨26, 13, 0, 58, 0, 1479146263855412, true⟩,
  ⟨26, 14, 0, 37, 0, 1292452883279020, false⟩,
  ⟨26, 27, 0, 37, 0, 202565326572232, false⟩,
  ⟨27, 14, 1, 16, 1, 1292178005372076, true⟩,
  ⟨28, 14, 2, 41, 0, 1289978977922092, true⟩,
  ⟨28, 22, 0, 41, 0, 2154786328573495, false⟩,
  ⟨28, 41, 0, 47, 1, 1733764111481546, true⟩,
  ⟨28, 41, 0, 50, 1, 123983446997963, true⟩,
  ⟨28, 22, 0, 26, 0, 1538501488038517, true⟩,
  ⟨28, 22, 0, 68, 0, 1600074676065899, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees8OK : checkedEdges instanceRows rank trees8 = true := by
  decide +kernel

def trees9 : List Edge := [
  ⟨28, 26, 0, 49, 2, 1978006481169564, true⟩,
  ⟨29, 15, 0, 40, 0, 88197276219852, true⟩,
  ⟨29, 15, 0, 65, 0, 1335644807871432, true⟩,
  ⟨30, 16, 2, 50, 2, 1292178139589868, true⟩,
  ⟨30, 43, 0, 50, 2, 1284466531042540, false⟩,
  ⟨30, 50, 2, 64, 0, 1336057930034730, true⟩,
  ⟨30, 18, 0, 43, 0, 1844124516690984, false⟩,
  ⟨30, 43, 0, 52, 1, 1533561245193207, true⟩,
  ⟨31, 17, 0, 25, 0, 915636924502995, true⟩,
  ⟨32, 17, 1, 71, 0, 915636924502995, true⟩,
  ⟨33, 18, 2, 52, 0, 2156559623883304, true⟩,
  ⟨34, 29, 2, 61, 1, 961799075845095, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees9OK : checkedEdges instanceRows rank trees9 = true := by
  decide +kernel

def trees10 : List Edge := [
  ⟨34, 61, 1, 67, 2, 1884809778117963, true⟩,
  ⟨35, 19, 1, 27, 1, 1030454632614440, true⟩,
  ⟨36, 19, 2, 20, 2, 95443126746581, true⟩,
  ⟨36, 19, 2, 54, 2, 923370014012727, true⟩,
  ⟨36, 23, 2, 54, 2, 1316299878380843, false⟩,
  ⟨36, 31, 2, 54, 2, 1336091215623467, false⟩,
  ⟨37, 21, 0, 28, 1, 1221299815773412, true⟩,
  ⟨37, 21, 0, 49, 1, 1150942077320396, true⟩,
  ⟨37, 42, 2, 49, 1, 1316402957595947, false⟩,
  ⟨38, 23, 0, 49, 0, 1316265518642475, true⟩,
  ⟨38, 49, 0, 59, 1, 194627690007397, true⟩,
  ⟨39, 24, 2, 28, 2, 1220887498913004, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees10OK : checkedEdges instanceRows rank trees10 = true := by
  decide +kernel

def trees11 : List Edge := [
  ⟨40, 30, 1, 44, 1, 915639071986451, true⟩,
  ⟨40, 30, 1, 62, 0, 1291061593664538, true⟩,
  ⟨40, 30, 1, 63, 2, 1150341252721676, true⟩,
  ⟨41, 32, 0, 58, 2, 199262507839205, true⟩,
  ⟨41, 32, 0, 65, 2, 1879311979981544, true⟩,
  ⟨42, 32, 1, 35, 2, 917251833087221, true⟩,
  ⟨43, 33, 1, 46, 0, 2078920086311911, true⟩,
  ⟨44, 33, 2, 45, 2, 917220420193749, true⟩,
  ⟨44, 33, 2, 57, 0, 2078920086311911, true⟩,
  ⟨45, 34, 0, 42, 1, 1281218585507115, true⟩,
  ⟨45, 34, 0, 56, 0, 89312564689227, true⟩,
  ⟨45, 34, 0, 67, 1, 1849608226159947, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees11OK : checkedEdges instanceRows rank trees11 = true := by
  decide +kernel

def trees12 : List Edge := [
  ⟨46, 37, 1, 60, 1, 202565393681096, true⟩,
  ⟨47, 38, 0, 41, 2, 1538501622257269, true⟩,
  ⟨47, 38, 0, 60, 0, 91803449502892, true⟩,
  ⟨47, 38, 0, 61, 0, 1151440797903912, true⟩,
  ⟨47, 41, 2, 48, 2, 2015823209466408, true⟩,
  ⟨48, 45, 1, 66, 2, 640174902899925, true⟩,
  ⟨48, 45, 1, 68, 1, 1318599833572971, true⟩,
  ⟨49, 52, 2, 57, 1, 1533562318935031, true⟩,
  ⟨50, 55, 2, 56, 2, 165768636331748, true⟩,
  ⟨50, 55, 2, 58, 1, 88264121827828, true⟩,
  ⟨50, 55, 2, 59, 0, 851282209041564, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees12OK : checkedEdges instanceRows rank trees12 = true := by
  decide +kernel

def forest : List Edge := trees0 ++ trees1 ++ trees2 ++ trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11 ++ trees12

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem verifiedForest : checkedEdges instanceRows rank forest = true :=
  checkedEdges_append (a := trees0) (b := trees1 ++ trees2 ++ trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11 ++ trees12) trees0OK (checkedEdges_append (a := trees1) (b := trees2 ++ trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11 ++ trees12) trees1OK (checkedEdges_append (a := trees2) (b := trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11 ++ trees12) trees2OK (checkedEdges_append (a := trees3) (b := trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11 ++ trees12) trees3OK (checkedEdges_append (a := trees4) (b := trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11 ++ trees12) trees4OK (checkedEdges_append (a := trees5) (b := trees6 ++ trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11 ++ trees12) trees5OK (checkedEdges_append (a := trees6) (b := trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11 ++ trees12) trees6OK (checkedEdges_append (a := trees7) (b := trees8 ++ trees9 ++ trees10 ++ trees11 ++ trees12) trees7OK (checkedEdges_append (a := trees8) (b := trees9 ++ trees10 ++ trees11 ++ trees12) trees8OK (checkedEdges_append (a := trees9) (b := trees10 ++ trees11 ++ trees12) trees9OK (checkedEdges_append (a := trees10) (b := trees11 ++ trees12) trees10OK (checkedEdges_append (a := trees11) (b := trees12) trees11OK (trees12OK))))))))))))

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
theorem tooMany : 2 * 75 < forest.length := by
  decide +kernel

end PEqualNP.Outside.L_lib_27738_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27738 : (
¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 5], [7, 9, 11], [13, 14, 0], [16, 18, 20], [22, 24, 27], [28, 30, 32], [0, 35, 10], [37, 38, 1], [27, 40, 38], [43, 45, 46], [29, 41, 18], [48, 18, 50], [44, 52, 15], [52, 31, 18], [53, 55, 57], [59, 6, 40], [47, 55, 60], [63, 65, 35], [61, 50, 67], [68, 70, 73], [33, 37, 72], [74, 16, 18], [57, 28, 53], [77, 42, 73], [77, 50, 78], [63, 13, 19], [56, 21, 34], [53, 70, 30], [11, 75, 79], [40, 53, 68], [43, 80, 14], [47, 31, 73], [82, 85, 45], [47, 87, 89], [91, 6, 0], [48, 27, 84], [36, 47, 45], [53, 92, 51], [94, 21, 51], [0, 4, 35], [59, 5, 17], [57, 5, 95], [19, 90, 75], [60, 45, 22], [11, 80, 23], [29, 96, 88], [86, 4, 48], [36, 56, 44], [32, 41, 95], [77, 75, 57], [18, 56, 61], [25, 2, 12], [67, 60, 99], [31, 39, 1], [25, 11, 73], [0, 40, 100], [91, 18, 100], [89, 99, 22], [53, 101, 82], [100, 77, 52], [94, 92, 1], [94, 69, 48], [80, 22, 41], [50, 0, 81], [60, 1, 37], [58, 21, 82], [26, 12, 96], [6, 90, 68], [56, 96, 9], [17, 37, 0], [46, 58, 30], [64, 28, 46], [7, 19, 5]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 75)
) := by
  intro h
  obtain ⟨C, f, ⟨hSquare, hBad, _, hMap⟩, hSize⟩ := h PEqualNP.Outside.L_lib_27738_aux.instanceRows rfl
  have bound := PEqualNP.Outside.L_lib_27738_aux.charge_bound PEqualNP.Outside.L_lib_27738_aux.rank PEqualNP.Outside.L_lib_27738_aux.forest
    PEqualNP.Outside.L_lib_27738_aux.childrenOK (PEqualNP.Outside.L_lib_27738_aux.checkedEdges_sound PEqualNP.Outside.L_lib_27738_aux.verifiedForest) PEqualNP.Outside.L_lib_27738_aux.shapeOK hSquare hBad hMap
  have excess := PEqualNP.Outside.L_lib_27738_aux.tooMany
  omega
