import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27718_aux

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
  [1, 3, 5], [7, 9, 10], [12, 14, 3], [16, 18, 21], [19, 23, 6], [24, 1, 27], [21, 15, 29], [12, 24, 30], 
  [33, 35, 25], [4, 36, 39], [41, 4, 42], [24, 26, 45], [9, 6, 46], [4, 48, 3], [47, 51, 32], [53, 54, 56], 
  [7, 15, 35], [3, 0, 40], [24, 17, 58], [60, 40, 9], [44, 62, 65], [57, 67, 35], [69, 13, 15], 
  [70, 57, 63], [21, 32, 57], [72, 46, 67], [10, 56, 73], [75, 27, 68], [50, 29, 77], [42, 78, 23], 
  [81, 44, 37], [82, 47, 84], [60, 43, 31], [2, 31, 79], [81, 87, 34], [56, 59, 87], [63, 44, 75], 
  [13, 23, 19], [72, 41, 28], [89, 11, 91], [85, 36, 53], [25, 46, 61], [41, 8, 74], [62, 22, 46], 
  [25, 90, 34], [7, 22, 8], [24, 19, 9], [11, 88, 3], [0, 13, 46], [8, 59, 84], [37, 71, 10], [25, 77, 15], 
  [39, 10, 23], [79, 68, 24], [77, 72, 64], [87, 41, 79], [51, 34, 44], [43, 40, 66], [49, 9, 89], 
  [55, 58, 2], [87, 6, 44], [0, 61, 11], [37, 64, 22], [64, 50, 88], [83, 61, 31], [66, 76, 81], 
  [20, 48, 81]
]

def levels : List (List ℕ) := [
  [0, 0, 0], [0, 0, 0], [0, 0, 2], [0, 0, 0], [3, 0, 0], [0, 3, 0], [1, 2, 0], [2, 3, 0], [0, 0, 2], 
  [0, 0, 0], [0, 1, 0], [4, 1, 0], [3, 2, 0], [1, 0, 3], [1, 0, 1], [0, 0, 0], [2, 1, 1], [1, 2, 1], 
  [2, 1, 0], [0, 2, 1], [1, 0, 0], [2, 0, 2], [0, 2, 2], [0, 1, 1], [2, 1, 1], [0, 3, 3], [2, 1, 1], 
  [0, 1, 1], [3, 2, 0], [2, 0, 1], [0, 1, 2], [0, 0, 0], [1, 1, 1], [1, 1, 1], [1, 0, 1], [3, 1, 1], 
  [1, 2, 1], [1, 3, 1], [2, 2, 1], [0, 2, 0], [1, 1, 1], [1, 0, 1], [2, 4, 1], [1, 0, 1], [4, 1, 1], 
  [1, 2, 2], [3, 2, 2], [0, 2, 2], [1, 1, 2], [3, 1, 1], [3, 1, 3], [4, 1, 1], [1, 1, 0], [2, 1, 4], 
  [2, 2, 1], [1, 2, 1], [1, 2, 1], [3, 2, 1], [1, 2, 1], [1, 1, 3], [1, 1, 1], [1, 2, 1], [2, 1, 0], 
  [1, 2, 1], [1, 2, 2], [2, 2, 1], [2, 1, 1]
]

def rank : Rank := fun p => (levels.getD p.1 []).getD p.2 0

def trees0 : List Edge := [
  ⟨0, 0, 0, 48, 0, 48394647417472, true⟩,
  ⟨0, 0, 0, 61, 0, 48385009054336, true⟩,
  ⟨0, 5, 1, 17, 1, 46386024045244, false⟩,
  ⟨0, 17, 1, 48, 0, 41300032337810, false⟩,
  ⟨1, 0, 1, 17, 0, 46884253432456, true⟩,
  ⟨1, 0, 1, 33, 0, 38497971892880, true⟩,
  ⟨1, 2, 2, 13, 2, 30865726213625, true⟩,
  ⟨1, 2, 2, 33, 0, 37399182471636, false⟩,
  ⟨1, 2, 2, 59, 2, 39625109922260, true⟩,
  ⟨1, 17, 0, 47, 2, 4228448934009, true⟩,
  ⟨2, 0, 2, 13, 0, 51286570267264, true⟩,
  ⟨2, 9, 0, 10, 1, 47329477023353, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees0OK : checkedEdges instanceRows rank trees0 = true := by
  decide +kernel
def trees1 : List Edge := [
  ⟨3, 1, 0, 45, 0, 21554294036325, true⟩,
  ⟨3, 1, 0, 60, 1, 24173122268582, true⟩,
  ⟨3, 12, 1, 60, 1, 39366300432180, false⟩,
  ⟨3, 16, 0, 60, 1, 38533087197044, false⟩,
  ⟨4, 1, 1, 19, 2, 25953020024677, true⟩,
  ⟨4, 12, 0, 42, 1, 24182555479401, true⟩,
  ⟨4, 12, 0, 58, 1, 30900102728171, false⟩,
  ⟨4, 19, 2, 45, 2, 41190883175810, true⟩,
  ⟨4, 19, 2, 46, 2, 41195178141570, true⟩,
  ⟨4, 19, 2, 58, 1, 23237546394054, true⟩,
  ⟨4, 49, 0, 58, 1, 21974112996715, false⟩,
  ⟨5, 1, 2, 52, 1, 46229964870233, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees1OK : checkedEdges instanceRows rank trees1 = true := by
  decide +kernel
def trees2 : List Edge := [
  ⟨5, 1, 2, 61, 2, 21846295653726, true⟩,
  ⟨5, 26, 0, 50, 2, 24148067913035, true⟩,
  ⟨5, 26, 0, 61, 2, 23484490679766, false⟩,
  ⟨5, 39, 1, 61, 2, 5832076682580, false⟩,
  ⟨6, 2, 0, 37, 0, 32969561706027, true⟩,
  ⟨6, 2, 0, 48, 1, 24037457308990, true⟩,
  ⟨6, 7, 0, 37, 0, 29635644427821, false⟩,
  ⟨6, 22, 1, 37, 0, 28701121191465, false⟩,
  ⟨7, 2, 1, 16, 1, 19775070899518, true⟩,
  ⟨7, 2, 1, 51, 2, 41702174945798, true⟩,
  ⟨7, 6, 1, 16, 1, 29360732903981, false⟩,
  ⟨7, 16, 1, 22, 2, 23602942289238, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees2OK : checkedEdges instanceRows rank trees2 = true := by
  decide +kernel
def trees3 : List Edge := [
  ⟨8, 3, 0, 18, 1, 30075561118825, true⟩,
  ⟨9, 3, 1, 37, 2, 29635644427369, true⟩,
  ⟨9, 4, 0, 46, 1, 9112881119357, false⟩,
  ⟨9, 37, 2, 46, 1, 48814230462612, true⟩,
  ⟨10, 3, 2, 6, 0, 57191465546646, true⟩,
  ⟨10, 6, 0, 24, 0, 48361717766697, true⟩,
  ⟨10, 6, 0, 66, 0, 47131214559785, true⟩,
  ⟨11, 4, 1, 29, 2, 9182473323901, true⟩,
  ⟨11, 29, 2, 45, 1, 39215197934035, true⟩,
  ⟨11, 37, 1, 45, 1, 41190664807828, false⟩,
  ⟨12, 5, 0, 41, 0, 44686303947403, true⟩,
  ⟨12, 7, 1, 8, 2, 30769447898669, false⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees3OK : checkedEdges instanceRows rank trees3 = true := by
  decide +kernel
def trees4 : List Edge := [
  ⟨12, 7, 1, 11, 0, 30633887936044, true⟩,
  ⟨12, 7, 1, 44, 0, 29670008237612, true⟩,
  ⟨12, 7, 1, 51, 0, 46564265257148, true⟩,
  ⟨12, 7, 1, 53, 2, 46581445126204, true⟩,
  ⟨12, 8, 2, 41, 0, 62278452169355, false⟩,
  ⟨12, 18, 0, 41, 0, 10285408718201, false⟩,
  ⟨12, 18, 0, 46, 0, 30075527499113, true⟩,
  ⟨13, 5, 2, 11, 1, 55562861105622, true⟩,
  ⟨13, 5, 2, 27, 1, 55668092260822, true⟩,
  ⟨14, 6, 2, 38, 2, 29395041524265, true⟩,
  ⟨14, 28, 1, 38, 2, 46394629167785, false⟩,
  ⟨15, 7, 2, 32, 2, 46411793918140, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees4OK : checkedEdges instanceRows rank trees4 = true := by
  decide +kernel
def trees5 : List Edge := [
  ⟨15, 7, 2, 33, 1, 4381774400828, true⟩,
  ⟨15, 33, 1, 64, 2, 46195812364950, true⟩,
  ⟨16, 8, 0, 14, 2, 67054388415115, true⟩,
  ⟨16, 8, 0, 24, 1, 57191465541846, true⟩,
  ⟨17, 8, 1, 16, 2, 30901218871465, true⟩,
  ⟨17, 8, 1, 34, 2, 22007089250518, true⟩,
  ⟨17, 8, 1, 44, 2, 40698736328918, true⟩,
  ⟨17, 16, 2, 56, 1, 38499767842132, true⟩,
  ⟨17, 21, 2, 34, 2, 38094470148742, false⟩,
  ⟨18, 9, 1, 40, 1, 28637779335033, true⟩,
  ⟨18, 30, 2, 40, 1, 46228896772796, false⟩,
  ⟨18, 30, 2, 50, 0, 46229232317076, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees5OK : checkedEdges instanceRows rank trees5 = true := by
  decide +kernel
def trees6 : List Edge := [
  ⟨18, 40, 1, 62, 0, 57314134048982, true⟩,
  ⟨19, 9, 2, 52, 0, 41735259810182, true⟩,
  ⟨20, 10, 0, 17, 2, 46229965395837, true⟩,
  ⟨20, 17, 2, 19, 1, 41667621937798, true⟩,
  ⟨20, 17, 2, 38, 1, 57884294363014, true⟩,
  ⟨20, 17, 2, 42, 0, 43987164394118, true⟩,
  ⟨20, 17, 2, 55, 1, 44691539030662, true⟩,
  ⟨20, 17, 2, 57, 1, 59028046672518, true⟩,
  ⟨21, 10, 2, 32, 1, 22695669786754, true⟩,
  ⟨21, 29, 0, 32, 1, 32384377677958, false⟩,
  ⟨21, 29, 0, 57, 0, 13510944147561, true⟩,
  ⟨22, 11, 2, 20, 0, 48234680696617, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees6OK : checkedEdges instanceRows rank trees6 = true := by
  decide +kernel
def trees7 : List Edge := [
  ⟨22, 11, 2, 30, 1, 37974986748374, true⟩,
  ⟨22, 11, 2, 56, 2, 29736218293884, true⟩,
  ⟨22, 11, 2, 60, 2, 38532311185020, true⟩,
  ⟨22, 20, 0, 36, 1, 39597413097682, true⟩,
  ⟨23, 12, 2, 14, 0, 39366300432180, true⟩,
  ⟨23, 14, 0, 48, 2, 22774014118275, true⟩,
  ⟨23, 25, 1, 48, 2, 23804470529411, false⟩,
  ⟨23, 41, 1, 43, 2, 23754929479033, true⟩,
  ⟨24, 13, 1, 58, 0, 29146934564987, true⟩,
  ⟨24, 13, 1, 66, 1, 31835338804587, true⟩,
  ⟨25, 14, 1, 56, 0, 23073572883902, true⟩,
  ⟨25, 28, 0, 63, 1, 23372819588438, false⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees7OK : checkedEdges instanceRows rank trees7 = true := by
  decide +kernel
def trees8 : List Edge := [
  ⟨25, 56, 0, 63, 1, 32425146229382, true⟩,
  ⟨26, 15, 0, 40, 2, 59357443239302, true⟩,
  ⟨27, 15, 1, 59, 0, 46195678147220, true⟩,
  ⟨28, 15, 2, 23, 1, 46194604405396, true⟩,
  ⟨28, 15, 2, 24, 2, 29635375930921, true⟩,
  ⟨28, 15, 2, 26, 1, 29291778562601, true⟩,
  ⟨28, 21, 0, 23, 1, 46186163401366, false⟩,
  ⟨28, 21, 0, 35, 0, 38092280722070, true⟩,
  ⟨29, 18, 2, 35, 1, 10285408750969, true⟩,
  ⟨29, 18, 2, 49, 1, 13177278631273, true⟩,
  ⟨29, 18, 2, 59, 1, 32968487964011, true⟩,
  ⟨30, 19, 0, 32, 0, 37966114994068, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees8OK : checkedEdges instanceRows rank trees8 = true := by
  decide +kernel
def trees9 : List Edge := [
  ⟨30, 19, 0, 41, 2, 21829911715193, true⟩,
  ⟨30, 32, 0, 61, 1, 13596763285820, true⟩,
  ⟨30, 32, 0, 64, 1, 38532331664022, true⟩,
  ⟨31, 20, 1, 23, 2, 57189582356950, true⟩,
  ⟨31, 20, 1, 36, 0, 24083651855683, true⟩,
  ⟨31, 20, 1, 43, 0, 37947858754937, true⟩,
  ⟨32, 20, 2, 54, 2, 46293682256572, true⟩,
  ⟨32, 20, 2, 62, 1, 13041722867241, true⟩,
  ⟨32, 20, 2, 63, 0, 32420868105862, true⟩,
  ⟨33, 21, 1, 57, 2, 37390053601942, true⟩,
  ⟨33, 25, 2, 65, 0, 46564240078716, false⟩,
  ⟨33, 57, 2, 65, 0, 31285618052649, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees9OK : checkedEdges instanceRows rank trees9 = true := by
  decide +kernel
def trees10 : List Edge := [
  ⟨34, 22, 0, 27, 2, 46765801888297, true⟩,
  ⟨34, 22, 0, 53, 1, 47672031065660, true⟩,
  ⟨35, 23, 0, 50, 1, 65979235033558, true⟩,
  ⟨36, 25, 0, 26, 2, 23804472626563, true⟩,
  ⟨36, 26, 2, 38, 0, 12015562021417, true⟩,
  ⟨36, 26, 2, 54, 1, 46925022501545, true⟩,
  ⟨37, 27, 0, 36, 2, 46782981757481, true⟩,
  ⟨37, 27, 0, 42, 2, 21846160379257, true⟩,
  ⟨38, 28, 2, 51, 1, 46970152688297, true⟩,
  ⟨38, 51, 1, 54, 0, 23117304161622, true⟩,
  ⟨38, 51, 1, 65, 1, 28666703449465, true⟩,
  ⟨39, 29, 1, 33, 2, 23487566753084, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees10OK : checkedEdges instanceRows rank trees10 = true := by
  decide +kernel
def trees11 : List Edge := [
  ⟨39, 29, 1, 55, 2, 28811015874750, true⟩,
  ⟨39, 53, 0, 55, 2, 29120255654444, false⟩,
  ⟨40, 30, 0, 34, 0, 44451088163462, true⟩
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem trees11OK : checkedEdges instanceRows rank trees11 = true := by
  decide +kernel

def forest : List Edge := trees0 ++ trees1 ++ trees2 ++ trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem verifiedForest : checkedEdges instanceRows rank forest = true :=
  checkedEdges_append (a := trees0) (b := trees1 ++ trees2 ++ trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11) trees0OK (checkedEdges_append (a := trees1) (b := trees2 ++ trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11) trees1OK (checkedEdges_append (a := trees2) (b := trees3 ++ trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11) trees2OK (checkedEdges_append (a := trees3) (b := trees4 ++ trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11) trees3OK (checkedEdges_append (a := trees4) (b := trees5 ++ trees6 ++ trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11) trees4OK (checkedEdges_append (a := trees5) (b := trees6 ++ trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11) trees5OK (checkedEdges_append (a := trees6) (b := trees7 ++ trees8 ++ trees9 ++ trees10 ++ trees11) trees6OK (checkedEdges_append (a := trees7) (b := trees8 ++ trees9 ++ trees10 ++ trees11) trees7OK (checkedEdges_append (a := trees8) (b := trees9 ++ trees10 ++ trees11) trees8OK (checkedEdges_append (a := trees9) (b := trees10 ++ trees11) trees9OK (checkedEdges_append (a := trees10) (b := trees11) trees10OK (trees11OK)))))))))))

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
theorem tooMany : 2 * 67 < forest.length := by
  decide +kernel

end PEqualNP.Outside.L_lib_27718_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_27718 :
    ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [7, 9, 10], [12, 14, 3], [16, 18, 21], [19, 23, 6], [24, 1, 27], [21, 15, 29], [12, 24, 30], [33, 35, 25], [4, 36, 39], [41, 4, 42], [24, 26, 45], [9, 6, 46], [4, 48, 3], [47, 51, 32], [53, 54, 56], [7, 15, 35], [3, 0, 40], [24, 17, 58], [60, 40, 9], [44, 62, 65], [57, 67, 35], [69, 13, 15], [70, 57, 63], [21, 32, 57], [72, 46, 67], [10, 56, 73], [75, 27, 68], [50, 29, 77], [42, 78, 23], [81, 44, 37], [82, 47, 84], [60, 43, 31], [2, 31, 79], [81, 87, 34], [56, 59, 87], [63, 44, 75], [13, 23, 19], [72, 41, 28], [89, 11, 91], [85, 36, 53], [25, 46, 61], [41, 8, 74], [62, 22, 46], [25, 90, 34], [7, 22, 8], [24, 19, 9], [11, 88, 3], [0, 13, 46], [8, 59, 84], [37, 71, 10], [25, 77, 15], [39, 10, 23], [79, 68, 24], [77, 72, 64], [87, 41, 79], [51, 34, 44], [43, 40, 66], [49, 9, 89], [55, 58, 2], [87, 6, 44], [0, 61, 11], [37, 64, 22], [64, 50, 88], [83, 61, 31], [66, 76, 81], [20, 48, 81]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 67) := by
  intro h
  obtain ⟨C, f, ⟨hSquare, hBad, _, hMap⟩, hSize⟩ := h PEqualNP.Outside.L_lib_27718_aux.instanceRows rfl
  have bound := PEqualNP.Outside.L_lib_27718_aux.charge_bound PEqualNP.Outside.L_lib_27718_aux.rank PEqualNP.Outside.L_lib_27718_aux.forest
    PEqualNP.Outside.L_lib_27718_aux.childrenOK (PEqualNP.Outside.L_lib_27718_aux.checkedEdges_sound PEqualNP.Outside.L_lib_27718_aux.verifiedForest) PEqualNP.Outside.L_lib_27718_aux.shapeOK hSquare hBad hMap
  have excess := PEqualNP.Outside.L_lib_27718_aux.tooMany
  omega
