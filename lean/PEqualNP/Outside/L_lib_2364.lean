import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2364

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)

variable {X : Type} {I J : Type}
abbrev Reg (X : Type) := Set (X → Prop)

inductive Plan : Reg X → Nat → Nat → (Reg X → Prop) → Prop
  | done {S K} : K S → Plan S 0 0 K
  | conj {S : Reg X} {a b : X → Prop} : a ∈ S → b ∈ S →
      Plan S 1 0 (fun T => (fun x => a x ∧ b x) ∈ T)
  | disj {S : Reg X} {a b : X → Prop} : a ∈ S → b ∈ S →
      Plan S 1 0 (fun T => (fun x => a x ∨ b x) ∈ T)
  | neg {S : Reg X} {a : X → Prop} : a ∈ S → Plan S 1 1 (fun T => (fun x => ¬a x) ∈ T)
  | bind {S k n l m K H} : Plan S k n K →
      (∀ T, S ⊆ T → K T → Plan T l m H) → Plan S (k+l) (n+m) H
  | bound {S k n l m K} : Plan S k n K → k ≤ l → n ≤ m → Plan S l m K

theorem Plan.map {S : Reg X} {k n K H} (p : Plan S k n K)
    (f : ∀ T, S ⊆ T → K T → H T) : Plan S k n H :=
  p.bind fun T h v => .done (f T h v)

theorem equivReg {S : Reg X} {a b : X → Prop} (h : a ∈ S)
    (e : ∀ x, a x ↔ b x) : b ∈ S :=
  (funext fun x => propext (e x)) ▸ h

theorem many (s : Finset I) (a : I → X → Prop) {S : Reg X} {k}
    (f : ∀ T, S ⊆ T → ∀ i ∈ s, Plan T k 0 (fun U => a i ∈ U)) :
    Plan S (s.card*k) 0 (fun T => ∀ i ∈ s, a i ∈ T) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Plan.done (S := S) (K := fun T => ∀ i ∈ (∅ : Finset I), a i ∈ T)
      (by simp))
  | @insert i s hi ih =>
    have p := ih (fun T h j hj => f T h j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul]
    apply p.bind (m := 0)
    intro T h ht
    apply (f T h i (Finset.mem_insert_self ..)).map
    intro U u hu j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hu
    · exact u (ht j hj)

theorem foldReg (s : Finset I) (a : I → X → Prop) (all : Bool) {S : Reg X}
    (base : (fun _ : X => all = true) ∈ S) (h : ∀ i ∈ s, a i ∈ S) :
    Plan S s.card 0 (fun T => (fun x =>
      if all then ∀ i ∈ s, a i x else ∃ i ∈ s, a i x) ∈ T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty]
    apply Plan.done
    apply equivReg base
    cases all <;> simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    apply (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))).bind (m := 0)
    intro T sub ht
    have a' := sub (h i (Finset.mem_insert_self ..))
    cases all
    · apply (Plan.disj a' ht).map
      intro U _ hu
      exact equivReg hu (by simp)
    · apply (Plan.conj a' ht).map
      intro U _ hu
      exact equivReg hu (by simp)

theorem groupReg (s : Finset I) (key : I → J) (a : I → X → Prop) {S : Reg X}
    (base : (fun _ : X => False) ∈ S) (h : ∀ i ∈ s, a i ∈ S) :
    Plan S s.card 0 (fun T => ∀ j, (fun x => ∃ i ∈ s, key i = j ∧ a i x) ∈ T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty]
    exact .done (by simpa using fun _ : J => base)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    apply (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))).bind (m := 0)
    intro T sub ht
    apply (Plan.disj (sub (h i (Finset.mem_insert_self ..))) (ht (key i))).map
    intro U tu hu j
    by_cases e : key i = j
    · subst j
      exact equivReg hu (by simp)
    · exact equivReg (tu (ht j)) (by simp [e])

def Has (b : Nat) (z : X → List Bool) (gs : List Gate) : Reg X := {a |
  ∃ i : Fin (b+gs.length), ∀ x, ((Circuit.mk gs 0).wires (z x)).getD i false = true ↔ a x}

def Safe (b : Nat) (gs : List Gate) := FanInTwo ⟨gs,0⟩ ∧ ReadsBack b ⟨gs,0⟩

theorem wlen (gs : List Gate) (z : List Bool) :
    ((Circuit.mk gs 0).wires z).length = z.length + gs.length := by
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) z).length = _
  induction gs generalizing z with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons, ih]; simp; omega

theorem appendGate {b : Nat} {z : X → List Bool} (hz : ∀ x, (z x).length = b)
    {gs : List Gate} (hs : Safe b gs) (g : Gate) (a : X → Prop)
    (hf : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hl : g.inputs.length ≤ 2) (hb : ∀ i ∈ g.inputs, i < b+gs.length)
    (hv : ∀ x, g.op.eval (g.inputs.map fun i =>
      ((Circuit.mk gs 0).wires (z x)).getD i false) = true ↔ a x) :
    Safe b (gs++[g]) ∧ Has b z gs ⊆ Has b z (gs++[g]) ∧ a ∈ Has b z (gs++[g]) := by
  have len x := (wlen gs (z x)).trans (congrArg (· + gs.length) (hz x))
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro g' hg
    change g' ∈ gs ++ [g] at hg
    rcases List.mem_append.mp hg with h | h
    · exact hs.1 g' h
    · exact List.mem_singleton.mp h ▸ (show _ from ⟨hf,hl⟩)
  · intro j hj i hi
    change j < (gs++[g]).length at hj
    change i ∈ ((gs++[g]).getD j _).inputs at hi
    by_cases e : j < gs.length
    · rw [List.getD_append _ _ _ _ e] at hi
      exact hs.2 j e i hi
    · have ej : j = gs.length := by simp at hj; omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      exact hb i (by simpa using hi)
  · rintro f ⟨i, hi⟩
    refine ⟨⟨i, by simp; have := i.isLt; omega⟩, fun x => ?_⟩
    simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (((Circuit.mk gs 0).wires (z x)) ++ [_]).getD i.val false = true ↔ _
    rw [List.getD_append _ _ _ _ (by rw [len]; exact i.isLt)]
    exact hi x
  · refine ⟨⟨b+gs.length, by simp⟩, fun x => ?_⟩
    simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (((Circuit.mk gs 0).wires (z x)) ++ [_]).getD (b+gs.length) false = true ↔ _
    rw [List.getD_append_right _ _ _ _ (by rw [len]), len]
    simpa [Circuit.wires] using hv x

theorem runPlan {S : Reg X} {k n K} (p : Plan S k n K)
    {b : Nat} {z : X → List Bool} (hz : ∀ x, (z x).length = b)
    {gs : List Gate} (hs : Safe b gs) (av : S ⊆ Has b z gs) :
    ∃ gs' T, Safe b gs' ∧ S ⊆ T ∧ T ⊆ Has b z gs' ∧ K T ∧ gs'.length ≤ gs.length+k ∧
      notCount ⟨gs',0⟩ ≤ notCount ⟨gs,0⟩+n := by
  induction p generalizing gs with
  | done h => exact ⟨gs,_,hs,Set.Subset.rfl,av,h,le_rfl,le_rfl⟩
  | bound p hk hn ih =>
    obtain ⟨gs',T,hs',st,av',h,l,m⟩ := ih hs av
    exact ⟨gs',T,hs',st,av',h,by omega,by omega⟩
  | bind p f ih ih' =>
    obtain ⟨gs',T,hs',st,av',h,l,m⟩ := ih hs av
    obtain ⟨gs'',U,hs'',tu,av'',h',l',m'⟩ := ih' T st h hs' av'
    exact ⟨_,_,hs'',st.trans tu,av'',h',by omega,by omega⟩
  | @conj S a b' ha hb | @disj S a b' ha hb =>
    obtain ⟨i,hi⟩ := av ha
    obtain ⟨j,hj⟩ := av hb
    first
    | have r := appendGate hz hs ⟨.and,[i,j]⟩ (fun x => a x ∧ b' x) (by simp) (by simp)
        (by simp)
        (fun x => by rw [← hi x, ← hj x]; simp [GateOp.eval])
      exact ⟨_,_,r.1,av.trans r.2.1,Set.Subset.rfl,r.2.2,by simp,by simp [notCount,List.filter_append]⟩
    | have r := appendGate hz hs ⟨.or,[i,j]⟩ (fun x => a x ∨ b' x) (by simp) (by simp)
        (by simp)
        (fun x => by rw [← hi x, ← hj x]; simp [GateOp.eval])
      exact ⟨_,_,r.1,av.trans r.2.1,Set.Subset.rfl,r.2.2,by simp,by simp [notCount,List.filter_append]⟩
  | @neg S a ha =>
    obtain ⟨i,hi⟩ := av ha
    have r := appendGate hz hs ⟨.not,[i]⟩ (fun x => ¬a x) (by simp) (by simp)
      (by simp) (fun x => by rw [← hi x]; simp [GateOp.eval])
    exact ⟨_,_,r.1,av.trans r.2.1,Set.Subset.rfl,r.2.2,by simp,by simp [notCount,List.filter_append]⟩

abbrev Menu (N : Nat) := Fin 3 → Finset (Fin N)
abbrev Cell (N : Nat) := Fin 3 × Fin N
abbrev Trip (N : Nat) := Fin 3 → Fin N
def bit {N} (c : Cell N) (x : Menu N) := c.2 ∈ x c.1
def Basis {N} (S : Reg (Menu N)) :=
  (∀ c, bit c ∈ S) ∧ (fun _ => True) ∈ S ∧ (fun _ => False) ∈ S

def pinP (q d : Nat) (x : Menu (q+d)) :=
    (∀ i : Fin d, ((∃ j ∈ x 0, j.val = i.val) ↔ ¬∃ j ∈ x 0, j.val = q+i.val)) ∧
    (∀ j : Fin (q+d), d ≤ j.val → j.val < q → j ∈ x 0) ∧
    (∀ j : Fin (q+d), (j ∈ x 1 ↔ j.val < q) ∧ (j ∈ x 2 ↔ j.val < q))

def pos (q d : Nat) (c : Cell (q+d)) (x : Menu (q+d)) : Prop :=
  if c.2.val < q then
    if h : c.1 = 0 ∧ c.2.val < d then bit c x ∨ (⟨q+c.2.val, by omega⟩ : Fin (q+d)) ∈ x 0
    else bit c x
  else True

def bad (q d : Nat) (c : Cell (q+d)) (x : Menu (q+d)) : Prop :=
  if h : c.1 = 0 ∧ c.2.val < d then bit c x ∧ (⟨q+c.2.val, by omega⟩ : Fin (q+d)) ∈ x 0
  else if c.1 ≠ 0 ∧ q ≤ c.2.val then bit c x else False

theorem atVal {N} (x : Finset (Fin N)) (j : Fin N) :
    (∃ k ∈ x, k.val = j.val) ↔ j ∈ x := by
  constructor
  · rintro ⟨k,h,e⟩
    exact Fin.ext e ▸ h
  · exact fun h => ⟨j,h,rfl⟩

theorem pin_iff (q d : Nat) (hd : d ≤ q) (x : Menu (q+d)) :
    pinP q d x ↔ (∀ c, pos q d c x) ∧ ¬∃ c, bad q d c x := by
  classical
  have sw (i : Fin d) :
      ((∃ j ∈ x 0, j.val = i.val) ↔ ¬∃ j ∈ x 0, j.val = q+i.val) ↔
      ((⟨i.val,by omega⟩ : Fin (q+d)) ∈ x 0 ↔
        (⟨q+i.val,by omega⟩ : Fin (q+d)) ∉ x 0) := by
    rw [atVal (x 0) ⟨i.val,by omega⟩, atVal (x 0) ⟨q+i.val,by omega⟩]
  constructor
  · rintro ⟨hp,hm,hb⟩
    have pick (j : Fin (q+d)) (hj : j.val < d) := (sw ⟨j.val,hj⟩).mp (hp ⟨j.val,hj⟩)
    refine ⟨?_, ?_⟩
    · rintro ⟨i,j⟩
      fin_cases i <;> by_cases hj : j.val < q <;> by_cases hk : j.val < d <;>
        simp [pos, bit, hj, hk] <;> first
        | exact (hb j).1.mpr hj
        | exact (hb j).2.mpr hj
        | exact hm j (by omega) hj
        | exact or_iff_not_imp_left.mpr (fun hn => by by_contra hn'; exact hn ((pick j hk).mpr hn'))
    · rintro ⟨⟨i,j⟩,h⟩
      fin_cases i <;> by_cases hk : j.val < d <;> by_cases hj : q ≤ j.val <;>
        simp [bad, bit, hk, hj] at h <;> first
        | exact (pick j hk).mp h.1 h.2
        | have := (hb j).1.mp h; omega
        | have := (hb j).2.mp h; omega
  · rintro ⟨hp,hn⟩
    have nb c : ¬bad q d c x := fun h => hn ⟨c,h⟩
    refine ⟨fun i => (sw i).mpr ?_, fun j hj hq => ?_, fun j => ?_⟩
    · let j : Fin (q+d) := ⟨i,by omega⟩
      have h1 := hp (0,j)
      have h2 := nb (0,j)
      simp [pos,bad,bit,j,i.isLt,show i.val < q by omega] at h1 h2
      tauto
    · simpa [pos,bit,hq,show ¬j.val < d by omega] using hp (0,j)
    · have p1 := hp (1,j)
      have p2 := hp (2,j)
      have n1 := nb (1,j)
      have n2 := nb (2,j)
      by_cases h : j.val < q <;> simp_all [pos,bad,bit]

theorem pinPlan (q d : Nat) (hd : d ≤ q) {S : Reg (Menu (q+d))} (h : Basis S) :
    Plan S (12*(q+d)+2) 1 (fun T => pinP q d ∈ T) := by
  classical
  let s := (Finset.univ : Finset (Cell (q+d)))
  have card : s.card = 3*(q+d) := by simp [s, Cell]
  have pp := many s (pos q d) (S := S) (k := 1) (by
    intro T st c _
    unfold pos
    split
    · split
      · exact Plan.disj (st (h.1 c)) (st (h.1 (0,_)))
      · exact (Plan.done (st (h.1 c))).bound (by decide) le_rfl
    · exact (Plan.done (st h.2.1)).bound (by decide) le_rfl)
  have bp (T : Reg (Menu (q+d))) (st : S ⊆ T) := many s (bad q d) (S := T) (k := 1) (by
    intro U tu c _
    unfold bad
    split
    · exact Plan.conj (tu (st (h.1 c))) (tu (st (h.1 (0,_))))
    · split
      · exact (Plan.done (tu (st (h.1 c)))).bound (by decide) le_rfl
      · exact (Plan.done (tu (st h.2.2))).bound (by decide) le_rfl)
  apply Plan.bound (k := s.card*1+(s.card+(s.card*1+(s.card+(1+1))))) (n := 0+(0+(0+(0+(1+0)))))
  · apply pp.bind
    intro T st ht
    apply (foldReg s _ true (equivReg (st h.2.1) (by simp)) ht).bind
    intro U tu hu
    apply (bp U (st.trans tu)).bind
    intro V uv hv
    apply (foldReg s _ false (equivReg (uv (tu (st h.2.2))) (by simp)) hv).bind
    intro W vw hw
    apply (Plan.neg hw).bind
    intro Y wy hy
    apply (Plan.conj (wy (vw (uv hu))) hy).map
    intro Z _ hz
    exact equivReg hz (fun x => by simpa [s] using (pin_iff q d hd x).symm)
  · rw [card]; omega
  · decide

def act {N} (t : Trip N) (x : Menu N) := ∀ i, t i ∈ x i
def hit {N} (A : Finset (Trip N)) (x : Menu N) := ∃ t ∈ A, act t x
def sel {N} (A : Finset (Trip N)) (t : Trip N) (x : Menu N) :=
  act t x ∧ (t ∈ A ∨ ¬hit A x)
def proj {N} (F A : Finset (Trip N)) (c : Cell N) (x : Menu N) :=
  ∃ t ∈ F, t c.1 = c.2 ∧ sel A t x
def report (q d : Nat) (F A : Finset (Trip (q+d))) (c : Cell (q+d)) (x : Menu (q+d)) :=
  (pinP q d x ∧ bit c x) ∨ proj F A c x

theorem groups {N} (F A : Finset (Trip N)) {S : Reg (Menu N)} (h0 : (fun _ => False) ∈ S)
    (hs : ∀ t ∈ F, sel A t ∈ S) :
    Plan S (F.card+(F.card+F.card)) 0 (fun T => ∀ c, proj F A c ∈ T) := by
  have p (i : Fin 3) (T : Reg (Menu N)) (st : S ⊆ T) :=
    groupReg F (fun t => t i) (sel A) (st h0) (fun t ht => st (hs t ht))
  apply (p 0 S Set.Subset.rfl).bind (m := 0)
  intro T st ht
  apply (p 1 T st).bind (m := 0)
  intro U tu hu
  apply (p 2 U (st.trans tu)).map
  rintro V uv hv ⟨i,j⟩
  fin_cases i
  · exact uv (tu (ht j))
  · exact uv (hu j)
  · exact hv j

theorem auditPlan (q d : Nat) (hd : d ≤ q) (F A : Finset (Trip (q+d))) (af : A ⊆ F)
    {S : Reg (Menu (q+d))} (h : Basis S) :
    Plan S (48*(F.card+(q+d)+1)) 2
      (fun T => hit F ∈ T ∧ ∀ c, report q d F A c ∈ T) := by
  classical
  let N := q+d
  let cells := (Finset.univ : Finset (Cell N))
  have hc : cells.card = 3*N := by simp [cells,Cell]
  have ap := many F act (S := S) (k := 2) (by
    intro T st t _
    apply (Plan.conj (st (h.1 (0,t 0))) (st (h.1 (1,t 1)))).bind (l := 1) (m := 0)
    intro U tu hu
    apply (Plan.conj hu (tu (st (h.1 (2,t 2))))).map
    intro V _ hv
    apply equivReg hv
    intro x
    change ((_ ∧ _) ∧ _) ↔ ∀ i : Fin 3, _
    constructor
    · rintro ⟨⟨ha,hb⟩,hc'⟩ i
      fin_cases i <;> assumption
    · exact fun v => ⟨⟨v 0,v 1⟩,v 2⟩)
  have hp (B : Finset (Trip N)) {T : Reg (Menu N)} (st : S ⊆ T) (ht : ∀ t ∈ B, act t ∈ T) :
      Plan T B.card 0 (fun U => hit B ∈ U) :=
    (foldReg B act false (equivReg (st h.2.2) (by simp)) ht).map
      (fun _ _ hu => hu)
  apply Plan.bound (k := F.card*2+(F.card+(A.card+(1+(F.card*1+
    ((F.card+(F.card+F.card))+((12*N+2)+cells.card*2))))))) (n := 0+(0+(0+(1+(0+(0+(1+0)))))))
  · apply ap.bind
    intro T st ht
    apply (hp F st ht).bind
    intro U tu hu
    apply (hp A (st.trans tu) (fun t h => tu (ht t (af h)))).bind
    intro V uv hv
    apply (Plan.neg hv).bind
    intro W vw hw
    have sp := many F (sel A) (S := W) (k := 1) (by
      intro Y wy t htf
      have ha := wy (vw (uv (tu (ht t htf))))
      by_cases e : t ∈ A
      · exact (Plan.done (K := fun Z => sel A t ∈ Z)
          (equivReg ha (by simp [sel,e]))).bound (by decide) le_rfl
      · exact (Plan.conj ha (wy hw)).map (fun _ _ v => equivReg v (by simp [sel,e])))
    apply sp.bind
    intro Y wy hy
    have sy := st.trans (tu.trans (uv.trans (vw.trans wy)))
    apply (groups F A (sy h.2.2) hy).bind
    intro Z yz hz
    have sz := sy.trans yz
    apply (pinPlan q d hd ⟨fun c => sz (h.1 c),sz h.2.1,sz h.2.2⟩).bind
    intro P zp hp'
    apply (many cells (report q d F A) (S := P) (k := 2) (by
      intro Q pq c _
      apply (Plan.conj (pq hp') (pq (zp (sz (h.1 c))))).bind (l := 1) (m := 0)
      intro R qr hr
      exact Plan.disj hr (qr (pq (zp (hz c)))))).map
    intro Q pq hq
    exact ⟨pq (zp (yz (wy (vw (uv hu))))),fun c => hq c (Finset.mem_univ _)⟩
  · have := Finset.card_le_card af
    rw [hc]
    dsimp [N]
    omega
  · decide

noncomputable def row {N} (x : Menu N) (i : Fin 3) : List Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  List.ofFn (fun j => decide (j ∈ x i))

noncomputable def enc {N} (x : Menu N) := (List.ofFn (row x)).flatten ++ [false,true]

theorem enc_eq {N} (x : Menu N) :
    enc x = row x 0 ++ (row x 1 ++ (row x 2 ++ [false,true])) := by
  simp [enc, List.ofFn_succ]

theorem rowGet {N} (x : Menu N) (i : Fin 3) (j : Fin N) :
    (row x i).getD j false = true ↔ j ∈ x i := by
  simp [row, j.isLt]

theorem basis {N} : Basis (Has (3*N+2) (@enc N) []) := by
  have len (x : Menu N) (i : Fin 3) : (row x i).length = N := by simp [row]
  have get (x : Menu N) (i : Fin 3) (rest : List Bool) (j : Fin N) :
      (row x i ++ rest).getD j false = true ↔ j ∈ x i := by
    rw [List.getD_append _ _ _ _ (by rw [len]; exact j.isLt)]
    exact rowGet x i j
  have skip (x : Menu N) (i : Fin 3) (rest : List Bool) (k : Nat) :
      (row x i ++ rest).getD (N+k) false = rest.getD k false := by
    rw [List.getD_append_right _ _ _ _ (by rw [len]; omega),len,Nat.add_sub_cancel_left]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,j⟩
    fin_cases i
    · refine ⟨⟨j,by simp; omega⟩,fun x => ?_⟩
      change (enc x).getD j false = true ↔ _
      rw [enc_eq]; exact get ..
    · refine ⟨⟨N+j.val,by simp; omega⟩,fun x => ?_⟩
      change (enc x).getD (N+j.val) false = true ↔ _
      rw [enc_eq,skip]; exact get ..
    · refine ⟨⟨N+(N+j.val),by simp; omega⟩,fun x => ?_⟩
      change (enc x).getD (N+(N+j.val)) false = true ↔ _
      rw [enc_eq,skip,skip]; exact get ..
  · refine ⟨⟨N+(N+(N+1)),by simp; omega⟩,fun x => ?_⟩
    change (enc x).getD (N+(N+(N+1))) false = true ↔ True
    rw [enc_eq,skip,skip,skip]; decide
  · refine ⟨⟨N+(N+(N+0)),by simp; omega⟩,fun x => ?_⟩
    change (enc x).getD (N+(N+(N+0))) false = true ↔ False
    rw [enc_eq,skip,skip,skip]; decide

noncomputable def lower (q d : Nat) : Finset (Fin (q+d)) :=
  Finset.univ.map (Fin.castLEEmb (show q ≤ q+d by omega))

theorem mem_lower {q d} (j : Fin (q+d)) : j ∈ lower q d ↔ j.val < q := by
  simp only [lower, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,rfl⟩; exact i.isLt
  · exact fun h => ⟨⟨j.val,h⟩,Fin.ext rfl⟩

theorem pinLower {q d : Nat} (hd : d ≤ q) : pinP q d (fun _ => lower q d) := by
  refine ⟨fun i => ?_,fun j _ hj => (mem_lower j).mpr hj,fun j => ⟨mem_lower j,mem_lower j⟩⟩
  have h : i.val < q := by omega
  constructor
  · rintro _ ⟨j,hj,e⟩
    have := (mem_lower j).mp hj
    omega
  · exact fun _ => ⟨⟨i.val,by omega⟩,(mem_lower _).mpr h,rfl⟩

end PEqualNP.Outside.L_lib_2364

open PEqualNP.Outside.L_lib_2364

theorem PEqualNP.Outside.L_lib_2364 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q d : Nat), 0 < q → d ≤ q →
  let N := q+d
  let T := Fin 3 → Fin N
  let M := Fin 3 → Finset (Fin N)
  let b := 3*N+2
  let pin := fun (x : M) =>
    (∀ i : Fin d, ((∃ j ∈ x 0, j.val = i.val) ↔ ¬∃ j ∈ x 0, j.val = q+i.val)) ∧
    (∀ j : Fin N, d ≤ j.val → j.val < q → j ∈ x 0) ∧
    (∀ j : Fin N, (j ∈ x 1 ↔ j.val < q) ∧ (j ∈ x 2 ↔ j.val < q))
  let z := fun (x : M) =>
    (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false,true]
  ∀ F : Finset T, F.card ≤ 2*q →
    let live := fun (x : M) => F.filter (fun t => ∀ i, t i ∈ x i)
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
      C.output < b+C.size ∧ C.size ≤ 48*(F.card+N+1) ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧
      ∃ tap : Fin 3 → Fin N → Fin (b+C.size),
        let rep := fun (x : M) (i : Fin 3) (j : Fin N) =>
          (C.wires (z x)).getD (tap i j).val false = true
        let explains := fun (x : M) (w : Nat) =>
          ∃ W : Finset T, W ⊆ live x ∧ W.card ≤ w ∧ (W.Nonempty ↔ (live x).Nonempty) ∧
            ∀ i j, rep x i j ↔ ∃ t ∈ W, t i = j
        (∀ x, (C.eval (z x) = true ↔ (live x).Nonempty) ∧
          (pin x → ∀ i j, rep x i j ↔ j ∈ x i) ∧ (¬pin x → explains x q)) ∧
        ∀ w : Nat, (∀ x, explains x w) ↔
          ∀ x, pin x → ∃ W : Finset T, W ⊆ live x ∧ W.card ≤ w ∧
            ∀ i j, j ∈ x i ↔ ∃ t ∈ W, t i = j) := by
  classical
  intro q d hq hd N T M b pin z F hF live
  obtain ⟨A,af,ac⟩ := Finset.exists_subset_card_eq (min_le_right q F.card)
  have aa : A.card ≤ q := by omega
  have ab : (F \ A).card ≤ q := by rw [Finset.card_sdiff_of_subset af]; omega
  have hz (x : Menu N) : (enc x).length = b := by
    simp [enc_eq,row,b]; omega
  have safe : Safe b [] := by
    constructor
    · intro g hg; cases hg
    · intro j hj; cases hj
  obtain ⟨gs,S,safe',_,av,⟨hout,ht⟩,size,neg⟩ :=
    runPlan (auditPlan q d hd F A af basis) hz safe Set.Subset.rfl
  obtain ⟨o,ho⟩ := av hout
  have taps (c : Cell N) := av (ht c)
  choose taps htaps using taps
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨gs,o⟩
  refine ⟨C,safe'.1,safe'.2,o.isLt,?_,?_,fun i j => taps (i,j),?_⟩
  · simpa [C,PEqualNP.CircuitLowerBounds.Circuit.size] using size
  · simpa [C,PEqualNP.NotBracket.notCount] using neg
  intro rep explains
  have liveMem (x : M) (t : T) : t ∈ live x ↔ t ∈ F ∧ act t x :=
    @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _
  have lh (x : M) : (live x).Nonempty ↔ hit F x := by
    change (∃ t, t ∈ live x) ↔ ∃ t ∈ F, act t x
    simp only [liveMem]
  have rep' (x : M) (i : Fin 3) (j : Fin N) : rep x i j ↔ report q d F A (i,j) x :=
    htaps (i,j) x
  have pinned (x : M) (hp : pin x) (i : Fin 3) (j : Fin N) : rep x i j ↔ j ∈ x i := by
    rw [rep']
    constructor
    · rintro (⟨_,h⟩ | ⟨t,_,e,h,_⟩)
      · exact h
      · change t i = j at e
        exact e ▸ h i
    · exact fun h => Or.inl ⟨hp,h⟩
  have fallback (x : M) (hn : ¬pin x) : explains x q := by
    let W := F.filter (fun t => sel A t x)
    have wm (t : T) : t ∈ W ↔ t ∈ F ∧ sel A t x := Finset.mem_filter
    have ws : W ⊆ live x := fun t h => (liveMem x _).mpr ⟨(wm t).mp h |>.1,((wm t).mp h).2.1⟩
    refine ⟨W,ws,?_,⟨fun h => h.mono ws,?_⟩,?_⟩
    · by_cases h : hit A x
      · apply (Finset.card_le_card (t := A) ?_).trans aa
        intro t ht
        exact (((wm t).mp ht).2.2.resolve_right (not_not_intro h))
      · apply (Finset.card_le_card (t := F \ A) ?_).trans ab
        intro t ht
        obtain ⟨hf,ha,_⟩ := (wm t).mp ht
        exact Finset.mem_sdiff.mpr ⟨hf,fun a => h ⟨t,a,ha⟩⟩
    · intro h
      by_cases a : hit A x
      · obtain ⟨t,ht,ha⟩ := a
        exact ⟨t,(wm t).mpr ⟨af ht,ha,Or.inl ht⟩⟩
      · obtain ⟨t,ht,ha⟩ := (lh x).mp h
        exact ⟨t,(wm t).mpr ⟨ht,ha,Or.inr a⟩⟩
    · intro i j
      rw [rep']
      change ((pin x ∧ _) ∨ ∃ t ∈ F, t i = j ∧ sel A t x) ↔ _
      simp only [hn,false_and,false_or,W,Finset.mem_filter]
      grind
  refine ⟨fun x => ⟨(ho x).trans (lh x).symm,pinned x,fallback x⟩,?_⟩
  intro w
  constructor
  · intro h x hp
    obtain ⟨W,hs,hc,_,hr⟩ := h x
    exact ⟨W,hs,hc,fun i j => (pinned x hp i j).symm.trans (hr i j)⟩
  · intro h
    have qw : q ≤ w := by
      obtain ⟨W,_,hc,hr⟩ := h (fun _ => lower q d) (pinLower hd)
      have sub : lower q d ⊆ W.image (fun t => t 1) := by
        intro j hj
        obtain ⟨t,ht,e⟩ := (hr 1 j).mp hj
        exact Finset.mem_image.mpr ⟨t,ht,e⟩
      have := (Finset.card_le_card sub).trans (Finset.card_image_le.trans hc)
      simpa [lower] using this
    intro x
    by_cases hp : pin x
    · obtain ⟨W,ws,wc,hr⟩ := h x hp
      have hm := (hp.2.2 (⟨0,by dsimp [N]; omega⟩ : Fin N)).1.mpr hq
      obtain ⟨t,ht,_⟩ := (hr 1 _).mp hm
      exact ⟨W,ws,wc,⟨fun a => a.mono ws,fun _ => ⟨t,ht⟩⟩,
        fun i j => (pinned x hp i j).trans (hr i j)⟩
    · obtain ⟨W,ws,wc,wn,wr⟩ := fallback x hp
      exact ⟨W,ws,wc.trans qw,wn,wr⟩
