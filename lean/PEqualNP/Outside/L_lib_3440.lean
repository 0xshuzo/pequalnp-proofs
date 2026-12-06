import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3440

open CircuitLowerBounds MetaComplexity

private def neg (g : Gate) := decide (g.op.eval [true] = false)

private def pins : List Gate → ℕ → List ℕ
  | [], _ => []
  | g :: gs, k => if neg g then k :: pins gs (k+1) else pins gs (k+1)

private theorem plen (gs : List Gate) (k : ℕ) :
    (pins gs k).length = (gs.filter neg).length := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih => cases h : neg g <;> simp [pins,h,ih]

private def rank (w : List Bool) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | r, i :: is => (if w.getD i false then 0 else 2^(r-1)) + rank w (r-1) is

private theorem rankSum (w : List Bool) (gs : List Gate) (k r : ℕ) :
    rank w r (pins gs k) =
    ∑ j : Fin gs.length, if neg (gs.get j) ∧ w.getD (k+j) false = false then
      2^(r-1-((gs.take j).filter neg).length) else 0 := by
  induction gs generalizing k r with
  | nil => simp [pins,rank]
  | cons g gs ih =>
    simp only [List.length_cons] at *
    rw [Fin.sum_univ_succ]
    cases h : neg g
    · simp [pins,h,ih,List.take_succ_cons,Nat.add_comm,Nat.add_left_comm]
    · cases e : w[k]?.getD false <;>
        simp [pins,h,e,rank,ih,List.take_succ_cons,Nat.add_comm,Nat.add_left_comm,
          Nat.sub_sub]

private theorem rankLt (w : List Bool) (is : List ℕ) (r : ℕ) (h : is.length ≤ r) :
    rank w r is < 2^r := by
  induction is generalizing r with
  | nil => simp [rank]
  | cons i is ih =>
    cases r with
    | zero => simp at h
    | succ r =>
      have := ih r (by simpa using h)
      simp only [rank,Nat.add_sub_cancel,pow_succ]
      split <;> omega

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def run (gs : List Gate) (w : List Bool) := gs.foldl step w

private theorem lengthRun (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (step w g)).length = _
    simp [ih,step,Nat.add_comm,Nat.add_left_comm]

private theorem readRun (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (step w g)).getD i false = _
    rw [ih _ (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hi

private theorem readLast (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by simp

private def ord (u v : List Bool) := ∀ i, u.getD i false ≤ v.getD i false

private theorem extendOrd {u v : List Bool} (hl : u.length = v.length) (h : ord u v)
    {a b : Bool} (ab : a ≤ b) : ord (u ++ [a]) (v ++ [b]) := by
  intro i
  by_cases hi : i < u.length
  · rw [List.getD_append _ _ _ _ hi,List.getD_append _ _ _ _ (hl ▸ hi)]
    exact h i
  by_cases he : i = u.length
  · subst i
    simpa [hl] using (show (u ++ [a]).getD u.length false ≤ (v ++ [b]).getD v.length false by
      simpa only [readLast] using ab)
  rw [List.getD_eq_default _ _ (show (u ++ [a]).length ≤ i by simp; omega),
    List.getD_eq_default _ _ (show (v ++ [b]).length ≤ i by simp; omega)]

private theorem profile (gs : List Gate) (out : ℕ) (ok : FanInTwo ⟨gs,out⟩)
    (r : ℕ) (hr : (gs.filter neg).length ≤ r) (u v : List Bool)
    (hl : u.length = v.length) (huv : ord u v) :
    let a := rank (run gs u) r (pins gs u.length)
    let b := rank (run gs v) r (pins gs u.length)
    a < b ∨ (a = b ∧ ord (run gs u) (run gs v)) := by
  induction gs generalizing r u v with
  | nil => exact Or.inr ⟨rfl,huv⟩
  | cons g gs ih =>
    let A := g.op.eval (g.inputs.map fun i => u.getD i false)
    let B := g.op.eval (g.inputs.map fun i => v.getD i false)
    have leq : (step u g).length = (step v g).length := by simp [step,hl]
    have next := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    have rd (w : List Bool) : (run (g :: gs) w).getD w.length false =
        g.op.eval (g.inputs.map fun i => w.getD i false) := by
      change (run gs (step w g)).getD _ _ = _
      rw [readRun _ _ _ (by simp [step])]
      apply readLast
    have ru : (run (g :: gs) u).getD u.length false = A := rd u
    have rv : (run (g :: gs) v).getD u.length false = B := hl ▸ rd v
    rcases (ok g (by simp)).1 with hg | hg | hg
    · have op : g.op = .and := hg
      have h : A ≤ B := by
        apply Bool.le_iff_imp.mpr
        simp [A,B,op,GateOp.eval,List.all_eq_true]
        exact fun p i hi => Bool.le_iff_imp.mp (huv i) (p i hi)
      have e : neg g = false := by simp [neg,op,GateOp.eval]
      simpa [pins,e,step,run] using next r (by simpa [e] using hr)
        (step u g) (step v g) leq (extendOrd hl huv h)
    · have op : g.op = .or := hg
      have h : A ≤ B := by
        apply Bool.le_iff_imp.mpr
        simp [A,B,op,GateOp.eval,List.any_eq_true]
        rintro i hi ht
        exact ⟨i,hi,Bool.le_iff_imp.mp (huv i) ht⟩
      have e : neg g = false := by simp [neg,op,GateOp.eval]
      simpa [pins,e,step,run] using next r (by simpa [e] using hr)
        (step u g) (step v g) leq (extendOrd hl huv h)
    · have op : g.op = .not := hg
      have e : neg g = true := by simp [neg,op,GateOp.eval]
      have ba : B ≤ A := by
        cases hh : g.inputs with
        | nil => simp [A,B,op,GateOp.eval,hh]
        | cons i is =>
          have hn : ∀ a b : Bool, a ≤ b → (!b) ≤ !a := by decide
          simpa [A,B,op,GateOp.eval,hh] using hn _ _ (huv i)
      cases r with
      | zero => simp [e] at hr
      | succ r =>
        have budget : (gs.filter neg).length ≤ r := by simpa [e] using hr
        have sz : (pins gs (u.length+1)).length ≤ r := by rwa [plen]
        by_cases eq : A = B
        · have hh := next r budget (step u g) (step v g) leq (extendOrd hl huv eq.le)
          simp only [pins,e,ite_true,rank,ru,rv,eq,Nat.add_sub_cancel,
            Nat.add_lt_add_iff_left,Nat.add_right_inj]
          simpa [step,run] using hh
        · have facts : ∀ a b : Bool, b ≤ a → a ≠ b → a = true ∧ b = false := by decide
          obtain ⟨ea,eb⟩ := facts A B ba eq
          left
          have := rankLt (run (g :: gs) u) _ _ sz
          simp only [pins,e,ite_true,rank,ru,rv,ea,eb,Nat.add_sub_cancel,
            Bool.false_eq_true,ite_false,Nat.zero_add]
          omega

private abbrev Rule (n : ℕ) := (Fin n → Bool) → Bool

private structure Bank (n : ℕ) where
  gs : List Gate
  ok : FanInTwo ⟨gs,0⟩

private def Av {n : ℕ} (p : Bank n) (f : Rule n) :=
  ∃ i, i < n+p.gs.length ∧ ∀ x, (run p.gs (List.ofFn x)).getD i false = f x

private structure Grow {n : ℕ} (p q : Bank n) (s : ℕ) : Prop where
  keep : ∀ {f}, Av p f → Av q f
  cost : q.gs.length ≤ p.gs.length + s

private theorem same {n} (p : Bank n) : Grow p p 0 := ⟨id,by omega⟩

private theorem chain {n} {p q u : Bank n} {a b c : ℕ}
    (h : Grow p q a) (k : Grow q u b) (hk : a+b ≤ c) : Grow p u c :=
  ⟨fun h0 => k.keep (h.keep h0),by have := h.cost; have := k.cost; omega⟩

private def Make {n} (p : Bank n) (s : ℕ) (f : Rule n) :=
  ∃ q, Grow p q s ∧ Av q f

private theorem gate {n} (p : Bank n) (g : Gate) (ok : FanInTwo ⟨[g],0⟩) :
    Make p 1 (fun x => g.op.eval (g.inputs.map fun i => (run p.gs (List.ofFn x)).getD i false)) := by
  let q : Bank n := ⟨p.gs ++ [g],by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact p.ok _ h
    · exact ok _ h⟩
  have ev (x : Fin n → Bool) : run q.gs (List.ofFn x) = step (run p.gs (List.ofFn x)) g := by
    simp [q,run,List.foldl_append]
  have len (x : Fin n → Bool) : (run p.gs (List.ofFn x)).length = n+p.gs.length := by
    simp [lengthRun]
  refine ⟨q,⟨?_,by simp [q]⟩,n+p.gs.length,by simp [q],?_⟩
  · rintro f ⟨i,hi,he⟩
    refine ⟨i,by simp [q]; omega,fun x => ?_⟩
    rw [ev,step,List.getD_append _ _ _ _ (len x ▸ hi),he]
  · intro x
    rw [ev,← len x]
    apply readLast

private theorem mkAnd {n} {p : Bank n} {a b : Rule n} (ha : Av p a) (hb : Av p b) :
    Make p 1 (fun x => a x && b x) := by
  obtain ⟨i,_,hi⟩ := ha
  obtain ⟨j,_,hj⟩ := hb
  simpa [GateOp.eval,hi,hj,-List.getD_eq_getElem?_getD] using
    gate p ⟨.and,[i,j]⟩ (by intro g hg; simp at hg; subst g; simp)

private theorem mkOr {n} {p : Bank n} {a b : Rule n} (ha : Av p a) (hb : Av p b) :
    Make p 1 (fun x => a x || b x) := by
  obtain ⟨i,_,hi⟩ := ha
  obtain ⟨j,_,hj⟩ := hb
  simpa [GateOp.eval,hi,hj,-List.getD_eq_getElem?_getD] using
    gate p ⟨.or,[i,j]⟩ (by intro g hg; simp at hg; subst g; simp)

private theorem mkNot {n} {p : Bank n} {a : Rule n} (ha : Av p a) :
    Make p 1 (fun x => !(a x)) := by
  obtain ⟨i,_,hi⟩ := ha
  simpa [GateOp.eval,hi,-List.getD_eq_getElem?_getD] using
    gate p ⟨.not,[i]⟩ (by intro g hg; simp at hg; subst g; simp)

private theorem constants {n} (p : Bank n) :
    ∃ q, Grow p q 2 ∧ Av q (fun _ => false) ∧ Av q (fun _ => true) := by
  obtain ⟨q,h,hf⟩ := gate p ⟨.or,[]⟩ (by intro g hg; simp at hg; subst g; simp)
  obtain ⟨u,k,ht⟩ := gate q ⟨.and,[]⟩ (by intro g hg; simp at hg; subst g; simp)
  exact ⟨u,chain h k (by decide),k.keep hf,ht⟩

private theorem batch {n} (p : Bank n) (f : ℕ → Rule n) (m t : ℕ)
    (mk : ∀ i < m, ∀ (q : Bank n) s, Grow p q s → Make q t (f i)) :
    ∃ q, Grow p q (m*t) ∧ ∀ i < m, Av q (f i) := by
  induction m with
  | zero => exact ⟨p,by simpa using same p,by omega⟩
  | succ m ih =>
    obtain ⟨q,hq,ha⟩ := ih (fun i hi => mk i (by omega))
    obtain ⟨u,hu,hi⟩ := mk m (by omega) q _ hq
    refine ⟨u,chain hq hu (by rw [Nat.succ_mul]),fun i h => ?_⟩
    by_cases e : i = m
    · exact e ▸ hi
    · exact hu.keep (ha i (by omega))

private def cnt {n} (xs : List (Rule n)) (x : Fin n → Bool) :=
  (xs.map fun f => f x).count true

private theorem thresholds {n} (xs : List (Rule n)) (p : Bank n)
    (inputs : ∀ f ∈ xs, Av p f) (hf : Av p (fun _ => false)) (ht : Av p (fun _ => true)) :
    ∃ q, Grow p q (xs.length*(xs.length+1)) ∧
      ∀ j : ℕ, Av q (fun x => decide (j ≤ cnt xs x)) := by
  induction xs with
  | nil =>
    refine ⟨p,same p,fun j => ?_⟩
    cases j <;> simp [cnt,hf,ht]
  | cons a xs ih =>
    obtain ⟨q,hq,tab⟩ := ih (fun f h => inputs f (by simp [h]))
    let F (i : ℕ) : Rule n := fun x => decide (i+1 ≤ cnt (a::xs) x)
    have mk (i : ℕ) (_ : i < xs.length+1) (u : Bank n) (s) (h : Grow q u s) :
        Make u 2 (F i) := by
      obtain ⟨v,hv,andv⟩ := mkAnd (h.keep (hq.keep (inputs a (by simp)))) (h.keep (tab i))
      obtain ⟨z,hz,orv⟩ := mkOr andv (hv.keep (h.keep (tab (i+1))))
      refine ⟨z,chain hv hz (by decide),?_⟩
      convert orv using 1
      funext x
      apply Bool.eq_iff_iff.mpr
      cases e : a x <;> simp [F,cnt,List.count_cons,e]
      change i ≤ cnt xs x ↔ decide (i ≤ cnt xs x) = true ∨ i < cnt xs x
      rw [decide_eq_true_eq]
      omega
    obtain ⟨u,hu,tab'⟩ := batch q F _ _ mk
    refine ⟨u,chain hq hu (by simp [Nat.add_mul,Nat.mul_add]; omega),fun j => ?_⟩
    cases j with
    | zero => simpa using hu.keep (hq.keep ht)
    | succ i =>
      by_cases h : i < xs.length+1
      · exact tab' i h
      · have lt (x : Fin n → Bool) : cnt (a::xs) x < i+1 := by
          have := List.count_le_length (l := (a::xs).map fun f => f x) (a := true)
          simp [cnt] at *; omega
        simpa only [show (fun x => decide (i+1 ≤ cnt (a::xs) x)) = (fun _ => false) from
          funext fun x => by simp [Nat.not_le.mpr (lt x)]] using hu.keep (hq.keep hf)

private theorem mux {n} {p : Bank n} {a l h : Rule n} (ha : Av p a) (hl : Av p l)
    (hh : Av p h) (mono : ∀ x, h x = true → l x = true) :
    Make p 2 (fun x => if a x then l x else h x) := by
  obtain ⟨q,hq,hand⟩ := mkAnd ha hl
  obtain ⟨u,hu,hor⟩ := mkOr hand (hq.keep hh)
  refine ⟨u,chain hq hu (by decide),?_⟩
  convert hor using 1
  funext x
  have rule : ∀ a l h : Bool, (h = true → l = true) →
      (if a then l else h) = ((a && l) || h) := by decide
  exact rule _ _ _ (mono x)

private def wt {n} (x : Fin n → Bool) := (Finset.univ.filter fun i => x i = true).card

private theorem decode {n} (w : (Fin n → Bool) → List Bool) (f : Rule n)
    (r : ℕ) (is : List ℕ) (hr : is.length ≤ r) (off : ℕ) (p : Bank n)
    (tab : ∀ j : ℕ, Av p (fun x => decide (j ≤ wt x)))
    (inv : Av p (fun x => !(f x))) (bits : ∀ i ∈ is, Av p (fun x => (w x).getD i false)) :
    Make p (2*(2^(r+1)-1)) (fun x => decide (off + 2*rank (w x) r is + (f x).toNat ≤ wt x)) := by
  induction is generalizing r off p with
  | nil =>
    obtain ⟨q,h,hv⟩ := mux inv (tab off) (tab (off+1)) (by intro x; simp; omega)
    have hp := Nat.two_pow_pos r
    refine ⟨q,⟨h.keep,by have := h.cost; rw [pow_succ]; omega⟩,?_⟩
    convert hv using 1
    funext x
    cases f x <;> simp [rank]
  | cons i is ih =>
    cases r with
    | zero => simp at hr
    | succ r =>
      have hr' : is.length ≤ r := by simpa using hr
      obtain ⟨q,hq,lo⟩ := ih r hr' off p tab inv (fun j hj => bits j (by simp [hj]))
      obtain ⟨u,hu,hi⟩ := ih r hr' (off+2*2^r) q (fun j => hq.keep (tab j))
        (hq.keep inv) (fun j hj => hq.keep (bits j (by simp [hj])))
      obtain ⟨z,hz,hv⟩ := mux (hu.keep (hq.keep (bits i (by simp)))) (hu.keep lo) hi
        (by intro x; simp; omega)
      have hp := Nat.two_pow_pos (r+1)
      refine ⟨z,chain (chain hq hu (Nat.le_refl _)) hz (by rw [pow_succ _ (r+1)]; omega),?_⟩
      convert hv using 1
      funext x
      cases e : (w x).getD i false <;>
        simp [rank,e,-List.getD_eq_getElem?_getD,Nat.mul_add,Nat.add_assoc]

private theorem pinBound (gs : List Gate) (k : ℕ) (i : ℕ) (hi : i ∈ pins gs k) :
    i < k+gs.length := by
  induction gs generalizing k with
  | nil => simp [pins] at hi
  | cons g gs ih =>
    cases e : neg g <;> simp [pins,e] at hi
    · have := ih _ hi; simp; omega
    · rcases hi with rfl | hi
      · simp
      · have := ih _ hi; simp; omega

private theorem sizeCut {n r} (hn : n = 2^(r+1)-1) (hn' : 3 ≤ n)
    (gs : List Gate) (out : ℕ) (ho : out < n+gs.length) (ok : FanInTwo ⟨gs,out⟩)
    (budget : (gs.filter neg).length ≤ r) (c : Rule n)
    (hc : ∀ x, c x = true ↔ wt x + 1 ≤ 2*rank (run gs (List.ofFn x)) r (pins gs n) +
      ((run gs (List.ofFn x)).getD out false).toNat) :
    HasCircuitSize n c (gs.length+n^2+n*(r+4)+r) := by
  let p : Bank n := ⟨gs,ok⟩
  let w (x : Fin n → Bool) := run gs (List.ofFn x)
  let f : Rule n := fun x => (w x).getD out false
  let xs := List.ofFn (fun i : Fin n => (fun x => x i : Rule n))
  have ix : ∀ a ∈ xs, Av p a := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    refine ⟨i,by dsimp [p]; omega,fun x => ?_⟩
    rw [readRun _ _ _ (by simp)]
    simp
  obtain ⟨q,hq,h0,h1⟩ := constants p
  obtain ⟨u,hu,tab⟩ := thresholds xs q (fun a ha => hq.keep (ix a ha)) h0 h1
  have ct (x : Fin n → Bool) : cnt xs x = wt x := by
    simp [xs,cnt,List.map_ofFn,wt,List.count_ofFn,Function.comp_def]
  have fout : Av p f := ⟨out,ho,fun _ => rfl⟩
  obtain ⟨v,hv,inv⟩ := mkNot (hu.keep (hq.keep fout))
  have bits (i : ℕ) (hi : i ∈ pins gs n) : Av v (fun x => (w x).getD i false) :=
    hv.keep (hu.keep (hq.keep ⟨i,pinBound gs n i hi,fun _ => rfl⟩))
  obtain ⟨z,hz,vz⟩ := decode w f r (pins gs n) (by rwa [plen]) 0 v
    (fun j => hv.keep (by simpa only [ct] using tab j)) inv bits
  obtain ⟨t,ht,i,_,he⟩ := mkNot vz
  refine ⟨⟨t.gs,i⟩,t.ok,?_,fun x => ?_⟩
  · change t.gs.length ≤ _
    have a := hq.cost
    have b := hu.cost
    have d := hv.cost
    have e := hz.cost
    have g := ht.cost
    simp only [p,xs,List.length_ofFn,← hn] at a b e
    have hnr : 0 < r := by
      cases r with
      | zero => norm_num at hn; omega
      | succ r => omega
    have := Nat.le_mul_of_pos_right n hnr
    rw [Nat.mul_add,pow_two]
    rw [Nat.mul_add] at b
    omega
  · change (run t.gs (List.ofFn x)).getD i false = _
    rw [he]
    apply Bool.eq_iff_iff.mpr
    simpa [w,f, Nat.not_le] using (hc x).symm

private theorem ordOfFn {n} {x y : Fin n → Bool} (h : ∀ i, x i ≤ y i) :
    ord (List.ofFn x) (List.ofFn y) := by
  intro i
  by_cases hi : i < n
  · simpa [hi] using h ⟨i,hi⟩
  · simp [hi]

private theorem wtStep {n} {x y : Fin n → Bool} (i : Fin n) (hx : x i = false)
    (hy : y i = true) (he : ∀ j, j ≠ i → x j = y j) : wt y = wt x + 1 := by
  have seteq : (Finset.univ.filter fun j => y j = true) =
      insert i (Finset.univ.filter fun j => x j = true) := by
    ext j
    by_cases e : j = i
    · simp [e,hy]
    · simp [e,he j e]
  simp [wt,seteq,hx]

private theorem edge {a b k l : ℕ} {u v : Bool} (hk : l = k+1)
    (hp : u = true ↔ k%2 = 0) (hq : v = true ↔ l%2 = 0)
    (hr : a < b ∨ a = b ∧ u ≤ v)
    (hx : k+1 ≤ 2*a+u.toNat) : l+1 ≤ 2*b+v.toNat := by
  cases u <;> cases v <;> simp only [Bool.false_eq_true, false_iff, true_iff,
    Bool.toNat_true,Bool.toNat_false] at * <;> rcases hr with hr | ⟨rfl,hr⟩ <;>
    first | omega | contradiction

end PEqualNP.Outside.L_lib_3440

open PEqualNP.Outside.L_lib_3440

theorem PEqualNP.Outside.L_lib_3440 : (∀ (r : ℕ) (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : ℕ)
    (B : (Fin (2 ^ (r + 1) - 1) → Bool) → ℕ) (c : (Fin (2 ^ (r + 1) - 1) → Bool) → Bool),
  PEqualNP.MetaComplexity.FanInTwo ⟨gates, out⟩ →
  (gates.filter (fun g => g.op.eval [true] = false)).length ≤ r →
  PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out⟩ (List.replicate (2 ^ (r + 1) - 1) false) = true →
  PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out⟩ (List.replicate (2 ^ (r + 1) - 1) true) = false →
  (∀ x : Fin (2 ^ (r + 1) - 1) → Bool,
    B x = (Finset.univ.filter (fun j : Fin gates.length =>
        (gates.get j).op.eval [true] = false ∧
        (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, out⟩ (List.ofFn x)).getD (2 ^ (r + 1) - 1 + j) false = false)).sum
      (fun j => 2 ^ (r - 1 - ((gates.take j).filter (fun g => g.op.eval [true] = false)).length))) →
  (∀ x : Fin (2 ^ (r + 1) - 1) → Bool,
    c x = true ↔ (Finset.univ.filter (fun i => x i = true)).card + 1 ≤
      2 * B x + (if PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out⟩ (List.ofFn x) = true then 1 else 0)) →
  c (fun _ => false) = true ∧ c (fun _ => true) = false ∧
  (∀ (x y : Fin (2 ^ (r + 1) - 1) → Bool) (i : Fin (2 ^ (r + 1) - 1)),
    x i = false → y i = true → (∀ j, j ≠ i → x j = y j) →
    (PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out⟩ (List.ofFn x) = true ↔
      (Finset.univ.filter (fun l => x l = true)).card % 2 = 0) →
    (PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out⟩ (List.ofFn y) = true ↔
      (Finset.univ.filter (fun l => y l = true)).card % 2 = 0) →
    c x = true → c y = true) ∧
  PEqualNP.MetaComplexity.HasCircuitSize (2 ^ (r + 1) - 1) c
    (gates.length + (2 ^ (r + 1) - 1) ^ 2 + (2 ^ (r + 1) - 1) * (r + 4) + r)) := by
  intro r gs out B c ok budget h0 h1 hB hc
  let n := 2^(r+1)-1
  let w (x : Fin n → Bool) := run gs (List.ofFn x)
  let f (x : Fin n → Bool) := (w x).getD out false
  have rk (x : Fin n → Bool) : B x = rank (w x) r (pins gs n) := by
    rw [hB,rankSum,Finset.sum_filter]
    simp only [neg,decide_eq_true_eq]
    rfl
  have cut (x : Fin n → Bool) : c x = true ↔ wt x+1 ≤ 2*B x+(f x).toNat := by
    have h := hc x
    change c x = true ↔ wt x+1 ≤ 2*B x+(if f x = true then 1 else 0) at h
    cases e : f x <;> simpa [e] using h
  have bounded (x : Fin n → Bool) : B x < 2^r := by
    rw [rk]
    exact rankLt _ _ _ (by rwa [plen])
  have mono (x y : Fin n → Bool) (h : ∀ i, x i ≤ y i) :
      B x < B y ∨ B x = B y ∧ f x ≤ f y := by
    have p := profile gs out ok r budget _ _ (by simp only [List.length_ofFn])
      (ordOfFn h)
    simp only [List.length_ofFn] at p
    rw [rk,rk]
    rcases p with hp | ⟨eq,hord⟩
    · exact Or.inl hp
    · exact Or.inr ⟨eq,hord out⟩
  have f0 : f (fun _ => false) = true := by
    change (run gs (List.ofFn (fun _ : Fin n => false))).getD out false = true
    rw [List.ofFn_const]
    exact h0
  have f1 : f (fun _ => true) = false := by
    change (run gs (List.ofFn (fun _ : Fin n => true))).getD out false = false
    rw [List.ofFn_const]
    exact h1
  have hp := Nat.two_pow_pos r
  have nWidth : n = 2^r*2-1 := by simp [n,pow_succ]
  refine ⟨(cut (fun _ : Fin n => false)).2 (by rw [f0]; simp [wt]),?_,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro hh
    have ht := (cut (fun _ : Fin n => true)).1 hh
    have := bounded (fun _ : Fin n => true)
    rw [f1] at ht
    simp [wt] at ht
    omega
  · intro x y i hx hy eq px py cx
    apply (cut y).2
    have h := mono x y (by
      intro j
      by_cases hj : j = i
      · simp [hj,hx,hy]
      · rw [eq j hj])
    exact edge (wtStep i hx hy eq) px py h ((cut x).1 cx)
  · have pos : 0 < r := by
      by_contra! hr
      have zr : r = 0 := by omega
      have b := bounded (fun _ => true)
      have m := mono (fun _ => false) (fun _ => true) (by simp)
      rw [f0,f1] at m
      rw [zr] at b
      simp at b m
      rcases m with hlt | ⟨_,bad⟩
      · omega
      · exact (by decide : ¬ true ≤ false) bad
    have three : 3 ≤ n := by
      have h : 2^1 ≤ 2^r := Nat.pow_le_pow_right (by decide) pos
      norm_num at h
      omega
    have ho : out < n+gs.length := by
      by_contra! h
      have hl : (w (fun _ => false)).length ≤ out := by simpa [w,lengthRun] using h
      change (w (fun _ => false)).getD out false = true at f0
      rw [List.getD_eq_default _ _ hl] at f0
      contradiction
    exact sizeCut rfl three gs out ho ok budget c (fun x => by rw [← rk]; exact cut x)
