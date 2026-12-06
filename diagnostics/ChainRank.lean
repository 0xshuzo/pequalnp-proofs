import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_465_aux.Split

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stp x := rfl

theorem len_foldl : ∀ (gs : List Gate) (w : List Bool), (gs.foldl stp w).length = w.length + gs.length
  | [], w => by simp
  | g :: gs, w => by
    rw [List.foldl_cons, len_foldl gs]; simp [stp]; omega

theorem getD_snoc_lt (w : List Bool) (v : Bool) (i : ℕ) (h : i < w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (w : List Bool) (v : Bool) :
    (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_foldl_lt : ∀ (gs : List Gate) (w : List Bool) (i : ℕ), i < w.length →
    (gs.foldl stp w).getD i false = w.getD i false
  | [], w, i, _ => rfl
  | g :: gs, w, i, h => by
    rw [List.foldl_cons, getD_foldl_lt gs (stp w g) i (by simp [stp]; omega)]
    exact getD_snoc_lt _ _ _ h

def MonoGate (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

def LeW (w1 w2 : List Bool) : Prop := ∀ i, w1.getD i false = true → w2.getD i false = true

theorem eval_mono (g : Gate) (hg : MonoGate g) (w1 w2 : List Bool) (h : LeW w1 w2) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) = true →
    g.op.eval (g.inputs.map fun i => w2.getD i false) = true := by
  rcases hg with hg | hg <;> rw [hg] <;> simp only [GateOp.eval]
  · simp only [List.all_eq_true, List.mem_map]
    rintro H b ⟨i, hi, rfl⟩
    have := H _ ⟨i, hi, rfl⟩
    simpa using h i (by simpa using this)
  · simp only [List.any_eq_true, List.mem_map]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simpa using h i (by simpa using hb)⟩

theorem foldl_mono : ∀ (gs : List Gate), (∀ g ∈ gs, MonoGate g) → ∀ (w1 w2 : List Bool),
    w1.length = w2.length → LeW w1 w2 → LeW (gs.foldl stp w1) (gs.foldl stp w2)
  | [], _, w1, w2, _, h => h
  | g :: gs, hm, w1, w2, hl, h => by
    simp only [List.foldl_cons]
    apply foldl_mono gs (fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [stp, hl])
    intro i hi
    simp only [stp] at hi ⊢
    rcases lt_trichotomy i w1.length with h1 | h1 | h1
    · rw [getD_snoc_lt _ _ _ h1] at hi; rw [getD_snoc_lt _ _ _ (hl ▸ h1)]; exact h i hi
    · subst h1; rw [getD_snoc_eq] at hi; rw [hl, getD_snoc_eq]
      exact eval_mono g (hm g (List.mem_cons_self ..)) w1 w2 h hi
    · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem leW_ofFn (n : ℕ) (x y : Fin n → Bool) (h : ∀ i : Fin n, x i = true → y i = true) :
    LeW (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases hin : i < n
  · simp [List.getD_eq_getElem?_getD, hin] at hi ⊢
    exact h ⟨i, hin⟩ hi
  · rw [getD_ge _ _ (by simp; omega)] at hi; exact absurd hi (by simp)

theorem foldl_replace (pre post : List Gate) (g g' : Gate) (w : List Bool)
    (h : g'.op.eval (g'.inputs.map fun i => (pre.foldl stp w).getD i false) =
      g.op.eval (g.inputs.map fun i => (pre.foldl stp w).getD i false)) :
    (pre ++ g' :: post).foldl stp w = (pre ++ g :: post).foldl stp w := by
  simp only [List.foldl_append, List.foldl_cons, stp, h]

theorem exists_first {α : Type*} (p : α → Prop) [DecidablePred p] : ∀ (l : List α), (∃ a ∈ l, p a) →
    ∃ pre a post, l = pre ++ a :: post ∧ p a ∧ ∀ b ∈ pre, ¬ p b
  | [], ⟨a, ha, _⟩ => by simp at ha
  | c :: l, ⟨a, ha, hpa⟩ => by
    by_cases hc : p c
    · exact ⟨[], c, l, rfl, hc, by simp⟩
    · have : ∃ a ∈ l, p a := by
        rcases List.mem_cons.1 ha with rfl | h
        · exact absurd hpa hc
        · exact ⟨a, h, hpa⟩
      obtain ⟨pre, b, post, rfl, hb, hpre⟩ := exists_first p l this
      refine ⟨c :: pre, b, post, rfl, hb, ?_⟩
      intro d hd
      rcases List.mem_cons.1 hd with rfl | h
      · exact hc
      · exact hpre d h

def notCount (C : Circuit) : ℕ := (C.gates.filter (fun g => g.op.eval [true] = false)).length

def LeF {n : ℕ} (x y : Fin n → Bool) : Prop := ∀ i : Fin n, x i = true → y i = true

theorem not_val (g : Gate) (hg : g.op = GateOp.not) (W : List Bool) :
    g.op.eval (g.inputs.map fun i => W.getD i false) = !(W.getD (g.inputs.headD W.length) false) := by
  rw [hg]; simp only [GateOp.eval]
  cases g.inputs with
  | nil => simp
  | cons i l => simp


def valAt (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)

def record : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, w =>
    let tail := record gs (stp w g)
    if g.op = .not then valAt g w :: tail else tail

theorem valAnti (g : Gate) (hn : g.op=.not) (u v : List Bool)
    (len : u.length=v.length) (le : LeW u v) :
    valAt g v=true → valAt g u=true := by
  unfold valAt
  rw [not_val g hn,not_val g hn,len]
  intro h
  cases eu : u.getD (g.inputs.headD v.length) false with
  | false => rfl
  | true => have ev:=le _ eu; simp [ev] at h

theorem snocLe (u v : List Bool) (len : u.length=v.length) (le : LeW u v)
    (a b : Bool) (ab : a=true → b=true) : LeW (u++[a]) (v++[b]) := by
  intro i hi
  rcases lt_trichotomy i u.length with h | h | h
  · rw [getD_snoc_lt _ _ _ h] at hi
    rw [getD_snoc_lt _ _ _ (len ▸ h)]
    exact le i hi
  · subst i; rw [getD_snoc_eq] at hi; rw [len,getD_snoc_eq]; exact ab hi
  · rw [getD_ge _ _ (by simp; omega)] at hi; contradiction


def depthN : List Gate → ℕ
  | [] => 0
  | g::gs => if g.op=.not then depthN gs+1 else depthN gs

theorem record_len (gs : List Gate) (w : List Bool) : (record gs w).length=depthN gs := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => by_cases op : g.op=.not <;> simp [record,depthN,op,ih]

def profile : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 2^bs.length else 0) + profile bs

theorem profile_lt (bs : List Bool) : profile bs<2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp only [profile,List.length_cons,pow_succ,ite_false,ite_true,
      Bool.false_eq_true,zero_add] <;> omega

theorem profile_inj (as bs : List Bool) (hlen : as.length=bs.length) (eq : profile as=profile bs) :
    as=bs := by
  induction as generalizing bs with
  | nil => simpa using hlen.symm
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      have ha:=profile_lt as
      have hb:=profile_lt bs
      rw [hlen] at ha
      cases a <;> cases b <;> simp [profile,hlen] at eq ⊢ <;> first | exact ih _ hlen eq | omega

theorem profile_drop (gs : List Gate) (u v : List Bool) (len : u.length=v.length) (le : LeW u v)
    (legal : ∀ g ∈ gs, MonoGate g ∨ g.op=.not) :
    profile (record gs v)≤profile (record gs u) := by
  induction gs generalizing u v with
  | nil => exact le_rfl
  | cons g gs ih =>
    have rest : ∀ a∈gs,MonoGate a ∨ a.op=.not := fun a ha=>legal a (List.mem_cons_of_mem _ ha)
    have tail (b : valAt g u=true → valAt g v=true) :
        profile (record gs (stp v g))≤profile (record gs (stp u g)) :=
      ih _ _ (by simp [stp,len]) (snocLe _ _ len le _ _ b) rest
    by_cases op : g.op=.not
    · simp only [record,op,if_true,profile,record_len]
      have anti:=valAnti g op u v len le
      cases a : valAt g u <;> cases b : valAt g v
      · simpa using tail (by simp [a])
      · simp [a,b] at anti
      · have h:=profile_lt (record gs (stp v g))
        rw [record_len] at h
        simp only [Bool.false_eq_true,ite_false,Bool.true_eq_true,ite_true,zero_add]; omega
      · simpa using tail (by simp [b])
    · simpa only [record,op,if_false] using tail (eval_mono g ((legal g (List.mem_cons_self ..)).resolve_right op) u v le)

theorem adjacent_stable (gs : List Gate) (legal : ∀ g ∈ gs, MonoGate g ∨ g.op=.not)
    (n R : ℕ) (chain : ℕ→Fin n→Bool)
    (rising : ∀i, LeF (chain i) (chain (i+1))) (long : 2^(depthN gs)≤R) :
    ∃ i<R, record gs (List.ofFn (chain i))=record gs (List.ofFn (chain (i+1))) := by
  let p := fun i=>profile (record gs (List.ofFn (chain i)))
  by_contra! no
  have down (i : ℕ) (hi : i<R) : p (i+1)<p i := by
    have dec : p (i+1)≤p i:=profile_drop gs _ _ (by simp) (leW_ofFn _ _ _ (rising i)) legal
    refine lt_of_le_of_ne dec ?_
    intro eq
    exact no i hi (profile_inj _ _ (by simp [record_len]) eq.symm)
  have price (i : ℕ) (hi : i≤R) : p i+i≤p 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a:=down i (by omega)
      have b:=ih (by omega)
      omega
  have lower:=price R le_rfl
  have upper : p 0 < 2^(depthN gs) := by
    simpa only [p,record_len] using profile_lt (record gs (List.ofFn (chain 0)))
  omega

end PEqualNP.Outside.L_clb_465_aux.Split
