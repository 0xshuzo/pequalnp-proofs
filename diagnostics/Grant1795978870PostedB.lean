import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18810

abbrev I := Fin 13
abbrev Shore := I → Bool
def wt (a : Shore) := (List.ofFn a).count true
def missed (a : Shore) (l : I) := !(a l || a (l+1) || a (l+3) || a (l+9))
def vacant (b : Shore) (p : I) := !(b p || b (p-1) || b (p-3) || b (p-9))
def readBits (m : Nat) (i : I) := m.testBit i.val
def slim (m : Nat) := decide (wt (readBits m) ≤ 3) || decide (wt (missed (readBits m)) ≤ 3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem panel : ∀ k < 64, ∀ j < 128, slim (128 * k + j) = true := by decide +kernel

theorem dichotomy (a : Shore) : wt a ≤ 3 ∨ wt (missed a) ≤ 3 := by
  let m := Nat.ofBits a
  have hm : m < 8192 := lt_of_lt_of_eq (Nat.ofBits_lt_two_pow a) (by norm_num)
  have h := panel (m/128) (by omega) (m%128) (by omega)
  rw [Nat.div_add_mod] at h
  have read : readBits m = a := funext fun i => Nat.testBit_ofBits_lt a i.val i.isLt
  simpa only [slim,read,Bool.or_eq_true,decide_eq_true_eq] using h


open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (L : List Bool) (a : Bool) (w : ℕ) (h : L.length < w) :
    (L ++ [a]).getD w false = false := by
  rw [List.getD_eq_default]; simp; omega

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (U V : List Bool) (h : ∀ i, U.getD i false = true → V.getD i false = true) :
    op.eval (ins.map fun i => U.getD i false) = true →
    op.eval (ins.map fun i => V.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
    exact fun hall i hi => h i (hall i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
    exact fun ⟨i, hi, hv⟩ => ⟨i, hi, h i hv⟩

theorem ofFn_mono (n : ℕ) (x y : Fin n → Bool) (hxy : ∀ v : Fin n, x v = true → y v = true)
    (w : ℕ) : (List.ofFn x).getD w false = true → (List.ofFn y).getD w false = true := by
  by_cases hw : w < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some]
    exact hxy ⟨w, hw⟩
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp


theorem mono2 (gs : List Gate)
    (hleg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ U V : List Bool, U.length = V.length →
      (∀ i, U.getD i false = true → V.getD i false = true) →
      ∀ i, (wf gs U).getD i false = true → (wf gs V).getD i false = true := by
  induction gs with
  | nil => intro U V _ h i; exact h i
  | cons g gs ih =>
    intro U V hlen h i
    have hg := (hleg g (by simp)).1
    have := ih (fun g' hg' => hleg g' (by simp [hg']))
      (U ++ [g.op.eval (g.inputs.map fun i => U.getD i false)])
      (V ++ [g.op.eval (g.inputs.map fun i => V.getD i false)]) (by simp [hlen]) (by
        intro t
        rcases Nat.lt_trichotomy t U.length with ht | ht | ht
        · rw [getD_snoc_lt _ _ _ ht, getD_snoc_lt _ _ _ (by omega)]; exact h t
        · subst ht
          rw [getD_snoc_eq]
          have e2 := getD_snoc_eq V (g.op.eval (g.inputs.map fun i => V.getD i false))
          rw [← hlen] at e2
          rw [e2]
          exact eval_mono g.op hg g.inputs U V h
        · rw [getD_snoc_gt _ _ _ ht]; intro hf; exact absurd hf (by simp)) i
    simpa [wf] using this

theorem cmono (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) (n : ℕ)
    (x y : Fin n → Bool) (hxy : x ≤ y) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  intro h
  have h' : (wf C.gates (List.ofFn x)).getD C.output false = true := h
  exact mono2 C.gates (fun g hg => ⟨by
      rcases (hC g hg).1 with h | h
      · exact Or.inl h
      · exact Or.inr h, (hC g hg).2⟩) (List.ofFn x) (List.ofFn y) (by simp)
    (fun i => ofFn_mono n x y (fun v hv => by
      have := hxy v
      rw [Bool.le_iff_imp] at this
      exact this hv) i) C.output h'


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def inc (p l : I) := p=l ∨ p=l+1 ∨ p=l+3 ∨ p=l+9
instance (p l : I) : Decidable (inc p l) := by unfold inc; infer_instance
def join (a b : Shore) : List Bool := List.ofFn (fun i : Fin (13+13) => Fin.addCases a b i)
def one (p : I) : Shore := fun i => decide (i=p)
def hit (a b : Shore) := ∃ p l, inc p l ∧ a p=true ∧ b l=true
instance (a b : Shore) : Decidable (hit a b) := by unfold hit inc; infer_instance
def tests (C : Circuit) :=
  (∀ p l, missed (one p) l=false → C.eval (join (one p) (one l))=true) ∧
  ∀ a, wt a≤3 → C.eval (join a (missed a))=false ∧ C.eval (join (vacant a) a)=false
def exactBoard (C : Circuit) := ∀ a b, C.eval (join a b)=decide (hit a b)

theorem corner : ∀ p l : I, missed (one p) l=false ↔ inc p l := by decide +kernel
theorem backwards : ∀ p l : I, inc p l ↔ l=p ∨ l=p-1 ∨ l=p-3 ∨ l=p-9 := by decide +kernel
theorem fourOff : ∀ a b c d : Bool, (!(a || b || c || d))=true ↔
    a=false ∧ b=false ∧ c=false ∧ d=false := by decide
theorem missSpec (a : Shore) (l : I) :
    missed a l=true ↔ ∀ p, inc p l → a p=false := by
  rw [missed,fourOff]
  constructor
  · rintro ⟨h0,h1,h3,h9⟩ p (rfl|rfl|rfl|rfl) <;> assumption
  · intro h
    exact ⟨h _ (Or.inl rfl),h _ (Or.inr (Or.inl rfl)),h _ (Or.inr (Or.inr (Or.inl rfl))),
      h _ (Or.inr (Or.inr (Or.inr rfl)))⟩
theorem vacantSpec (b : Shore) (p : I) :
    vacant b p=true ↔ ∀ l, inc p l → b l=false := by
  rw [vacant,fourOff]
  constructor
  · rintro ⟨h0,h1,h3,h9⟩ l h
    rcases (backwards p l).mp h with rfl|rfl|rfl|rfl <;> assumption
  · intro h
    exact ⟨h _ ((backwards _ _).mpr (Or.inl rfl)),
      h _ ((backwards _ _).mpr (Or.inr (Or.inl rfl))),
      h _ ((backwards _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))),
      h _ ((backwards _ _).mpr (Or.inr (Or.inr (Or.inr rfl))))⟩

theorem orderJoin (C : Circuit) (hm : Monotone2 C) {a b u v : Shore}
    (ha : a≤u) (hb : b≤v) : C.eval (join a b)=true → C.eval (join u v)=true := by
  apply cmono C hm
  intro i
  induction i using Fin.addCases with
  | left j => simpa only [Fin.addCases_left] using ha j
  | right j => simpa only [Fin.addCases_right] using hb j

theorem sem {C : Circuit} (hm : Monotone2 C) : tests C ↔ exactBoard C := by
  constructor
  · rintro ⟨hp,hn⟩ a b
    by_cases h : hit a b

    · rw [decide_eq_true h]
      obtain ⟨p,l,i,ap,bl⟩ := h
      refine orderJoin C hm (a:=one p) (b:=one l) (u:=a) (v:=b) ?_ ?_ (hp p l ((corner p l).mpr i))
      · intro j; by_cases e : j=p <;> simp [one,e,ap]
      · intro j; by_cases e : j=l <;> simp [one,e,bl]
    · rw [decide_eq_false h]
      have bm : b ≤ missed a := by
        intro l
        apply Bool.le_iff_imp.mpr
        intro bl
        apply (missSpec a l).mpr
        intro p i
        cases eq : a p with
        | false => rfl
        | true => exact False.elim (h ⟨p,l,i,eq,bl⟩)
      have am : a ≤ vacant (missed a) := by
        intro p
        apply Bool.le_iff_imp.mpr
        intro ap
        apply (vacantSpec (missed a) p).mpr
        intro l i
        cases eq : missed a l with
        | false => rfl
        | true => exact False.elim (by have := (missSpec a l).mp eq p i; simp_all)
      cases eq : C.eval (join a b) with
      | false => rfl
      | true =>
        rcases dichotomy a with small | small
        · have up := orderJoin C hm (le_refl a) bm eq
          rw [(hn a small).1] at up
          cases up
        · have up := orderJoin C hm am bm eq
          rw [(hn (missed a) small).2] at up
          cases up
  · intro full
    constructor
    · intro p l h
      rw [full,decide_eq_true_iff]
      exact ⟨p,l,(corner p l).mp h,by simp [one],by simp [one]⟩
    · intro a _
      constructor
      · rw [full]
        apply decide_eq_false
        rintro ⟨p,l,i,ap,bl⟩
        have := (missSpec a l).mp bl p i
        simp_all
      · rw [full]
        apply decide_eq_false
        rintro ⟨p,l,i,ap,bl⟩
        have := (vacantSpec a p).mp ap l i
        simp_all

abbrev allOff : Shore := fun _ => false
def unitAt (b : Bool) := List.ofFn fun i : Fin 26 => decide (i.val = if b=true then 13 else 0)
theorem pointUnit : unitAt false=join (one 0) allOff := by decide +kernel
theorem lineUnit : unitAt true=join allOff (one 0) := by decide +kernel
theorem hhUnit {C : Circuit} (hc : exactBoard C) : ∀ b,C.eval (unitAt b)=false := by
  intro b
  cases b
  · rw [pointUnit,hc]
    apply decide_eq_false
    rintro ⟨p,l,i,ap,bl⟩
    cases bl
  · rw [lineUnit,hc]
    apply decide_eq_false
    rintro ⟨p,l,i,ap,bl⟩
    cases ap
theorem aoMono {C : Circuit} (hao : PEqualNP.TopForm.IsAO2 26 C) : Monotone2 C := fun g hg =>
  ⟨by rcases hao.1 g hg with h | h <;> simp [h], le_of_eq (hao.2.2 g hg)⟩
def fullAt (n : Nat) := ∃ C : Circuit, C.size≤n ∧ PEqualNP.TopForm.IsAO2 26 C ∧
    (∀ g∈C.gates,g.inputs.Nodup) ∧ C.output<26+C.size ∧ exactBoard C
theorem postedIff : (have x1 : (Fin (13 : ℕ) → Bool) → Fin (13 : ℕ) → Bool := fun (x1 : Fin (13 : ℕ) → Bool) (x2 : Fin (13 : ℕ)) => !(x1 x2 || x1 (x2 + (1 : Fin (13 : ℕ))) || x1 (x2 + (3 : Fin (13 : ℕ))) || x1 (x2 + (9 : Fin (13 : ℕ)))); have x2 : (Fin (13 : ℕ) → Bool) → (Fin (13 : ℕ) → Bool) → List Bool := fun (x2 x3 : Fin (13 : ℕ) → Bool) => List.ofFn fun (x4 : Fin ((13 : ℕ) + (13 : ℕ))) => Fin.addCases x2 x3 x4; have x3 : Fin (13 : ℕ) → Fin (13 : ℕ) → Bool := fun (x3 x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x3); ∃ (x4 : PEqualNP.CircuitLowerBounds.Circuit), x4.size ≤ (62 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (26 : ℕ) x4 ∧ (∀ x5 ∈ x4.gates, x5.inputs.Nodup) ∧ (∀ (x5 x6 : Fin (13 : ℕ)), x1 (x3 x5) x6 = Bool.false → x4.eval (x2 (x3 x5) (x3 x6)) = Bool.true) ∧ (∀ (x5 : Fin (13 : ℕ) → Bool), List.count Bool.true (List.ofFn x5) ≤ (3 : ℕ) → x4.eval (x2 x5 (x1 x5)) = Bool.false ∧ x4.eval (x2 (fun (x7 : Fin (13 : ℕ)) => !(x5 x7 || x5 (x7 - (1 : Fin (13 : ℕ))) || x5 (x7 - (3 : Fin (13 : ℕ))) || x5 (x7 - (9 : Fin (13 : ℕ))))) x5) = Bool.false) ∧ x4.output < (26 : ℕ) + x4.size ∧ ∀ (x5 : Bool), x4.eval (List.ofFn fun (x6 : Fin (26 : ℕ)) => Decidable.decide (↑x6 = if x5 = Bool.true then (13 : ℕ) else (0 : ℕ))) = Bool.false) ↔ fullAt 62 := by
  constructor
  · rintro ⟨C,hs,ha,hn,hp,hzero,ho,_⟩
    exact ⟨C,hs,ha,hn,ho,(sem (aoMono ha)).mp ⟨hp,hzero⟩⟩
  · rintro ⟨C,hs,ha,hn,ho,hc⟩
    obtain ⟨hp,hzero⟩ := (sem (aoMono ha)).mpr hc
    exact ⟨C,hs,ha,hn,hp,hzero,ho,hhUnit hc⟩

end PEqualNP.Outside.L_meta_18810
