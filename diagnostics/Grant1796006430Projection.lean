import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18894.Mono

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.BlindGate

theorem foldl_mono (gs : List Gate) (hAO : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ (w1 w2 : List Bool),
      w1.length = w2.length →
      (∀ i, w1.getD i false ≤ w2.getD i false) →
      ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) w1).getD i false ≤
           (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) w2).getD i false := by
  induction gs with
  | nil => intro w1 w2 _ hle i; exact hle i
  | cons g gs ih =>
    intro w1 w2 hlen hle
    have hg := hAO g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or :=
      fun g' hg' => hAO g' (List.mem_cons_of_mem g hg')
    have hstep : g.op.eval (g.inputs.map fun k => w1.getD k false) ≤
                 g.op.eval (g.inputs.map fun k => w2.getD k false) := by
      rcases hg with hop | hop <;> rw [hop]
      · simp only [GateOp.eval]
        cases h1 : (g.inputs.map fun k => w1.getD k false).all id
        · exact Bool.false_le _
        · have h2 : (g.inputs.map fun k => w2.getD k false).all id = true := by
            rw [List.all_eq_true] at h1 ⊢
            intro b hb
            rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
            have h1k := h1 (w1.getD k false) (List.mem_map.mpr ⟨k, hk, rfl⟩)
            have hle_k := hle k
            simp only [id] at h1k ⊢
            rw [h1k] at hle_k
            exact Bool.eq_true_of_true_le hle_k
          rw [h2]
      · simp only [GateOp.eval]
        cases h1 : (g.inputs.map fun k => w1.getD k false).any id
        · exact Bool.false_le _
        · have h2 : (g.inputs.map fun k => w2.getD k false).any id = true := by
            rw [List.any_eq_true] at h1 ⊢
            rcases h1 with ⟨b, hb, hbtrue⟩
            rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
            refine ⟨w2.getD k false, List.mem_map.mpr ⟨k, hk, rfl⟩, ?_⟩
            have hle_k := hle k
            simp only [id] at hbtrue ⊢
            rw [hbtrue] at hle_k
            exact Bool.eq_true_of_true_le hle_k
          rw [h2]
    apply ih hgs
    · simp [hlen]
    · intro i
      by_cases hi : i < w1.length
      · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by omega)]
        exact hle i
      · by_cases heq : i = w1.length
        · subst heq
          have h1 : (w1 ++ [g.op.eval (g.inputs.map fun k => w1.getD k false)]).getD w1.length false =
              g.op.eval (g.inputs.map fun k => w1.getD k false) := by simp [List.getD_eq_getElem?_getD]
          have h2 : (w2 ++ [g.op.eval (g.inputs.map fun k => w2.getD k false)]).getD w1.length false =
              g.op.eval (g.inputs.map fun k => w2.getD k false) := by rw [hlen]; simp [List.getD_eq_getElem?_getD]
          rw [h1, h2]
          exact hstep
        · have hge1 : (w1 ++ [g.op.eval (g.inputs.map fun k => w1.getD k false)]).length ≤ i := by simp; omega
          have hge2 : (w2 ++ [g.op.eval (g.inputs.map fun k => w2.getD k false)]).length ≤ i := by simp [← hlen]; omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

theorem main_proof :
    ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (n w : ℕ), PEqualNP.TopForm.IsAO2 n C →
      Monotone (fun x : Fin n → Bool => PEqualNP.BlindGate.wireValue C n x w) := by
  intro C n w hao x y hxy
  apply foldl_mono C.gates hao.1 (List.ofFn x) (List.ofFn y) (by simp)
  intro i
  by_cases hi : i < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
    exact hxy ⟨i, hi⟩
  · have h1 : (List.ofFn x).length ≤ i := by simp; omega
    have h2 : (List.ofFn y).length ≤ i := by simp; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]

end PEqualNP.Outside.L_meta_18894.Mono


namespace PEqualNP.Outside.L_meta_18894
open PEqualNP.HeptadCover PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.BlindGate
abbrev I := Fin 13
abbrev B := singerLines3 0
abbrev E (q p l : I) : Prop := l ≠ 0 ∧ p ∈ singerLines3 l ∧ (if q ∈ B then p=q else p∉B)
abbrev Tests (C : Circuit) (W : I → ℕ) : Prop :=
  ∀ q, let o := if q ∈ B then W q else C.output;
            (∀ p l, E q p l →
              PEqualNP.BlindGate.wireValue C 26 (fun i => decide (i = Fin.natAdd 13 l ∨
                (q ∉ B ∧ i = Fin.castAdd 13 p))) o = true) ∧
            (∀ P : Finset (Fin 13), (∀ p ∈ P, p ∉ B) → (q ∈ B → P = Bᶜ) →
              PEqualNP.BlindGate.wireValue C 26 (fun i => @Fin.addCases 13 13 (fun _ => Bool)
                (fun p => decide (p ∈ P ∨ p ∈ B))
                (fun l => decide (¬ ∃ p, E q p l ∧ (p ∈ P ∨ q ∈ B))) i) o = false)
abbrev AllInputs (C : Circuit) (W : I → ℕ) : Prop :=
  ∀ (x3 : Fin (26 : ℕ) → Bool), (C.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (13 : ℕ)) (x5 : Fin (13 : ℕ)), x4 ∉ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x5 ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (13 : ℕ) x5) = Bool.true) ∧ ∀ x4 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), PEqualNP.BlindGate.wireValue C (26 : ℕ) x3 (W x4) = Bool.true ↔ ∃ (x6 : Fin (13 : ℕ)), x6 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x6 ∧ x3 (Fin.natAdd (13 : ℕ) x6) = Bool.true
theorem fromTests (C : Circuit) (W : I → ℕ) (hao : IsAO2 26 C) (htests : Tests C W) : AllInputs C W := by
  classical
  have mono := Mono.main_proof
  intro x
  have verify (q : Fin 13) :
      PEqualNP.BlindGate.wireValue C 26 x (if q ∈ B then W q else C.output) = true ↔
      ∃ p l, E q p l ∧ x (Fin.natAdd 13 l) = true ∧
        (q ∉ B → x (Fin.castAdd 13 p) = true) := by
    let o := if q ∈ B then W q else C.output
    obtain ⟨positive, negative⟩ := htests q
    constructor
    · intro h
      by_contra absent
      let P : Finset (Fin 13) := if q ∈ B then Bᶜ else
        Finset.univ.filter (fun p => x (Fin.castAdd 13 p) = true ∧ p ∉ B)
      have valid : ∀ p ∈ P, p ∉ B := by
        intro p hp
        by_cases hq : q ∈ B
        · simpa [P, hq] using hp
        · have hm : x (Fin.castAdd 13 p) = true ∧ p ∉ B := by simpa [P, hq] using hp
          exact hm.2
      have maximal : q ∈ B → P = Bᶜ := fun hq => by simp [P, hq]
      have up : x ≤ @Fin.addCases 13 13 (fun _ => Bool)
          (fun p : Fin 13 => decide (p ∈ P ∨ p ∈ B))
          (fun l : Fin 13 => decide (¬∃ p, E q p l ∧ (p ∈ P ∨ q ∈ B))) := by
        intro i
        induction i using @Fin.addCases 13 13 with
        | left p =>
          simp only [Fin.addCases_left]
          cases hx : x (Fin.castAdd 13 p) with
          | false => simp
          | true =>
            by_cases hb : p ∈ B
            · simp [hb]
            · by_cases hq : q ∈ B <;> simp [P, hq, hx, hb]
        | right l =>
          simp only [Fin.addCases_right]
          cases hx : x (Fin.natAdd 13 l) with
          | false => simp
          | true =>
            have no : ¬∃ p, E q p l ∧ (p ∈ P ∨ q ∈ B) := by
              rintro ⟨p, he, hP | hq⟩
              · exact absent ⟨p, l, he, hx, fun hq => by
                  have hm : x (Fin.castAdd 13 p) = true ∧ p ∉ B := by simpa [P, hq] using hP
                  exact hm.1⟩
              · exact absent ⟨p, l, he, hx, fun hn => False.elim (hn hq)⟩
            simp [no]
      have rise := mono C 26 o hao up
      change PEqualNP.BlindGate.wireValue C 26 x o = true at h
      have impossible : true ≤ false := calc
        true = _ := h.symm
        _ ≤ _ := rise
        _ = false := negative P valid maximal
      exact (by decide : ¬ true ≤ false) impossible
    · rintro ⟨p, l, he, hl, hp⟩
      have low : (fun i => decide (i = Fin.natAdd 13 l ∨
          (q ∉ B ∧ i = Fin.castAdd 13 p))) ≤ x := by
        intro i
        by_cases hi : i = Fin.natAdd 13 l ∨ (q ∉ B ∧ i = Fin.castAdd 13 p)
        · rcases hi with rfl | ⟨hq, rfl⟩
          · rw [hl]; exact Bool.le_true _
          · rw [hp hq]; exact Bool.le_true _
        · change decide _ ≤ x i
          rw [decide_eq_false hi]; exact Bool.false_le _
      have rise := mono C 26 o hao low
      apply Bool.eq_true_of_true_le
      calc
        true = _ := (positive p l he).symm
        _ ≤ _ := rise
  constructor
  · have outside : (2 : Fin 13) ∉ B := by decide
    have h := verify 2
    simp only [outside, ite_false] at h
    change PEqualNP.BlindGate.wireValue C 26 x C.output = true ↔ _
    rw [h]
    constructor
    · rintro ⟨p, l, he, hl, hp⟩
      exact ⟨p, l, by simpa [E, outside] using he.2.2, he.1, he.2.1, hp (by simp), hl⟩
    · rintro ⟨p, l, hB, h0, he, hp, hl⟩
      exact ⟨p, l, ⟨h0, he, by simpa [outside] using hB⟩, hl, fun _ => hp⟩
  · intro q hq
    change q ∈ B at hq
    have h := verify q
    simp only [hq, ite_true] at h
    rw [h]
    constructor
    · rintro ⟨p, l, he, hl, _⟩
      have eq : p = q := by simpa [hq] using he.2.2
      exact ⟨l, he.1, eq ▸ he.2.1, hl⟩
    · rintro ⟨l, hl, he, hx⟩
      exact ⟨q, l, ⟨hl, he, by simp [hq]⟩, hx, fun hn => False.elim (hn True.intro)⟩

theorem toTests (C : Circuit) (W : I → ℕ) (h : AllInputs C W) : Tests C W := by
  classical
  intro q
  constructor
  · intro p l edge
    by_cases hq : q ∈ B
    · have heq : p=q := by simpa [E,hq] using edge.2.2
      subst p
      simp only [hq,ite_true]
      apply ((h _).2 q hq).mpr
      exact ⟨l,edge.1,edge.2.1,by simp⟩
    · simp only [hq,ite_false]
      apply ((h _).1).mpr
      exact ⟨p,l,by simpa [E,hq] using edge.2.2,edge.1,edge.2.1,by simp [hq],by simp⟩
  · intro P val maximal
    apply Bool.eq_false_iff.mpr
    intro yes
    by_cases hq : q ∈ B
    · simp only [hq,ite_true] at yes
      obtain ⟨l,hl,hql,on⟩ := ((h _).2 q hq).mp yes
      simp only [Fin.addCases_right,decide_eq_true_eq] at on
      exact on ⟨q,⟨hl,hql,by simp [hq]⟩,Or.inr True.intro⟩
    · simp only [hq,ite_false] at yes
      obtain ⟨p,l,hp,hl,hpl,px,lx⟩ := (h _).1.mp yes
      simp only [Fin.addCases_left,decide_eq_true_eq] at px
      simp only [Fin.addCases_right,decide_eq_true_eq] at lx
      exact lx ⟨p,⟨hl,hpl,by simpa [hq] using hp⟩,Or.inl (px.resolve_right hp)⟩

theorem exactTests (C : Circuit) (W : I → ℕ) (ao : IsAO2 26 C) : Tests C W ↔ AllInputs C W :=
  ⟨fromTests C W ao,toTests C W⟩
end PEqualNP.Outside.L_meta_18894
namespace PEqualNP.Outside.L_meta_18894.Transport
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

def MonoSize (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x) = f x

theorem relabel_mono {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : MonoSize n h s) : MonoSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this


abbrev W := Fin 21
abbrev V := Fin 26
def project (i : V) : W :=
  ([0,0,0,0,1,2,3,4,5,0,6,7,8,0,20,19,18,17,16,15,14,13,12,11,10,9] : List W).getD i.val 0
def adj (u v : W) : Prop :=
  (([1606144,1449984,724992,362496,181248,90624,1071104,535552,267776] : List Nat).getD u.val 0).testBit v.val=true ∨
  (([1606144,1449984,724992,362496,181248,90624,1071104,535552,267776] : List Nat).getD v.val 0).testBit u.val=true
instance (u v : W) : Decidable (adj u v) := by unfold adj;infer_instance
open PEqualNP.HeptadCover PEqualNP.TopForm
theorem table : ∀ u v : W, adj u v ↔ ∃ p l : I,p∉B ∧ l≠0 ∧ p∈singerLines3 l ∧
  ((project (Fin.castAdd 13 p)=u ∧ project (Fin.natAdd 13 l)=v) ∨
  (project (Fin.castAdd 13 p)=v ∧ project (Fin.natAdd 13 l)=u)) := by decide +kernel
theorem projection (C : Circuit) (d : I → ℕ) (ao : IsAO2 26 C) (test : Tests C d) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ C.size ∧ ∀ x : W → Bool,
      D.eval (List.ofFn x)=true ↔ ∃ a b : W,adj a b ∧ x a=true ∧ x b=true := by
  let h := fun x : V → Bool => C.eval (List.ofFn x)
  have bound : MonoSize 26 h C.size := ⟨C,fun g hg => ⟨ao.1 g hg,(ao.2.2 g hg).le⟩,le_rfl,fun _ => rfl⟩
  obtain ⟨D,ops,cost,sem⟩ := relabel_mono project h C.size bound
  refine ⟨D,ops,cost,?_⟩
  intro x
  rw [sem x]
  change C.eval (List.ofFn (x ∘ project)) = true ↔ _
  rw [(fromTests C d ao test (x ∘ project)).1]
  constructor
  · rintro ⟨p,l,hp,h0,hl,px,lx⟩
    exact ⟨_,_,(table _ _).mpr ⟨p,l,hp,h0,hl,Or.inl ⟨rfl,rfl⟩⟩,px,lx⟩
  · rintro ⟨a,b,edge,ax,bx⟩
    obtain ⟨p,l,hp,h0,hl,hpair⟩ := (table a b).mp edge
    rcases hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨p,l,hp,h0,hl,ax,bx⟩
    · exact ⟨p,l,hp,h0,hl,bx,ax⟩
end PEqualNP.Outside.L_meta_18894.Transport
