import Mathlib
namespace EncodedGraphColor
def dig (n c pos : Nat) := (c / n^(pos-1)) % n
def pairIdx (u v : Nat) := max u v * (max u v - 1) / 2 + min u v
def adj (m u v : Nat) := (u != v) && m.testBit (pairIdx u v)

def colorable (q n m : Nat) : Bool := (List.range (q ^ n)).any fun c =>
  (List.range n).all fun u => (List.range n).all fun v =>
    !(adj m u v && dig q c (u+1) == dig q c (v+1))

private def word (q c i : ℕ) := c / q ^ i % q

private theorem encode {q : ℕ} (hq : 0 < q) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i, f i < q) →
    ∃ c < q^n, ∀ i < n, word q c i = f i := by
  intro n
  induction n with
  | zero =>
    intro f h
    exact ⟨0, by simp, by omega⟩
  | succ n ih =>
    intro f h
    obtain ⟨c,hc,digits⟩ := ih (fun i => f (i+1)) (fun i => h (i+1))
    have low := h 0
    refine ⟨f 0 + q*c,?_,?_⟩
    · calc f 0 + q*c < q + q*c := Nat.add_lt_add_right low _
           _ = (c+1)*q := by ring
           _ ≤ q^n*q := Nat.mul_le_mul_right q (by omega)
           _ = _ := (pow_succ q n).symm
    · intro i hi
      cases i with
      | zero => simp [word,Nat.add_mod,Nat.mod_eq_of_lt low]
      | succ i =>
        unfold word
        rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hq,
          Nat.div_eq_of_lt low,zero_add]
        exact digits i (by omega)

private theorem veto (a : Bool) (x y : ℕ) :
    (!(a && (x == y))) = true ↔ (a = true → x ≠ y) := by
  cases a <;> simp

private theorem decode (q n m : ℕ) : colorable q n m = true ↔
    ∃ c < q^n, ∀ u < n, ∀ v < n, adj m u v = true → word q c u ≠ word q c v := by
  simp only [colorable,List.any_eq_true,List.mem_range,List.all_eq_true,veto,dig,word,Nat.add_sub_cancel]

private theorem adj_comm (m i j : ℕ) : adj m i j = adj m j i := by
  by_cases h : i = j
  · subst j; rfl
  · unfold adj pairIdx
    have h₁ : (i != j) = true := bne_iff_ne.mpr h
    have h₂ : (j != i) = true := bne_iff_ne.mpr (Ne.symm h)
    rw [h₁,h₂,min_comm i j,max_comm i j]

def graph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj i j := adj m i.val j.val = true
  symm := ⟨fun i j h => (adj_comm m i.val j.val).symm.trans h⟩
  loopless := ⟨fun x => by simp [adj]⟩

private theorem base_pos {q n : ℕ} (c : Fin (q^n)) (i : Fin n) : 0 < q := by
  by_contra h
  have z : q = 0 := by omega
  subst q
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => simpa using c.isLt

def digits {q n : ℕ} (c : Fin (q^n)) (i : Fin n) : Fin q :=
  ⟨word q c.val i.val, Nat.mod_lt _ (base_pos c i)⟩

private theorem digits_surj (q n : ℕ) : Function.Surjective (@digits q n) := by
  intro f
  by_cases pos : 0 < q
  · let source (i : ℕ) : ℕ := if h : i < n then (f ⟨i,h⟩).val else 0
    have small i : source i < q := by
      unfold source
      split
      · exact Fin.isLt _
      · exact pos
    obtain ⟨c,hc,recovers⟩ := encode pos n source small
    refine ⟨⟨c,hc⟩,?_⟩
    funext i
    apply Fin.ext
    simpa [digits,source,i.isLt] using recovers i.val i.isLt
  · have hn : n = 0 := by
      by_contra h
      have := (f (⟨0,by omega⟩ : Fin n)).isLt
      omega
    subst n
    exact ⟨⟨0,by simp⟩,funext fun i => Fin.elim0 i⟩

noncomputable def digitEquiv (q n : ℕ) : Fin (q^n) ≃ (Fin n → Fin q) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨digits_surj q n,by simp⟩)

def properCode (q n m : ℕ) (c : Fin (q^n)) : Prop :=
  ∀ i j : Fin n, (graph n m).Adj i j → digits c i ≠ digits c j

/-- Exact bijection between proper positional codes and Mathlib colourings
of the represented simple graph. Empty palettes and graphs are included. -/
noncomputable def coding (q n m : ℕ) :
    {c : Fin (q^n) // properCode q n m c} ≃ (graph n m).Coloring (Fin q) := by
  let e := digitEquiv q n
  refine {
    toFun := fun c => { toFun := digits c.val, map_rel' := fun h => c.property _ _ h }
    invFun := fun f => ⟨e.symm (fun i => f i),?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro i j adj
    change e (e.symm (fun v => f v)) i ≠ e (e.symm (fun v => f v)) j
    rw [e.apply_symm_apply]
    exact f.valid adj
  · intro c
    apply Subtype.ext
    exact e.symm_apply_apply c.val
  · intro f
    ext i
    exact congrArg Fin.val (congrFun (e.apply_symm_apply (fun v => f v)) i)

theorem colorable_iff_graph (q n m : ℕ) :
    colorable q n m = true ↔ Nonempty ((graph n m).Coloring (Fin q)) := by
  rw [decode]
  constructor
  · rintro ⟨c,hc,good⟩
    have h : properCode q n m (⟨c,hc⟩ : Fin (q^n)) := by
      intro i j a hsame
      exact good i.val i.isLt j.val j.isLt a (congrArg Fin.val hsame)
    exact ⟨(coding q n m) ⟨⟨c,hc⟩,h⟩⟩
  · rintro ⟨f⟩
    let c := (coding q n m).symm f
    refine ⟨c.val.val,c.val.isLt,?_⟩
    intro u hu v hv a same
    exact c.property ⟨u,hu⟩ ⟨v,hv⟩ a (Fin.ext same)

private def edgeIdx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

private theorem tri_succ (j : ℕ) : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
  cases j with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    have h : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
    rw [h, Nat.add_mul_div_left _ _ (by omega)]

private theorem tri_mono {a b : ℕ} (hab : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

private theorem idx_lt_of_lt {i j n : ℕ} (h : i < j) (hn : j < n) :
    edgeIdx i j < n*(n-1)/2 := by
  have h₁ : edgeIdx i j < (j+1)*j/2 := by rw [tri_succ]; unfold edgeIdx; omega
  have h₂ := tri_mono (a:=j+1) (b:=n) (by omega)
  exact h₁.trans_le (by simpa using h₂)

def width (n : ℕ) := n*(n-1)/2

/-- Append the upper triangular row of a new vertex adjacent to every old vertex. -/
def withUniversal (n m : ℕ) := m % 2^(width n) ||| ((2^n-1) <<< width n)

private theorem bit_old {k n m : ℕ} (h : k < width n) :
    (withUniversal n m).testBit k = m.testBit k := by
  simp [withUniversal,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    h,show ¬ width n ≤ k by omega]

private theorem bit_new {n m i : ℕ} (hi : i < n) :
    (withUniversal n m).testBit (width n + i) = true := by
  simp [withUniversal,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    hi]

private theorem oldEdge {n m : ℕ} (i j : Fin n) :
    (graph (n+1) (withUniversal n m)).Adj i.castSucc j.castSucc ↔ (graph n m).Adj i j := by
  change adj (withUniversal n m) i.val j.val = true ↔ adj m i.val j.val = true
  by_cases h : i.val = j.val
  · simp [adj,h]
  · have below : pairIdx i.val j.val < width n := by
      rcases lt_or_gt_of_ne h with lt | gt
      · simpa [width,pairIdx,edgeIdx,min_eq_left lt.le,max_eq_right lt.le] using idx_lt_of_lt lt j.isLt
      · simpa [width,pairIdx,edgeIdx,min_eq_right gt.le,max_eq_left gt.le] using idx_lt_of_lt gt i.isLt
    simp only [adj,bit_old below]

private theorem apexEdge {n m : ℕ} (i : Fin n) :
    (graph (n+1) (withUniversal n m)).Adj i.castSucc (Fin.last n) := by
  change adj (withUniversal n m) i.val n = true
  have ne : (i.val != n) = true := bne_iff_ne.mpr (Nat.ne_of_lt i.isLt)
  simpa only [adj,ne,Bool.true_and,pairIdx,max_eq_right i.isLt.le,min_eq_left i.isLt.le,width]
    using (bit_new (m:=m) i.isLt)


private abbrev Old (q n m : ℕ) := (graph n m).Coloring (Fin q)
private abbrev New (q n m : ℕ) := (graph (n+1) (withUniversal n m)).Coloring (Fin (q+1))

private def shrink {q n m : ℕ} (c : New q n m) : Old q n m := by
  let p := Equiv.swap (c (Fin.last n)) (Fin.last q)
  have atApex : p (c (Fin.last n)) = Fin.last q := Equiv.swap_apply_left _ _
  have small (i : Fin n) : (p (c i.castSucc)).val < q := by
    have neq : p (c i.castSucc) ≠ Fin.last q := by
      rw [← atApex]
      exact p.injective.ne (c.valid (apexEdge i))
    have bound := (p (c i.castSucc)).isLt
    by_contra hn
    apply neq
    apply Fin.ext
    change (p (c i.castSucc)).val = q
    omega
  let f (i : Fin n) : Fin q := ⟨(p (c i.castSucc)).val,small i⟩
  refine {toFun := f, map_rel' := ?_}
  intro i j e h
  have eqp : p (c i.castSucc) = p (c j.castSucc) := Fin.ext (congrArg (fun x : Fin q => x.val) h)
  exact c.valid ((oldEdge i j).mpr e) (p.injective eqp)

private def grow {q n m : ℕ} (c : Old q n m) : New q n m := by
  let f (i : Fin (n+1)) : Fin (q+1) :=
    if h : i.val < n then (c ⟨i.val,h⟩).castSucc else Fin.last q
  refine {toFun := f, map_rel' := ?_}
  intro i j edge heq
  have vals := congrArg Fin.val heq
  change (f i).val = (f j).val at vals
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · let a : Fin n := ⟨i.val,hi⟩
    let b : Fin n := ⟨j.val,hj⟩
    have old : (graph n m).Adj a b := (oldEdge a b).mp edge
    apply c.valid old
    exact Fin.ext (by simpa [f,hi,hj,a,b] using vals)
  · have lo := (c (⟨i.val,hi⟩ : Fin n)).isLt
    simp only [f,dite_eq_left hi,dite_eq_right hj,Fin.val_castSucc,Fin.val_last] at vals
    omega
  · have lo := (c (⟨j.val,hj⟩ : Fin n)).isLt
    simp only [f,dite_eq_right hi,dite_eq_left hj,Fin.val_castSucc,Fin.val_last] at vals
    omega
  · have hi' := i.isLt
    have hj' := j.isLt
    exact (graph (n+1) (withUniversal n m)).ne_of_adj edge (Fin.ext (by omega))

private def paint {K V : Type} {G : SimpleGraph V} (p : Equiv.Perm K) (c : G.Coloring K) :
    G.Coloring K :=
  {toFun := fun i => p (c i), map_rel' := fun h => p.injective.ne (c.valid h)}

private theorem grow_old {q n m : ℕ} (c : Old q n m) (i : Fin n) :
    grow c i.castSucc = (c i).castSucc := by
  change (if h : i.val < n then _ else _) = _
  rw [dite_eq_left i.isLt]
  apply congrArg Fin.castSucc
  apply congrArg (fun x => c x)
  exact Fin.ext rfl

private theorem grow_apex {q n m : ℕ} (c : Old q n m) :
    grow c (Fin.last n) = Fin.last q := by
  change (if h : n < n then _ else _) = _
  rw [dite_eq_right (Nat.lt_irrefl _)]

private theorem shrink_old {q n m : ℕ} (c : New q n m) (i : Fin n) :
    ((shrink c) i).castSucc =
      (Equiv.swap (c (Fin.last n)) (Fin.last q)) (c i.castSucc) := by
  apply Fin.ext
  rfl

private theorem apex_back {q : ℕ} (a : Fin (q+1)) :
    (Equiv.swap a (Fin.last q)).symm (Fin.last q) = a :=
  (Equiv.symm_apply_eq _).mpr (Equiv.swap_apply_left _ _).symm

/-- A colouring of the enlarged graph records precisely the colour of the
universal vertex and a colouring of the old graph with one fewer colour. -/
def universalEquiv (q n m : ℕ) :
    (graph (n+1) (withUniversal n m)).Coloring (Fin (q+1)) ≃
      Fin (q+1) × (graph n m).Coloring (Fin q) where
  toFun c := (c (Fin.last n),shrink c)
  invFun t := paint (Equiv.swap t.1 (Fin.last q)).symm (grow t.2)
  left_inv c := by
    let p := Equiv.swap (c (Fin.last n)) (Fin.last q)
    apply DFunLike.ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change p.symm (grow (shrink c) (Fin.last n)) = c (Fin.last n)
      rw [grow_apex]
      exact apex_back _
    · change p.symm (grow (shrink c) j.castSucc) = c j.castSucc
      rw [grow_old,shrink_old]
      exact p.symm_apply_apply _
  right_inv t := by
    rcases t with ⟨a,c⟩
    let p := Equiv.swap a (Fin.last q)
    let colored := paint p.symm (grow c)
    have apex : colored (Fin.last n) = a := by
      change p.symm (grow c (Fin.last n)) = a
      rw [grow_apex]
      exact apex_back _
    refine Prod.ext apex ?_
    apply DFunLike.ext
    intro j
    have old : colored j.castSucc = p.symm ((c j).castSucc) := by
      change p.symm (grow c j.castSucc) = _
      rw [grow_old]
    have back := shrink_old colored j
    rw [apex,old] at back
    change ((shrink colored) j).castSucc = p (p.symm ((c j).castSucc)) at back
    rw [p.apply_symm_apply] at back
    exact Fin.ext (congrArg (fun y : Fin (q+1) => y.val) back)

theorem universal_code_count (q n m : ℕ) :
    Nat.card {c : Fin ((q+1)^(n+1)) // properCode (q+1) (n+1) (withUniversal n m) c} =
      (q+1) * Nat.card {c : Fin (q^n) // properCode q n m c} := by
  rw [Nat.card_congr (coding (q+1) (n+1) (withUniversal n m)),Nat.card_congr (coding q n m),
    Nat.card_congr (universalEquiv q n m),Nat.card_prod,Nat.card_fin]

end EncodedGraphColor
