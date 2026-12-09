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

theorem exact_count (q n m : ℕ) :
    Nat.card {c : Fin (q^n) // properCode q n m c} =
      Nat.card ((graph n m).Coloring (Fin q)) :=
  Nat.card_congr (coding q n m)

end EncodedGraphColor
