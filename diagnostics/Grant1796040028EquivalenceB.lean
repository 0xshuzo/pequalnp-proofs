import PEqualNP.Defs
namespace Plane18488
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev I := Fin 21
abbrev Rect := Finset I × Finset I
def line (p l : I) : Prop := (l.val + 21 - p.val) % 21 ∈ ([0,5,7,17,20] : List ℕ)
instance (p l : I) : Decidable (line p l) := by unfold line; infer_instance
def flags : Finset (I × I) := Finset.univ.filter (fun e => line e.1 e.2)
def cost (r : Rect) := r.1.card + r.2.card - 1
def good (r : Rect) := r.1.Nonempty ∧ r.2.Nonempty ∧ ∀ p ∈ r.1, ∀ l ∈ r.2, line p l
def covers (S : Finset Rect) := ∀ p l, line p l → ∃ r ∈ S, p ∈ r.1 ∧ l ∈ r.2
theorem total : flags.card = 105 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem linear : ∀ p q : I, p ≠ q → ((Finset.univ : Finset I).filter (fun l => line p l ∧ line q l)).card ≤ 1 := by decide +kernel

theorem area (r : Rect) (h : good r) : (r.1 ×ˢ r.2).card = cost r := by
  have hp := Finset.card_pos.mpr h.1
  have hl := Finset.card_pos.mpr h.2.1
  rw [Finset.card_product]
  unfold cost
  by_cases one : r.1.card ≤ 1
  · have e : r.1.card = 1 := by omega
    simp [e]
  · obtain ⟨p,hp',q,hq',ne⟩ := Finset.one_lt_card.mp (by omega : 1 < r.1.card)
    have sub : r.2 ⊆ Finset.univ.filter (fun l => line p l ∧ line q l) := by
      intro l h'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.2 p hp' l h',h.2.2 q hq' l h'⟩
    have bound := (Finset.card_le_card sub).trans (linear p q ne)
    have e : r.2.card = 1 := by omega
    simp [e]

theorem boxFloor (S : Finset Rect) (ok : ∀ r∈S, good r) (all : covers S) : 105 ≤ ∑ r∈S, cost r := by
  classical
  have sub : flags ⊆ S.biUnion (fun r => r.1 ×ˢ r.2) := by
    rintro ⟨p,l⟩ h
    obtain ⟨r,hr,hp,hl⟩ := all p l (Finset.mem_filter.mp h).2
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_product.mpr ⟨hp,hl⟩⟩
  calc
    105 = flags.card := total.symm
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ r∈S, (r.1 ×ˢ r.2).card := Finset.card_biUnion_le
    _ = _ := Finset.sum_congr rfl (fun r hr => area r (ok r hr))

def nbr (p : I) := Finset.univ.filter (line p)
def star (p : I) : Rect := ({p},nbr p)
def stars := Finset.univ.image star
theorem rows : ∀ p, (nbr p).card=5 := by decide +kernel
theorem starGood : ∀ r∈stars, good r := by
  intro r hr
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hr
  refine ⟨Finset.singleton_nonempty _,Finset.card_pos.mp (by change 0 < (nbr p).card; rw [rows p]; decide),?_⟩
  intro x hx l hl
  have eq : x=p := Finset.mem_singleton.mp hx
  exact eq.symm ▸ (Finset.mem_filter.mp hl).2
theorem starCovers : covers stars := by
  intro p l hl
  exact ⟨star p,Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,Finset.mem_singleton_self _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem starTotal : (∑ r∈stars,cost r) = 105 := by decide +kernel
theorem optimum (k : ℕ) : (∃ S, (∀ r∈S,good r) ∧ covers S ∧ ∑ r∈S,cost r ≤ k+1) ↔ 104 ≤ k := by
  constructor
  · rintro ⟨S,ok,all,h⟩
    have := boxFloor S ok all
    omega
  · intro h
    exact ⟨stars,starGood,starCovers,by rw [starTotal]; omega⟩
end Plane18488

namespace Plane18488.AndFree_aux

open PEqualNP.CircuitLowerBounds

theorem getD_zip (w1 w2 : List Bool) (h : w1.length = w2.length) (i : ℕ) :
    (List.zipWith (fun a b => a || b) w1 w2).getD i false = (w1.getD i false || w2.getD i false) := by
  induction w1 generalizing w2 i with
  | nil => cases w2 <;> simp_all
  | cons a t ih =>
    cases w2 with
    | nil => simp at h
    | cons b s =>
      cases i with
      | zero => simp
      | succ i => simp only [List.zipWith_cons_cons, List.getD_cons_succ]; exact ih s (by simpa using h) i

theorem any_or (l : List ℕ) (f g : ℕ → Bool) :
    (l.map fun i => f i || g i).any id = ((l.map f).any id || (l.map g).any id) := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.any_cons, ih, id]; cases f a <;> cases g a <;> simp

theorem fold_hom (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.or) (w1 w2 : List Bool)
    (h : w1.length = w2.length) :
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (List.zipWith (fun a b => a || b) w1 w2) =
    List.zipWith (fun a b => a || b)
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w1)
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w2) := by
  induction gs generalizing w1 w2 with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hop : g.op = GateOp.or := hg g (by simp)
    have e : (List.zipWith (fun a b => a || b) w1 w2 ++
        [g.op.eval (g.inputs.map fun i => (List.zipWith (fun a b => a || b) w1 w2).getD i false)]) =
        List.zipWith (fun a b => a || b) (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)])
          (w2 ++ [g.op.eval (g.inputs.map fun i => w2.getD i false)]) := by
      rw [List.zipWith_append h]
      simp only [getD_zip w1 w2 h, hop, GateOp.eval, any_or, List.zipWith_cons_cons, List.zipWith_nil_left]
    rw [e]
    exact ih (fun g' hg' => hg g' (by simp [hg'])) _ _ (by simp [h])

theorem len_fold (gs : List Gate) (w : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).length =
      w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons]; simp; omega

theorem eval_hom (C : Circuit) (hg : ∀ g ∈ C.gates, g.op = GateOp.or) {n : ℕ} (a b : Fin n → Bool) :
    C.eval (List.ofFn fun i => a i || b i) = (C.eval (List.ofFn a) || C.eval (List.ofFn b)) := by
  have hz : (List.ofFn fun i => a i || b i) = List.zipWith (fun a b => a || b) (List.ofFn a) (List.ofFn b) := by
    apply List.ext_getElem <;> simp
  unfold Circuit.eval Circuit.wires
  rw [hz, fold_hom C.gates hg _ _ (by simp), getD_zip]
  rw [len_fold, len_fold]; simp

end Plane18488.AndFree_aux

open Plane18488.AndFree_aux in
theorem Plane18488.AndFree : ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x1 → (¬∃ (x3 : Fin x1.gates.length), (x1.gates.get x3).op = PEqualNP.CircuitLowerBounds.GateOp.and) → (∀ (x4 : Fin (42 : ℕ) → Bool), x1.eval (List.ofFn x4) = Bool.true ↔ ∃ (x5 : Fin (42 : ℕ)) (x6 : Fin (42 : ℕ)), (↑x5 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x6 ∧ (↑x6 + (21 : ℕ) - ↑x5) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ x4 x5 = Bool.true ∧ x4 x6 = Bool.true) → ∃ (x5 : Finset (Finset (Fin (21 : ℕ)) × Finset (Fin (21 : ℕ)))), (∀ x6 ∈ x5, x6.1.Nonempty ∧ x6.2.Nonempty ∧ ∀ x8 ∈ x6.1, ∀ x10 ∈ x6.2, (↑x10 + (21 : ℕ) - ↑x8) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ (∀ (x6 x7 : Fin (21 : ℕ)), (↑x7 + (21 : ℕ) - ↑x6) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)] → ∃ x9 ∈ x5, x6 ∈ x9.1 ∧ x7 ∈ x9.2) ∧ ∑ x6 ∈ x5, (x6.1.card + x6.2.card - (1 : ℕ)) ≤ List.countP (fun (x6 : PEqualNP.CircuitLowerBounds.Gate) => PEqualNP.CircuitLowerBounds.GateOp.casesOn x6.op Bool.false Bool.true Bool.false (fun (x7 : ℕ) => Bool.false) Bool.false) x1.gates + (1 : ℕ) := by
  intro C hm hna hc
  exfalso
  have hg : ∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or := by
    intro g hgm
    have h1 := (hm g hgm).1
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hgm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with h1 | h1
    · exact absurd ⟨i, h1⟩ hna
    · exact h1
  have hs : ∀ u : Fin 42, C.eval (List.ofFn fun i : Fin 42 => decide (i = u)) = false := by
    intro u
    by_contra h
    simp only [Bool.not_eq_false] at h
    obtain ⟨a, b, ⟨h1, h2, _⟩, h3, h4⟩ := (hc _).mp h
    simp at h3 h4
    subst h3; subst h4
    omega
  have h := eval_hom C hg (fun i : Fin 42 => decide (i = 0)) (fun i : Fin 42 => decide (i = 21))
  rw [hs, hs] at h
  have ht : C.eval (List.ofFn fun i : Fin 42 => decide (i = 0) || decide (i = 21)) = true := by
    rw [hc]
    exact ⟨0, 21, ⟨by decide, by decide, by decide⟩, by decide, by decide⟩
  rw [h] at ht
  exact absurd ht (by decide)

namespace Plane18488
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev W := Fin 42
def litPair (u v : W) : Prop := u.val < 21 ∧ 21 ≤ v.val ∧ (v.val+21-u.val)%21∈([0,5,7,17,20]:List Nat)
def listed := (List.range 21).flatMap (fun x => [(x,21+(x+20)%21),(x,21+x),(x,21+(x+5)%21),(x,21+(x+7)%21),(x,21+(x+17)%21)])
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem pairEq : ∀ u v : W, litPair u v ↔ (u.val,v.val) ∈ listed := by
  unfold litPair listed
  decide +kernel
def meetSpec (C : Circuit) := ∀ x : W → Bool, C.eval (List.ofFn x)=true ↔ ∃ u v : W, litPair u v ∧ x u =true ∧ x v=true
def listSpec (C : Circuit) := ∀ x : W → Bool, C.eval (List.ofFn x)=true ↔ ∃ u v : W, (u.val,v.val)∈listed ∧ x u =true ∧ x v=true
theorem specEq (C : Circuit) : meetSpec C ↔ listSpec C := by
  simp only [meetSpec,listSpec,pairEq]
def isOr (g : Gate) : Bool := GateOp.casesOn g.op false true false (fun (_ : ℕ) => false) false
theorem orEq (g : Gate) : g.op = .or ↔ isOr g = true := by
  rcases g with ⟨op,ins⟩
  cases op <;> simp [isOr]
theorem countEq (C : Circuit) : {i : Fin C.gates.length | (C.gates.get i).op = GateOp.or}.ncard = C.gates.countP isOr := by
  classical
  have count : C.gates.countP isOr = (Finset.univ.filter (fun i : Fin C.gates.length => isOr (C.gates.get i))).card := by
    simpa using List.countP_ofFn (fun i : Fin C.gates.length => C.gates.get i) isOr
  rw [count,Set.ncard_eq_toFinset_card']
  congr 1
  ext i
  simp only [Set.mem_toFinset,Set.mem_setOf_eq,Finset.mem_filter,Finset.mem_univ,true_and]
  exact orEq _

abbrev Posted := ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x1 → (∃ (x3 : Fin x1.gates.length), (x1.gates.get x3).op = PEqualNP.CircuitLowerBounds.GateOp.and) → (∀ (x4 : Fin (42 : ℕ) → Bool), x1.eval (List.ofFn x4) = Bool.true ↔ ∃ (x5 : Fin (42 : ℕ)) (x6 : Fin (42 : ℕ)), (↑x5 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x6 ∧ (↑x6 + (21 : ℕ) - ↑x5) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ x4 x5 = Bool.true ∧ x4 x6 = Bool.true) → ∃ (x5 : Finset (Finset (Fin (21 : ℕ)) × Finset (Fin (21 : ℕ)))), (∀ x6 ∈ x5, x6.1.Nonempty ∧ x6.2.Nonempty ∧ ∀ x8 ∈ x6.1, ∀ x10 ∈ x6.2, (↑x10 + (21 : ℕ) - ↑x8) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ (∀ (x6 x7 : Fin (21 : ℕ)), (↑x7 + (21 : ℕ) - ↑x6) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)] → ∃ x9 ∈ x5, x6 ∈ x9.1 ∧ x7 ∈ x9.2) ∧ ∑ x6 ∈ x5, (x6.1.card + x6.2.card - (1 : ℕ)) ≤ List.countP (fun (x6 : PEqualNP.CircuitLowerBounds.Gate) => PEqualNP.CircuitLowerBounds.GateOp.casesOn x6.op Bool.false Bool.true Bool.false (fun (x7 : ℕ) => Bool.false) Bool.false) x1.gates + (1 : ℕ)
abbrev Scalar := ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x1 → (∀ (x3 : Fin (42 : ℕ) → Bool), x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (42 : ℕ)) (x5 : Fin (42 : ℕ)), (↑x4, ↑x5) ∈ List.flatMap (fun (x6 : ℕ) => [(x6, (21 : ℕ) + (x6 + (20 : ℕ)) % (21 : ℕ)), (x6, (21 : ℕ) + x6), (x6, (21 : ℕ) + (x6 + (5 : ℕ)) % (21 : ℕ)), (x6, (21 : ℕ) + (x6 + (7 : ℕ)) % (21 : ℕ)), (x6, (21 : ℕ) + (x6 + (17 : ℕ)) % (21 : ℕ))]) (List.range (21 : ℕ)) ∧ x3 x4 = Bool.true ∧ x3 x5 = Bool.true) → (104 : ℕ) ≤ {x4 : Fin x1.gates.length | (x1.gates.get x4).op = PEqualNP.CircuitLowerBounds.GateOp.or}.ncard
theorem equivalent : Posted ↔ Scalar := by
  constructor
  · intro h C hm hs
    rw [countEq]
    apply (optimum (C.gates.countP isOr)).mp
    have hg := (specEq C).mpr hs
    by_cases a : ∃ i : Fin C.gates.length, (C.gates.get i).op = GateOp.and
    · exact h C hm a hg
    · exact Plane18488.AndFree C hm a hg
  · intro h C hm _ hs
    apply (optimum (C.gates.countP isOr)).mpr
    rw [←countEq]
    exact h C hm ((specEq C).mp hs)
end Plane18488
