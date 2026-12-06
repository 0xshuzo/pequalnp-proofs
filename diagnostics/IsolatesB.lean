import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171437_aux.Graph
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
namespace RepReads
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

/-- The wires that decide a set `N` of wires: at most one more per gate. -/
theorem needed (n : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ N : Finset ℕ, ∃ N' : Finset ℕ, N'.card ≤ N.card + gs.length ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ N', x.getD i false = y.getD i false) →
        ∀ i ∈ N, (wiresFrom gs x).getD i false = (wiresFrom gs y).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => intro N; exact ⟨N, by simp, fun x y _ _ h => h⟩
  | append_singleton gs g ih =>
    intro N
    have hgs : ∀ g ∈ gs, g.inputs.length ≤ 2 := fun g' h => hg g' (List.mem_append_left _ h)
    have hg2 : g.inputs.length ≤ 2 := hg g (by simp)
    by_cases hm : n + gs.length ∈ N
    · obtain ⟨N', hc, hN⟩ := ih hgs (N.erase (n + gs.length) ∪ g.inputs.toFinset)
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · have h1 := Finset.card_union_le (N.erase (n + gs.length)) g.inputs.toFinset
        have h2 := Finset.card_erase_of_mem hm
        have h3 := List.toFinset_card_le g.inputs
        have h4 : 0 < N.card := Finset.card_pos.2 ⟨_, hm⟩
        rw [List.length_append, List.length_singleton]
        omega
      · have H := hN x y hx hy h
        rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        split_ifs with hk
        · congr 1
          apply List.map_congr_left
          intro a ha
          exact H a (Finset.mem_union_right _ (List.mem_toFinset.2 ha))
        · exact H i (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hk, hi⟩))
    · obtain ⟨N', hc, hN⟩ := ih hgs N
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · rw [List.length_append, List.length_singleton]; omega
      · rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        have hk : i ≠ n + gs.length := fun h => hm (h ▸ hi)
        rw [if_neg hk, if_neg hk]
        exact hN x y hx hy h i hi


end RepReads
def row (n : ℕ) : ℕ := n * (n - 1) / 2

theorem row_mono : Monotone row := by
  intro a b h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem row_succ (n : ℕ) : row (n + 1) = row n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold row
    rw [show n.succ + 1 - 1 = n.succ by omega, Nat.succ_sub_one]
    change ((n + 1 + 1) * (n + 1)) / 2 = ((n + 1) * n) / 2 + (n + 1)
    rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring]
    omega

def edge {n : ℕ} (a b : Fin n) (hab : a < b) : Fin (row n) :=
  ⟨row b.val + a.val, by
    have h₁ : b.val + 1 ≤ n := b.isLt
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hab _) h₂⟩

theorem edge_inj {n : ℕ} {a b c d : Fin n} {hab : a < b} {hcd : c < d}
    (h : edge a b hab = edge c d hcd) : a = c ∧ b = d := by
  have e : row b.val + a.val = row d.val + c.val := congrArg Fin.val h
  have sep : ∀ {i j k : Fin n}, i < j → j < k → row j.val + i.val < row k.val := by
    intro i j k hij hjk
    have h₁ : j.val + 1 ≤ k.val := hjk
    have h₂ := row_mono h₁
    rw [row_succ] at h₂
    exact lt_of_lt_of_le (Nat.add_lt_add_left hij _) h₂
  have hbd : b = d := by
    rcases lt_trichotomy b d with hb | hb | hb
    · have := sep hab hb
      omega
    · exact hb
    · have := sep hcd hb
      omega
  subst d
  exact ⟨Fin.ext (by omega), rfl⟩

def Clique (n k : ℕ) (x : Fin (row n) → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ hab : a < b, x (edge a b hab) = true

theorem clique_iff {n k : ℕ} (x : Fin (row n) → Bool) :
    Clique n k x ↔ (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S,
      (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  constructor <;> rintro ⟨S, hS, h⟩ <;> refine ⟨S, hS, ?_⟩ <;> intro a ha b hb hab
  · change (List.ofFn x).getD (edge a b hab).val false = true
    simpa using h a ha b hb hab
  · have h' := h a ha b hb hab
    change (List.ofFn x).getD (edge a b hab).val false = true at h'
    simpa using h'

abbrev Colorable {n : ℕ} (c : ℕ) (x : Fin (row n)→Bool) :=
  ∃ f : Fin n→Fin c,∀ (a b : Fin n) (hab : a<b),x (edge a b hab)=true → f a≠f b


def extend {w m : ℕ} (z : Fin (row w)→Bool) (i : Fin (row m)) : Bool :=
  if h:i.val<row w then z ⟨i,h⟩ else false

theorem prefix_clique {w m k : ℕ} (sub : w≤m) (hk : 2≤k) (z : Fin (row w)→Bool) :
    Clique m k (extend z) ↔ Clique w k z := by
  classical
  let inc : Fin w ↪ Fin m := ⟨fun i=>i.castLE sub,fun _ _ e=>Fin.ext (congrArg (fun x : Fin m=>x.val) e)⟩
  have eq (a b : Fin w) (p : a<b) :
      extend (m:=m) z (edge (inc a) (inc b) p)=z (edge a b p) := by
    have sm := (edge a b p).isLt
    have lt : (edge (inc a) (inc b) p).val<row w:=sm
    simp only [extend,dif_pos lt]
    rfl
  constructor
  · rintro ⟨K,num,adj⟩
    have bound (a : Fin m) (aa : a∈K) : a.val<w := by
      by_contra no
      have other : ∃b∈K,b≠a := by
        obtain ⟨c,hc,d,hd,ne⟩:=Finset.one_lt_card.mp (show 1<K.card by omega)
        by_cases h:c=a
        · exact ⟨d,hd,fun e=>ne (h.trans e.symm)⟩
        · exact ⟨c,hc,h⟩
      obtain ⟨b,bb,diff⟩:=other
      rcases lt_or_gt_of_ne diff with p|p
      · have yes:=adj b bb a aa p
        have big : row w≤(edge b a p).val := by
          change row w≤row a.val+b.val
          exact le_trans (row_mono (by omega)) (Nat.le_add_right _ _)
        simp [extend,not_lt.mpr big] at yes
      · have yes:=adj a aa b bb p
        have big : row w≤(edge a b p).val := by
          change row w≤row b.val+a.val
          exact le_trans (row_mono (by omega)) (Nat.le_add_right _ _)
        simp [extend,not_lt.mpr big] at yes
    let pack : K ↪ Fin w := ⟨fun a=>⟨a.val.val,bound a.val a.property⟩,fun a b e=>by
      apply Subtype.ext;apply Fin.ext;exact congrArg (fun x : Fin w=>x.val) e⟩
    refine ⟨Finset.univ.map pack,by simpa using num,?_⟩
    intro a ha b hb p
    obtain ⟨aa,_,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨bb,_,rfl⟩:=Finset.mem_map.mp hb
    exact (eq (pack aa) (pack bb) p).symm.trans (adj aa.val aa.property bb.val bb.property p)
  · rintro ⟨K,num,adj⟩
    refine ⟨K.map inc,by simpa using num,?_⟩
    intro a ha b hb p
    obtain ⟨aa,aaK,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨bb,bbK,rfl⟩:=Finset.mem_map.mp hb
    exact (eq aa bb p).trans (adj aa aaK bb bbK p)
end PEqualNP.Outside.L_meta_171437_aux.Graph
