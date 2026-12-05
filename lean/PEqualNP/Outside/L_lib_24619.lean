import PEqualNP.Defs
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_24619_aux
open PEqualNP.UniformTemplate
def Triple {n : Nat} (P : Fin n → Prop) :=
  ∃ x : Fin n, P x ∧ ∃ y : Fin n, (x<y ∧ P y) ∧ ∃ z : Fin n, y<z ∧ P z

theorem sort3 {n} {P : Fin n → Prop} (a b c : Fin n) (pa : P a) (pb : P b) (pc : P c)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : Triple P := by
  rcases lt_or_gt_of_ne ab with ab|ba <;> rcases lt_or_gt_of_ne ac with ac|ca <;> rcases lt_or_gt_of_ne bc with bc|cb
  all_goals first
    | exact ⟨a,pa,b,⟨ab,pb⟩,c,bc,pc⟩
    | exact ⟨a,pa,c,⟨ac,pc⟩,b,cb,pb⟩
    | exact ⟨b,pb,a,⟨ba,pa⟩,c,ac,pc⟩
    | exact ⟨b,pb,c,⟨bc,pc⟩,a,ca,pa⟩
    | exact ⟨c,pc,a,⟨ca,pa⟩,b,ab,pb⟩
    | exact ⟨c,pc,b,⟨cb,pb⟩,a,ba,pa⟩
    | omega

def Low {n : Nat} (m : Nat) (R : Fin n → Prop) (v : Fin n) :=
  ¬ Triple (fun w => adj m v w=true ∧ ¬R w)
noncomputable def peel {n} (m : Nat) (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (Low m (·∈S))

theorem mem_peel {n m} (S : Finset (Fin n)) (v : Fin n) :
    v∈peel m S ↔ Low m (·∈S) v := by classical simp [peel]

theorem peel_mono {n} (m : Nat) : Monotone (peel (n:=n) m) := by
  intro S T le v hv
  rw [mem_peel] at hv ⊢
  rintro ⟨x,⟨ex,hx⟩,y,⟨xy,ey,hy⟩,z,yz,ez,hz⟩
  exact hv ⟨x,⟨ex,fun h=>hx (le h)⟩,y,⟨xy,ey,fun h=>hy (le h)⟩,z,yz,ez,fun h=>hz (le h)⟩
noncomputable def gone {n} (m : Nat) : Nat → Finset (Fin n)
  | 0 => ∅
  | k+1 => peel m (gone m k)

def Out {n : Nat} (m : Nat) (c : Fin n → Bool) (p : Fin n → Nat) :=
  ∀ v : Fin n, c v=false → ¬ Triple (fun w => adj m v w=true ∧ (c w=true ∨ p v≤p w))
def Inside {n : Nat} (m : Nat) (c : Fin n → Bool) :=
  ∀ v : Fin n,c v=true → Triple (fun w => adj m v w=true ∧ c w=true)
def Coloring {n : Nat} (m : Nat) (D : Fin n → Prop) := ∃ f : Fin n → Fin 3,
  ∀ u v, D u → D v → adj m u v=true → f u≠f v

theorem keeps_core {n m} {c : Fin n → Bool} (hc : Inside m c) (k : Nat) :
    ∀ v : Fin n, c v=true → v∉gone m k := by
  induction k with
  | zero => simp [gone]
  | succ k ih =>
    intro v cv e
    obtain ⟨x,⟨ex,cx⟩,y,⟨xy,ey,cy⟩,z,yz,ez,cz⟩ := hc v cv
    exact (mem_peel _ v).mp e ⟨x,⟨ex,ih x cx⟩,y,⟨xy,ey,ih y cy⟩,z,yz,ez,ih z cz⟩

theorem recover {n m} {c : Fin n → Bool} {p : Fin n → Nat} (ho : Out m c p) (hi : Inside m c)
    (j : Nat) (fixed : gone (n:=n) m (j+1)=gone m j) : ∀ v : Fin n, v∉gone m j ↔ c v=true := by
  have force (t : Nat) : ∀ v : Fin n, p v=t → v∉gone m j → c v=true := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro v eq alive
      by_contra bad
      have low : ¬ Low m (·∈gone m j) v := fun h => alive (fixed ▸ (mem_peel _ v).mpr h)
      classical
      obtain ⟨x,⟨ex,hx⟩,y,⟨xy,ey,hy⟩,z,yz,ez,hz⟩ := not_not.mp low
      have above (w : Fin n) (hw : w∉gone m j) : c w=true ∨ p v≤p w := by
        by_cases h : p w<t
        · exact Or.inl (ih _ h w rfl hw)
        · exact Or.inr (by omega)
      exact ho v (Bool.eq_false_iff.mpr bad) ⟨x,⟨ex,above x hx⟩,y,⟨xy,ey,above y hy⟩,z,yz,ez,above z hz⟩
  exact fun v => ⟨force _ v rfl,keeps_core hi j v⟩

theorem sym_edge {n} (m : Nat) (x y : Fin n) : adj m x y = adj m y x := by
  simp only [adj,pairIdx]
  rw [min_comm (x:ℕ) (y:ℕ),max_comm (x:ℕ) (y:ℕ),bne_comm]

theorem extend_color {n m} {c : Fin n → Bool} {p : Fin n → Nat} (ho : Out m c p)
    (base : Coloring m (fun v => c v=true)) : Coloring m (n:=n) (fun _ => True) := by
  classical
  have go (U : Finset (Fin n)) : (∀ u∈U,c u=false) → Coloring m (fun v => c v=true ∨ v∈U) := by
    induction U using Finset.strongInductionOn
    rename_i U ih
    ·
      intro out
      by_cases emp : U=∅
      · simpa [emp,Coloring] using base
      obtain ⟨v,hv,minimal⟩ := Finset.exists_min_image U p (Finset.nonempty_iff_ne_empty.mpr emp)
      obtain ⟨f,proper⟩ := ih (U.erase v) (Finset.erase_ssubset hv) (fun x hx => out x (Finset.mem_of_mem_erase hx))
      let D := fun w => c w=true ∨ w∈U.erase v
      have free : ∃ t : Fin 3, ∀ w, D w → adj m v w=true → f w≠t := by
        by_contra! bad
        obtain ⟨x,hx,ex,fx⟩ := bad 0
        obtain ⟨y,hy,ey,fy⟩ := bad 1
        obtain ⟨z,hz,ez,fz⟩ := bad 2
        have can (w : Fin n) (h : D w) : c w=true ∨ p v≤p w :=
          h.imp_right (fun h => minimal w (Finset.mem_of_mem_erase h))
        have neq {a b : Fin n} {i j : Fin 3} (hi : f a=i) (hj : f b=j) (ne : i≠j) : a≠b :=
          fun e => ne (hi.symm.trans ((congrArg f e).trans hj))
        apply ho v (out v hv)
        exact sort3 x y z ⟨ex,can x hx⟩ ⟨ey,can y hy⟩ ⟨ez,can z hz⟩ (neq fx fy (by decide)) (neq fx fz (by decide)) (neq fy fz (by decide))
      obtain ⟨t,ht⟩ := free
      refine ⟨fun x=>if x=v then t else f x,?_⟩
      have old (w : Fin n) (h : c w=true ∨ w∈U) (neq : w≠v) : D w :=
        h.imp_right (fun hh=>Finset.mem_erase.mpr ⟨neq,hh⟩)
      intro x y hx hy e
      by_cases xx : x=v <;> by_cases yy : y=v
      · subst x; subst y; simp [adj] at e
      · subst x; simpa [yy] using (ht y (old y hy yy) e).symm
      · subst y; simpa [xx] using ht x (old x hx xx) ((sym_edge m v x).trans e)
      · simpa [xx,yy] using proper x y (old x hx xx) (old y hy yy) e
  let U := Finset.univ.filter (fun u => c u=false)
  obtain ⟨f,ok⟩ := go U (fun u hu => (Finset.mem_filter.mp hu).2)
  have all (u : Fin n) : c u=true ∨ u∈U := by cases eq:c u <;> simp [U,eq]
  exact ⟨f,fun x y _ _ => ok x y (all x) (all y)⟩
theorem readColors : ∀ (n m : ℕ), PEqualNP.UniformTemplate.threeCol n m = true →
  ∃ c : Fin n → Fin 3, ∀ u v : Fin n,
    PEqualNP.UniformTemplate.adj m u.val v.val = true → c u ≠ c v := by
  intro n m h
  obtain ⟨col, _, allRows⟩ := List.any_eq_true.mp h
  let color (i : Fin n) : Fin 3 := ⟨PEqualNP.UniformTemplate.dig 3 col (i.val+1), by
    unfold PEqualNP.UniformTemplate.dig
    exact Nat.mod_lt _ (by decide)⟩
  refine ⟨color, ?_⟩
  intro u v uv eq
  have row := List.all_eq_true.mp allRows u.val (List.mem_range.mpr u.isLt)
  have cell := List.all_eq_true.mp row v.val (List.mem_range.mpr v.isLt)
  have same := congrArg Fin.val eq
  change PEqualNP.UniformTemplate.dig 3 col (u.val+1) = PEqualNP.UniformTemplate.dig 3 col (v.val+1) at same
  simp [uv, same] at cell

namespace ColorCode

private theorem packColors (n : ℕ) (c : Fin n → Fin 3) :
    ∃ z < 3^n, ∀ i : Fin n, (z / 3^i.val) % 3 = (c i).val := by
  induction n with
  | zero => exact ⟨0, by decide, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨tail, small, digit⟩ := ih (fun i => c i.succ)
    let head := (c 0).val
    have hh : head < 3 := (c 0).isLt
    refine ⟨head + 3*tail, ?_, ?_⟩
    · rw [pow_succ]
      omega
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Nat.mod_eq_of_lt hh,head]
      · simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        have quotient : (head+3*tail)/3 = tail := by omega
        rw [quotient]
        exact digit j

end ColorCode

open ColorCode in
theorem writeColors : ∀ (n m : ℕ) (c : Fin n → Fin 3),
  (∀ u v : Fin n, PEqualNP.UniformTemplate.adj m u.val v.val = true → c u ≠ c v) →
  PEqualNP.UniformTemplate.threeCol n m = true := by
  intro n m c proper
  obtain ⟨z, small, digits⟩ := ColorCode.packColors n c
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_range.mpr small, List.all_eq_true.mpr ?_⟩
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  let u : Fin n := ⟨i,List.mem_range.mp hi⟩
  let v : Fin n := ⟨j,List.mem_range.mp hj⟩
  have first : PEqualNP.UniformTemplate.dig 3 z (i+1) = (c u).val := by
    simpa only [PEqualNP.UniformTemplate.dig,Nat.add_sub_cancel] using digits u
  have second : PEqualNP.UniformTemplate.dig 3 z (j+1) = (c v).val := by
    simpa only [PEqualNP.UniformTemplate.dig,Nat.add_sub_cancel] using digits v
  cases h : PEqualNP.UniformTemplate.adj m i j with
  | false => simp [h]
  | true =>
    have diff : (c u).val ≠ (c v).val := fun eq => proper u v h (Fin.ext eq)
    simp [h,first,second,diff]

theorem finset_iterate_stabilizes_from_empty {α : Type*} [Fintype α]
    (F : Finset α → Finset α) (hF : Monotone F) (S : ℕ → Finset α)
    (h0 : S 0 = ∅) (hs : ∀ i, S (i+1) = F (S i))
    (k : ℕ) (hk : Fintype.card α ≤ k) : S (k+1) = S k := by
  classical
  have grow (i : ℕ) : S i ≤ S (i+1) := by
    induction i with
    | zero => rw [h0]; exact Finset.empty_subset _
    | succ i ih => exact (hs i).symm ▸ (hs (i+1)).symm ▸ hF ih
  have strict (i : ℕ) (h : S (i+1) ≠ S i) : (S i).card < (S (i+1)).card :=
    Finset.card_lt_card (lt_of_le_of_ne (grow i) (Ne.symm h))
  have count (i : ℕ) (h : S (i+1) ≠ S i) : i+1 ≤ (S (i+1)).card := by
    induction i with
    | zero => have step := strict 0 h; omega
    | succ i ih =>
      have prev : S (i+1) ≠ S i := by
        intro eq
        apply h
        exact (hs (i+1)).trans ((congrArg F eq).trans (hs i).symm)
      have c := ih prev
      have step := strict (i+1) h
      omega
  by_contra ne
  have a := count k ne
  have b := Finset.card_le_univ (S (k+1))
  omega

namespace EvenWalks

private theorem bipartite : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) →
  (∀ v : Fin n, ¬ Relation.ReflTransGen
    (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) (v, false) (v, true)) →
  ∃ b : Fin n → Bool, ∀ u v, adj u v = true → b u ≠ b v := by
  classical
  intro n adj sym noOdd
  let step (p q : Fin n × Bool) := adj p.1 q.1 = true ∧ q.2 = !p.2
  let side (v : Fin n) (b : Bool) := Finset.univ.filter fun q : Fin n × Bool =>
    Relation.ReflTransGen step (v,b) q
  have shift (u v : Fin n) (h : adj u v = true) (b : Bool) : side u b = side v (!b) := by
    ext q
    simp only [side, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun path => Relation.ReflTransGen.head
          (show step (v,!b) (u,b) from ⟨(sym v u).trans h, by simp⟩) path
    · exact fun path => Relation.ReflTransGen.head (show step (u,b) (v,!b) from ⟨h,rfl⟩) path
  have distinct (v : Fin n) : side v false ≠ side v true := by
    intro e
    have mem : (v,true) ∈ side v true := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
    rw [← e] at mem
    exact noOdd v (Finset.mem_filter.mp mem).2
  let rank := Fintype.equivFin (Finset (Fin n × Bool))
  refine ⟨fun v => decide (rank (side v false) < rank (side v true)), ?_⟩
  intro u v h
  have left := shift u v h false
  have right := shift u v h true
  simp only [Bool.not_false, Bool.not_true] at left right
  change decide (rank (side u false) < rank (side u true)) ≠ decide (rank (side v false) < rank (side v true))
  rw [left, right]
  have ne := rank.injective.ne (distinct v)
  rcases lt_or_gt_of_ne ne with lt | gt
  · simp [lt, lt_asymm lt]
  · simp [gt, lt_asymm gt]

theorem color_of_no_edge_inside {n : ℕ} (R E : Fin n → Fin n → Prop)
    (symR : ∀ x y, R x y → R y x) (reflE : ∀ x, E x x)
    (symE : ∀ x y, E x y → E y x) (transE : ∀ x y z, E x y → E y z → E x z)
    (two : ∀ x z y, R x z → R z y → E x y) (none : ¬ ∃ x y, R x y ∧ E x y) :
    ∃ c : Fin n → Bool, ∀ x y, R x y → c x ≠ c y := by
  classical
  let adj (x y : Fin n) := decide (R x y)
  have symmetric (x y : Fin n) : adj x y = adj y x :=
    decide_eq_decide.mpr ⟨symR x y,symR y x⟩
  have closed (u : Fin n) : ¬ Relation.ReflTransGen
      (fun p q : Fin n × Bool => adj p.1 q.1 = true ∧ q.2 = !p.2) (u,false) (u,true) := by
    let step := fun p q : Fin n × Bool => adj p.1 q.1 = true ∧ q.2 = !p.2
    have track (q : Fin n × Bool) (h : Relation.ReflTransGen step (u,false) q) :
        (q.2 = false → E u q.1) ∧ (q.2 = true → ∃ a, E u a ∧ R a q.1) := by
      induction h with
      | refl => exact ⟨fun _ => reflE u,by simp⟩
      | @tail a b path e ih =>
        obtain ⟨edge,flip⟩ := e
        have edge' : R a.1 b.1 := of_decide_eq_true edge
        cases ha : a.2 with
        | false => exact ⟨by simp [flip,ha],fun _ => ⟨a.1,ih.1 ha,edge'⟩⟩
        | true =>
          obtain ⟨x,ex,rx⟩ := ih.2 ha
          exact ⟨fun _ => transE _ _ _ ex (two x a.1 b.1 rx edge'),by simp [flip,ha]⟩
    intro h
    obtain ⟨x,ex,rx⟩ := (track (u,true) h).2 rfl
    exact none ⟨x,u,rx,symE u x ex⟩
  obtain ⟨c,hc⟩ := bipartite n adj symmetric closed
  exact ⟨c,fun x y e => hc x y (decide_eq_true e)⟩

end EvenWalks

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

def pack {n : ℕ} (x y z : Fin n) : ℕ := x.val + n * (y.val + n * z.val)

private theorem join_lt {n k u v : ℕ} (hu : u < n) (hv : v < k) :
    u + n * v < n * k := by
  calc
    u + n * v < n + n * v := by omega
    _ = n * (v + 1) := by ring
    _ ≤ n * k := Nat.mul_le_mul_left _ hv

theorem pack_lt {n : ℕ} (x y z : Fin n) : pack x y z < n ^ 3 := by
  simpa [pack, pow_succ, Nat.mul_comm, Nat.mul_assoc] using
    join_lt x.isLt (join_lt y.isLt z.isLt)

@[local simp] theorem digit1 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 1 = x := by
  simp [dig, pack, Nat.mod_eq_of_lt x.isLt]

@[local simp] theorem digit2 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 2 = y := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

@[local simp] theorem digit3 {n : ℕ} (x y z : Fin n) : dig n (pack x y z) 3 = z := by
  have hn : 0 < n := by have := x.isLt; omega
  simp [dig, pack, pow_two, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt y.isLt, Nat.mod_eq_of_lt z.isLt]

@[local simp] theorem replace1 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 1 v = pack v y z := by
  simp only [setDig, digit1, Nat.reduceSub, pow_zero, Nat.mul_one]
  simp [pack, Nat.add_comm]

@[local simp] theorem replace2 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 2 v = pack x v z := by
  simp only [setDig, digit2, Nat.reduceSub, pow_one]
  unfold pack
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (y : ℕ) n, Nat.mul_comm (v : ℕ) n]
  omega

@[local simp] theorem replace3 {n : ℕ} (x y z v : Fin n) :
    setDig n (pack x y z) 3 v = pack x y v := by
  simp only [setDig, digit3, Nat.reduceSub]
  unfold pack
  have expand (a : ℕ) : (x : ℕ) + n * ((y : ℕ) + n * a) = x + n * y + a * n ^ 2 := by ring
  rw [expand, expand]
  omega

def run (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :=
  rs.foldl (fun l r => l ++ [evalRule n 3 m s l r]) acc

theorem run_extends (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :
    ∃ tail, run n m s rs acc = acc ++ tail := by
  induction rs generalizing acc with
  | nil => exact ⟨[], by simp [run]⟩
  | cons r rs ih =>
    obtain ⟨tail, h⟩ := ih (acc ++ [evalRule n 3 m s acc r])
    exact ⟨evalRule n 3 m s acc r :: tail, h.trans (by simp)⟩

theorem run_length (n m : ℕ) (s : List ℕ) (rs : List Rule) (acc : List ℕ) :
    (run n m s rs acc).length = acc.length + rs.length := by
  induction rs generalizing acc with
  | nil => simp [run]
  | cons r rs ih =>
    change (run _ _ _ rs (_ ++ [_])).length = _
    rw [ih]
    simp
    omega

def needed : Rule → ℕ
  | .and i j | .or i j => max (i - 1 + 1) (j - 1 + 1)
  | .not i | .ex _ i => i - 1 + 1
  | _ => 0

theorem eval_extend (n m : ℕ) (s l tail : List ℕ) (r : Rule) (h : needed r ≤ l.length) :
    evalRule n 3 m s l r = evalRule n 3 m s (l ++ tail) r := by
  have read (i : ℕ) (hi : i - 1 < l.length) : getRel (l ++ tail) i = getRel l i :=
    List.getD_append _ _ _ _ hi
  cases r <;> simp_all [needed, evalRule]

def template : List Rule :=
  [.prev 28, .prev 39, .prev 50, .E 1 2, .not 2, .and 4 5, .E 1 3, .not 3, .and 7 8, .E 2 1, .not 1, .and 10 11, .E 2 3, .and 13 8, .E 3 1, .and 15 11, .E 3 2, .and 17 5, .lt 3 2, .and 19 6, .ex 2 20, .lt 2 3, .and 22 9, .and 23 21, .ex 3 24, .and 6 25, .ex 2 26, .not 27, .not 28, .lt 1 3, .and 30 14, .ex 3 31, .lt 3 1, .and 33 12, .and 34 32, .ex 1 35, .and 14 36, .ex 3 37, .not 38, .not 39, .lt 2 1, .and 41 16, .ex 1 42, .lt 1 2, .and 44 18, .and 45 43, .ex 2 46, .and 16 47, .ex 1 48, .not 49, .not 50, .and 28 11, .ex 1 52, .not 53, .eq 1 2, .or 55 4, .not 56, .and 40 57, .ex 2 58, .not 59, .and 29 60, .eq 2 3, .or 62 13, .not 63, .and 51 64, .ex 3 65, .not 66, .and 40 67, .eq 3 1, .or 69 15, .not 70, .and 29 71, .ex 1 72, .not 73, .and 51 74, .and 41 68, .ex 2 76, .not 77, .and 61 78, .not 79, .and 29 80, .and 19 75, .ex 3 82, .not 83, .and 68 84, .not 85, .and 40 86, .and 30 61, .ex 1 88, .not 89, .and 75 90, .not 91, .and 51 92, .and 81 87, .and 4 94, .and 81 93, .and 7 96, .and 93 87, .and 17 98, .prev 112, .and 62 100, .ex 2 101, .eq 1 3, .and 103 100, .ex 1 104, .and 102 105, .ex 3 106, .and 97 99, .ex 3 108, .or 109 107, .or 55 110, .and 54 111, .and 95 112, .ex 2 113, .ex 1 114, .not 115, .eq 1 1, .and 116 117]

theorem row_eq (n m : ℕ) (s : List ℕ) (i : ℕ) (r : Rule)
    (split : template = template.take (i - 1) ++ r :: template.drop i)
    (len : (template.take (i - 1)).length = i - 1) (hr : needed r ≤ i - 1) :
    let out := UniformTemplate.round n 3 m template s
    getRel out i = evalRule n 3 m s out r := by
  let l := run n m s (template.take (i - 1)) []
  let v := evalRule n 3 m s l r
  have hl : l.length = i - 1 := by simp [l, run_length, len]
  have expand : UniformTemplate.round n 3 m template s = run n m s (template.drop i) (l ++ [v]) := by
    unfold UniformTemplate.round
    conv_lhs => rw [split, List.foldl_append]
    rfl
  obtain ⟨tail, ht⟩ := run_extends n m s (template.drop i) (l ++ [v])
  dsimp only
  rw [expand, ht, List.append_assoc]
  have he := eval_extend n m s l ([v] ++ tail) r (hl ▸ hr)
  rw [← he]
  unfold getRel
  rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
  rfl

def Holds {n : ℕ} (s : List ℕ) (i : ℕ) (x y z : Fin n) : Prop :=
  (getRel s i).testBit (pack x y z) = true

theorem any_vertex {n : ℕ} (f : ℕ → Bool) :
    (List.range n).any f = true ↔ ∃ v : Fin n, f v = true := by
  simp only [List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨v, h, hv⟩ => ⟨⟨v, h⟩, hv⟩, fun ⟨v, hv⟩ => ⟨_, v.isLt, hv⟩⟩

section
variable {n m : ℕ} {s o : List ℕ} {i j k : ℕ} {x y z : Fin n}

theorem bit_prev (h : getRel o i = evalRule n 3 m s o (.prev j)) :
    Holds o i x y z ↔ Holds s j x y z := by
  unfold Holds; rw [h]; rfl

theorem bit_and (h : getRel o i = evalRule n 3 m s o (.and j k)) :
    Holds o i x y z ↔ Holds o j x y z ∧ Holds o k x y z := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_and, Bool.and_eq_true]

theorem bit_or (h : getRel o i = evalRule n 3 m s o (.or j k)) :
    Holds o i x y z ↔ Holds o j x y z ∨ Holds o k x y z := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_or, Bool.or_eq_true]

theorem bit_not (h : getRel o i = evalRule n 3 m s o (.not j)) :
    Holds o i x y z ↔ ¬ Holds o j x y z := by
  unfold Holds; rw [h]; simp [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, pack_lt]

theorem bit_edge (h : getRel o i = evalRule n 3 m s o (.E 1 2)) :
    Holds o i x y z ↔ adj m x y = true := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_less (h : getRel o i = evalRule n 3 m s o (.lt 2 1)) :
    Holds o i x y z ↔ y < x := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt]

theorem bit_eq12 (h : getRel o i = evalRule n 3 m s o (.eq 1 2)) :
    Holds o i x y z ↔ x = y := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_eq13 (h : getRel o i = evalRule n 3 m s o (.eq 1 3)) :
    Holds o i x y z ↔ x = z := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_eq23 (h : getRel o i = evalRule n 3 m s o (.eq 2 3)) :
    Holds o i x y z ↔ y = z := by
  unfold Holds; rw [h]; simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem bit_ex1 (h : getRel o i = evalRule n 3 m s o (.ex 1 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j v y z := by
  unfold Holds; rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace1]

theorem bit_ex2 (h : getRel o i = evalRule n 3 m s o (.ex 2 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j x v z := by
  unfold Holds; rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace2]

theorem bit_ex3 (h : getRel o i = evalRule n 3 m s o (.ex 3 j)) :
    Holds o i x y z ↔ ∃ v : Fin n, Holds o j x y v := by
  unfold Holds; rw [h]
  simp only [evalRule, testBit_maskOf, decide_eq_true (pack_lt x y z), Bool.true_and, any_vertex, replace3]

end


def Has {n} (m : Nat) (R : Fin n → Prop) (x y : Fin n) := adj m x y=true ∧ ¬R y
def Calm {n} (m : Nat) (R : Fin n → Prop) := ¬∃ x, Low m R x ∧ ¬R x
def Uni {n} (m : Nat) (D : Fin n → Prop) (x : Fin n) := ¬D x ∧
  ¬∃ y, ¬ D y ∧ ¬ (x=y ∨ adj m x y=true)
def Chosen {n} (m : Nat) (D : Fin n → Prop) (x : Fin n) := Uni m D x ∧ ¬∃ y, y<x ∧ Uni m D y
def Active {n} (m : Nat) (D : Fin n → Prop) (x : Fin n) := ¬D x ∧ ¬Chosen m D x
def Res {n} (m : Nat) (D : Fin n → Prop) (x y : Fin n) :=
  adj m x y=true ∧ Active m D x ∧ Active m D y
def Next {n} (m : Nat) (D : Fin n → Prop) (A : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  x=y ∨ (∃z, Res m D x z ∧ Res m D z y) ∨ ∃z, A x z ∧ A z y
def Jump {n} (m : Nat) (R : Fin n → Prop) (A : Fin n → Fin n → Prop) (x y : Fin n) :=
  Calm m R ∧ Next m (Low m R) A x y
def Okay {n} (m : Nat) (D : Fin n → Prop) (A : Fin n → Fin n → Prop) :=
  ¬∃ x y, Res m D x y ∧ A x y

section
variable {n m : Nat} {s : List Nat} {R : Fin n → Prop} {A : Fin n → Fin n → Prop}
theorem S1 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 1 x y z ↔ R x := by
  exact (bit_prev (row_eq n m s 1 (.prev 28) rfl rfl (by decide))).trans (hR x y z).1

theorem S2 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 2 x y z ↔ R y := by
  exact (bit_prev (row_eq n m s 2 (.prev 39) rfl rfl (by decide))).trans (hR x y z).2.1

theorem S3 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 3 x y z ↔ R z := by
  exact (bit_prev (row_eq n m s 3 (.prev 50) rfl rfl (by decide))).trans (hR x y z).2.2

theorem S4 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 4 x y z ↔ adj m x y = true := by
  unfold Holds
  rw [(row_eq n m s 4 (.E 1 2) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S5 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 5 x y z ↔ ¬ (R y) := by
  simp only [bit_not (row_eq n m s 5 (.not 2) rfl rfl (by decide)), S2 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S6 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 6 x y z ↔ Has m R x y := by
  simp only [bit_and (row_eq n m s 6 (.and 4 5) rfl rfl (by decide)), S4 hR hs, S5 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S7 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 7 x y z ↔ adj m x z = true := by
  unfold Holds
  rw [(row_eq n m s 7 (.E 1 3) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S8 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 8 x y z ↔ ¬ (R z) := by
  simp only [bit_not (row_eq n m s 8 (.not 3) rfl rfl (by decide)), S3 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S9 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 9 x y z ↔ Has m R x z := by
  simp only [bit_and (row_eq n m s 9 (.and 7 8) rfl rfl (by decide)), S7 hR hs, S8 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S10 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 10 x y z ↔ adj m y x = true := by
  unfold Holds
  rw [(row_eq n m s 10 (.E 2 1) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S11 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 11 x y z ↔ ¬ (R x) := by
  simp only [bit_not (row_eq n m s 11 (.not 1) rfl rfl (by decide)), S1 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S12 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 12 x y z ↔ Has m R y x := by
  simp only [bit_and (row_eq n m s 12 (.and 10 11) rfl rfl (by decide)), S10 hR hs, S11 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S13 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 13 x y z ↔ adj m y z = true := by
  unfold Holds
  rw [(row_eq n m s 13 (.E 2 3) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S14 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 14 x y z ↔ Has m R y z := by
  simp only [bit_and (row_eq n m s 14 (.and 13 8) rfl rfl (by decide)), S13 hR hs, S8 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S15 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 15 x y z ↔ adj m z x = true := by
  unfold Holds
  rw [(row_eq n m s 15 (.E 3 1) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S16 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 16 x y z ↔ Has m R z x := by
  simp only [bit_and (row_eq n m s 16 (.and 15 11) rfl rfl (by decide)), S15 hR hs, S11 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S17 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 17 x y z ↔ adj m z y = true := by
  unfold Holds
  rw [(row_eq n m s 17 (.E 3 2) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S18 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 18 x y z ↔ Has m R z y := by
  simp only [bit_and (row_eq n m s 18 (.and 17 5) rfl rfl (by decide)), S17 hR hs, S5 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S19 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 19 x y z ↔ z < y := by
  unfold Holds
  rw [(row_eq n m s 19 (.lt 3 2) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S20 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 20 x y z ↔ (z < y) ∧ (Has m R x y) := by
  simp only [bit_and (row_eq n m s 20 (.and 19 6) rfl rfl (by decide)), S19 hR hs, S6 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S21 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 21 x y z ↔ ∃ y : Fin n, ((z < y) ∧ (Has m R x y)) := by
  simp only [bit_ex2 (row_eq n m s 21 (.ex 2 20) rfl rfl (by decide)), S20 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S22 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 22 x y z ↔ y < z := by
  unfold Holds
  rw [(row_eq n m s 22 (.lt 2 3) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S23 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 23 x y z ↔ (y < z) ∧ (Has m R x z) := by
  simp only [bit_and (row_eq n m s 23 (.and 22 9) rfl rfl (by decide)), S22 hR hs, S9 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S24 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 24 x y z ↔ ((y < z) ∧ (Has m R x z)) ∧ (∃ y : Fin n, ((z < y) ∧ (Has m R x y))) := by
  simp only [bit_and (row_eq n m s 24 (.and 23 21) rfl rfl (by decide)), S23 hR hs, S21 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S25 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 25 x y z ↔ ∃ z : Fin n, (((y < z) ∧ (Has m R x z)) ∧ (∃ y : Fin n, ((z < y) ∧ (Has m R x y)))) := by
  simp only [bit_ex3 (row_eq n m s 25 (.ex 3 24) rfl rfl (by decide)), S24 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S26 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 26 x y z ↔ (Has m R x y) ∧ (∃ z : Fin n, (((y < z) ∧ (Has m R x z)) ∧ (∃ y : Fin n, ((z < y) ∧ (Has m R x y))))) := by
  simp only [bit_and (row_eq n m s 26 (.and 6 25) rfl rfl (by decide)), S6 hR hs, S25 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S27 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 27 x y z ↔ ∃ y : Fin n, ((Has m R x y) ∧ (∃ z : Fin n, (((y < z) ∧ (Has m R x z)) ∧ (∃ y : Fin n, ((z < y) ∧ (Has m R x y)))))) := by
  simp only [bit_ex2 (row_eq n m s 27 (.ex 2 26) rfl rfl (by decide)), S26 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S28 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 28 x y z ↔ Low m R x := by
  simp only [bit_not (row_eq n m s 28 (.not 27) rfl rfl (by decide)), S27 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S29 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 29 x y z ↔ ¬ Low m R x := by
  simp only [bit_not (row_eq n m s 29 (.not 28) rfl rfl (by decide)), S28 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S30 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 30 x y z ↔ x < z := by
  unfold Holds
  rw [(row_eq n m s 30 (.lt 1 3) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S31 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 31 x y z ↔ (x < z) ∧ (Has m R y z) := by
  simp only [bit_and (row_eq n m s 31 (.and 30 14) rfl rfl (by decide)), S30 hR hs, S14 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S32 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 32 x y z ↔ ∃ z : Fin n, ((x < z) ∧ (Has m R y z)) := by
  simp only [bit_ex3 (row_eq n m s 32 (.ex 3 31) rfl rfl (by decide)), S31 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S33 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 33 x y z ↔ z < x := by
  unfold Holds
  rw [(row_eq n m s 33 (.lt 3 1) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S34 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 34 x y z ↔ (z < x) ∧ (Has m R y x) := by
  simp only [bit_and (row_eq n m s 34 (.and 33 12) rfl rfl (by decide)), S33 hR hs, S12 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S35 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 35 x y z ↔ ((z < x) ∧ (Has m R y x)) ∧ (∃ z : Fin n, ((x < z) ∧ (Has m R y z))) := by
  simp only [bit_and (row_eq n m s 35 (.and 34 32) rfl rfl (by decide)), S34 hR hs, S32 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S36 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 36 x y z ↔ ∃ x : Fin n, (((z < x) ∧ (Has m R y x)) ∧ (∃ z : Fin n, ((x < z) ∧ (Has m R y z)))) := by
  simp only [bit_ex1 (row_eq n m s 36 (.ex 1 35) rfl rfl (by decide)), S35 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S37 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 37 x y z ↔ (Has m R y z) ∧ (∃ x : Fin n, (((z < x) ∧ (Has m R y x)) ∧ (∃ z : Fin n, ((x < z) ∧ (Has m R y z))))) := by
  simp only [bit_and (row_eq n m s 37 (.and 14 36) rfl rfl (by decide)), S14 hR hs, S36 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S38 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 38 x y z ↔ ∃ z : Fin n, ((Has m R y z) ∧ (∃ x : Fin n, (((z < x) ∧ (Has m R y x)) ∧ (∃ z : Fin n, ((x < z) ∧ (Has m R y z)))))) := by
  simp only [bit_ex3 (row_eq n m s 38 (.ex 3 37) rfl rfl (by decide)), S37 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S39 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 39 x y z ↔ Low m R y := by
  simp only [bit_not (row_eq n m s 39 (.not 38) rfl rfl (by decide)), S38 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S40 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 40 x y z ↔ ¬ Low m R y := by
  simp only [bit_not (row_eq n m s 40 (.not 39) rfl rfl (by decide)), S39 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S41 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 41 x y z ↔ y < x := by
  unfold Holds
  rw [(row_eq n m s 41 (.lt 2 1) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S42 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 42 x y z ↔ (y < x) ∧ (Has m R z x) := by
  simp only [bit_and (row_eq n m s 42 (.and 41 16) rfl rfl (by decide)), S41 hR hs, S16 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S43 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 43 x y z ↔ ∃ x : Fin n, ((y < x) ∧ (Has m R z x)) := by
  simp only [bit_ex1 (row_eq n m s 43 (.ex 1 42) rfl rfl (by decide)), S42 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S44 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 44 x y z ↔ x < y := by
  unfold Holds
  rw [(row_eq n m s 44 (.lt 1 2) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S45 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 45 x y z ↔ (x < y) ∧ (Has m R z y) := by
  simp only [bit_and (row_eq n m s 45 (.and 44 18) rfl rfl (by decide)), S44 hR hs, S18 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S46 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 46 x y z ↔ ((x < y) ∧ (Has m R z y)) ∧ (∃ x : Fin n, ((y < x) ∧ (Has m R z x))) := by
  simp only [bit_and (row_eq n m s 46 (.and 45 43) rfl rfl (by decide)), S45 hR hs, S43 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S47 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 47 x y z ↔ ∃ y : Fin n, (((x < y) ∧ (Has m R z y)) ∧ (∃ x : Fin n, ((y < x) ∧ (Has m R z x)))) := by
  simp only [bit_ex2 (row_eq n m s 47 (.ex 2 46) rfl rfl (by decide)), S46 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S48 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 48 x y z ↔ (Has m R z x) ∧ (∃ y : Fin n, (((x < y) ∧ (Has m R z y)) ∧ (∃ x : Fin n, ((y < x) ∧ (Has m R z x))))) := by
  simp only [bit_and (row_eq n m s 48 (.and 16 47) rfl rfl (by decide)), S16 hR hs, S47 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S49 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 49 x y z ↔ ∃ x : Fin n, ((Has m R z x) ∧ (∃ y : Fin n, (((x < y) ∧ (Has m R z y)) ∧ (∃ x : Fin n, ((y < x) ∧ (Has m R z x)))))) := by
  simp only [bit_ex1 (row_eq n m s 49 (.ex 1 48) rfl rfl (by decide)), S48 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S50 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 50 x y z ↔ Low m R z := by
  simp only [bit_not (row_eq n m s 50 (.not 49) rfl rfl (by decide)), S49 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S51 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 51 x y z ↔ ¬ Low m R z := by
  simp only [bit_not (row_eq n m s 51 (.not 50) rfl rfl (by decide)), S50 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S52 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 52 x y z ↔ (Low m R x) ∧ (¬ (R x)) := by
  simp only [bit_and (row_eq n m s 52 (.and 28 11) rfl rfl (by decide)), S28 hR hs, S11 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S53 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 53 x y z ↔ ∃ x : Fin n, ((Low m R x) ∧ (¬ (R x))) := by
  simp only [bit_ex1 (row_eq n m s 53 (.ex 1 52) rfl rfl (by decide)), S52 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S54 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 54 x y z ↔ Calm m R := by
  simp only [bit_not (row_eq n m s 54 (.not 53) rfl rfl (by decide)), S53 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S55 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 55 x y z ↔ x = y := by
  unfold Holds
  rw [(row_eq n m s 55 (.eq 1 2) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S56 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 56 x y z ↔ (x = y) ∨ (adj m x y = true) := by
  simp only [bit_or (row_eq n m s 56 (.or 55 4) rfl rfl (by decide)), S55 hR hs, S4 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S57 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 57 x y z ↔ ¬ ((x = y) ∨ (adj m x y = true)) := by
  simp only [bit_not (row_eq n m s 57 (.not 56) rfl rfl (by decide)), S56 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S58 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 58 x y z ↔ (¬ Low m R y) ∧ (¬ ((x = y) ∨ (adj m x y = true))) := by
  simp only [bit_and (row_eq n m s 58 (.and 40 57) rfl rfl (by decide)), S40 hR hs, S57 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S59 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 59 x y z ↔ ∃ y : Fin n, ((¬ Low m R y) ∧ (¬ ((x = y) ∨ (adj m x y = true)))) := by
  simp only [bit_ex2 (row_eq n m s 59 (.ex 2 58) rfl rfl (by decide)), S58 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S60 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 60 x y z ↔ ¬ (∃ y : Fin n, ((¬ Low m R y) ∧ (¬ ((x = y) ∨ (adj m x y = true))))) := by
  simp only [bit_not (row_eq n m s 60 (.not 59) rfl rfl (by decide)), S59 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S61 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 61 x y z ↔ Uni m (Low m R) x := by
  simp only [bit_and (row_eq n m s 61 (.and 29 60) rfl rfl (by decide)), S29 hR hs, S60 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S62 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 62 x y z ↔ y = z := by
  unfold Holds
  rw [(row_eq n m s 62 (.eq 2 3) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S63 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 63 x y z ↔ (y = z) ∨ (adj m y z = true) := by
  simp only [bit_or (row_eq n m s 63 (.or 62 13) rfl rfl (by decide)), S62 hR hs, S13 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S64 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 64 x y z ↔ ¬ ((y = z) ∨ (adj m y z = true)) := by
  simp only [bit_not (row_eq n m s 64 (.not 63) rfl rfl (by decide)), S63 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S65 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 65 x y z ↔ (¬ Low m R z) ∧ (¬ ((y = z) ∨ (adj m y z = true))) := by
  simp only [bit_and (row_eq n m s 65 (.and 51 64) rfl rfl (by decide)), S51 hR hs, S64 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S66 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 66 x y z ↔ ∃ z : Fin n, ((¬ Low m R z) ∧ (¬ ((y = z) ∨ (adj m y z = true)))) := by
  simp only [bit_ex3 (row_eq n m s 66 (.ex 3 65) rfl rfl (by decide)), S65 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S67 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 67 x y z ↔ ¬ (∃ z : Fin n, ((¬ Low m R z) ∧ (¬ ((y = z) ∨ (adj m y z = true))))) := by
  simp only [bit_not (row_eq n m s 67 (.not 66) rfl rfl (by decide)), S66 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S68 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 68 x y z ↔ Uni m (Low m R) y := by
  simp only [bit_and (row_eq n m s 68 (.and 40 67) rfl rfl (by decide)), S40 hR hs, S67 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S69 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 69 x y z ↔ z = x := by
  unfold Holds
  rw [(row_eq n m s 69 (.eq 3 1) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S70 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 70 x y z ↔ (z = x) ∨ (adj m z x = true) := by
  simp only [bit_or (row_eq n m s 70 (.or 69 15) rfl rfl (by decide)), S69 hR hs, S15 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S71 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 71 x y z ↔ ¬ ((z = x) ∨ (adj m z x = true)) := by
  simp only [bit_not (row_eq n m s 71 (.not 70) rfl rfl (by decide)), S70 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S72 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 72 x y z ↔ (¬ Low m R x) ∧ (¬ ((z = x) ∨ (adj m z x = true))) := by
  simp only [bit_and (row_eq n m s 72 (.and 29 71) rfl rfl (by decide)), S29 hR hs, S71 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S73 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 73 x y z ↔ ∃ x : Fin n, ((¬ Low m R x) ∧ (¬ ((z = x) ∨ (adj m z x = true)))) := by
  simp only [bit_ex1 (row_eq n m s 73 (.ex 1 72) rfl rfl (by decide)), S72 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S74 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 74 x y z ↔ ¬ (∃ x : Fin n, ((¬ Low m R x) ∧ (¬ ((z = x) ∨ (adj m z x = true))))) := by
  simp only [bit_not (row_eq n m s 74 (.not 73) rfl rfl (by decide)), S73 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S75 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 75 x y z ↔ Uni m (Low m R) z := by
  simp only [bit_and (row_eq n m s 75 (.and 51 74) rfl rfl (by decide)), S51 hR hs, S74 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S76 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 76 x y z ↔ (y < x) ∧ (Uni m (Low m R) y) := by
  simp only [bit_and (row_eq n m s 76 (.and 41 68) rfl rfl (by decide)), S41 hR hs, S68 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S77 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 77 x y z ↔ ∃ y : Fin n, ((y < x) ∧ (Uni m (Low m R) y)) := by
  simp only [bit_ex2 (row_eq n m s 77 (.ex 2 76) rfl rfl (by decide)), S76 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S78 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 78 x y z ↔ ¬ (∃ y : Fin n, ((y < x) ∧ (Uni m (Low m R) y))) := by
  simp only [bit_not (row_eq n m s 78 (.not 77) rfl rfl (by decide)), S77 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S79 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 79 x y z ↔ Chosen m (Low m R) x := by
  simp only [bit_and (row_eq n m s 79 (.and 61 78) rfl rfl (by decide)), S61 hR hs, S78 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S80 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 80 x y z ↔ ¬ (Chosen m (Low m R) x) := by
  simp only [bit_not (row_eq n m s 80 (.not 79) rfl rfl (by decide)), S79 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S81 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 81 x y z ↔ Active m (Low m R) x := by
  simp only [bit_and (row_eq n m s 81 (.and 29 80) rfl rfl (by decide)), S29 hR hs, S80 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S82 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 82 x y z ↔ (z < y) ∧ (Uni m (Low m R) z) := by
  simp only [bit_and (row_eq n m s 82 (.and 19 75) rfl rfl (by decide)), S19 hR hs, S75 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S83 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 83 x y z ↔ ∃ z : Fin n, ((z < y) ∧ (Uni m (Low m R) z)) := by
  simp only [bit_ex3 (row_eq n m s 83 (.ex 3 82) rfl rfl (by decide)), S82 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S84 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 84 x y z ↔ ¬ (∃ z : Fin n, ((z < y) ∧ (Uni m (Low m R) z))) := by
  simp only [bit_not (row_eq n m s 84 (.not 83) rfl rfl (by decide)), S83 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S85 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 85 x y z ↔ Chosen m (Low m R) y := by
  simp only [bit_and (row_eq n m s 85 (.and 68 84) rfl rfl (by decide)), S68 hR hs, S84 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S86 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 86 x y z ↔ ¬ (Chosen m (Low m R) y) := by
  simp only [bit_not (row_eq n m s 86 (.not 85) rfl rfl (by decide)), S85 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S87 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 87 x y z ↔ Active m (Low m R) y := by
  simp only [bit_and (row_eq n m s 87 (.and 40 86) rfl rfl (by decide)), S40 hR hs, S86 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S88 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 88 x y z ↔ (x < z) ∧ (Uni m (Low m R) x) := by
  simp only [bit_and (row_eq n m s 88 (.and 30 61) rfl rfl (by decide)), S30 hR hs, S61 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S89 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 89 x y z ↔ ∃ x : Fin n, ((x < z) ∧ (Uni m (Low m R) x)) := by
  simp only [bit_ex1 (row_eq n m s 89 (.ex 1 88) rfl rfl (by decide)), S88 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S90 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 90 x y z ↔ ¬ (∃ x : Fin n, ((x < z) ∧ (Uni m (Low m R) x))) := by
  simp only [bit_not (row_eq n m s 90 (.not 89) rfl rfl (by decide)), S89 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S91 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 91 x y z ↔ Chosen m (Low m R) z := by
  simp only [bit_and (row_eq n m s 91 (.and 75 90) rfl rfl (by decide)), S75 hR hs, S90 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S92 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 92 x y z ↔ ¬ (Chosen m (Low m R) z) := by
  simp only [bit_not (row_eq n m s 92 (.not 91) rfl rfl (by decide)), S91 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S93 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 93 x y z ↔ Active m (Low m R) z := by
  simp only [bit_and (row_eq n m s 93 (.and 51 92) rfl rfl (by decide)), S51 hR hs, S92 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S94 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 94 x y z ↔ (Active m (Low m R) x) ∧ (Active m (Low m R) y) := by
  simp only [bit_and (row_eq n m s 94 (.and 81 87) rfl rfl (by decide)), S81 hR hs, S87 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S95 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 95 x y z ↔ Res m (Low m R) x y := by
  simp only [bit_and (row_eq n m s 95 (.and 4 94) rfl rfl (by decide)), S4 hR hs, S94 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S96 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 96 x y z ↔ (Active m (Low m R) x) ∧ (Active m (Low m R) z) := by
  simp only [bit_and (row_eq n m s 96 (.and 81 93) rfl rfl (by decide)), S81 hR hs, S93 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S97 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 97 x y z ↔ Res m (Low m R) x z := by
  simp only [bit_and (row_eq n m s 97 (.and 7 96) rfl rfl (by decide)), S7 hR hs, S96 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S98 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 98 x y z ↔ (Active m (Low m R) z) ∧ (Active m (Low m R) y) := by
  simp only [bit_and (row_eq n m s 98 (.and 93 87) rfl rfl (by decide)), S93 hR hs, S87 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S99 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 99 x y z ↔ Res m (Low m R) z y := by
  simp only [bit_and (row_eq n m s 99 (.and 17 98) rfl rfl (by decide)), S17 hR hs, S98 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S100 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 100 x y z ↔ A x y := by
  exact (bit_prev (row_eq n m s 100 (.prev 112) rfl rfl (by decide))).trans (hs x y z)

theorem S101 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 101 x y z ↔ (y = z) ∧ (A x y) := by
  simp only [bit_and (row_eq n m s 101 (.and 62 100) rfl rfl (by decide)), S62 hR hs, S100 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S102 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 102 x y z ↔ A x z := by
  simp only [bit_ex2 (row_eq n m s 102 (.ex 2 101) rfl rfl (by decide)), S101 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S103 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 103 x y z ↔ x = z := by
  unfold Holds
  rw [(row_eq n m s 103 (.eq 1 3) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S104 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 104 x y z ↔ (x = z) ∧ (A x y) := by
  simp only [bit_and (row_eq n m s 104 (.and 103 100) rfl rfl (by decide)), S103 hR hs, S100 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S105 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 105 x y z ↔ A z y := by
  simp only [bit_ex1 (row_eq n m s 105 (.ex 1 104) rfl rfl (by decide)), S104 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S106 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 106 x y z ↔ (A x z) ∧ (A z y) := by
  simp only [bit_and (row_eq n m s 106 (.and 102 105) rfl rfl (by decide)), S102 hR hs, S105 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S107 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 107 x y z ↔ ∃ z : Fin n, ((A x z) ∧ (A z y)) := by
  simp only [bit_ex3 (row_eq n m s 107 (.ex 3 106) rfl rfl (by decide)), S106 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S108 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 108 x y z ↔ (Res m (Low m R) x z) ∧ (Res m (Low m R) z y) := by
  simp only [bit_and (row_eq n m s 108 (.and 97 99) rfl rfl (by decide)), S97 hR hs, S99 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S109 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 109 x y z ↔ ∃ z : Fin n, ((Res m (Low m R) x z) ∧ (Res m (Low m R) z y)) := by
  simp only [bit_ex3 (row_eq n m s 109 (.ex 3 108) rfl rfl (by decide)), S108 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S110 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 110 x y z ↔ (∃ z : Fin n, ((Res m (Low m R) x z) ∧ (Res m (Low m R) z y))) ∨ (∃ z : Fin n, ((A x z) ∧ (A z y))) := by
  simp only [bit_or (row_eq n m s 110 (.or 109 107) rfl rfl (by decide)), S109 hR hs, S107 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S111 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 111 x y z ↔ Next m (Low m R) A x y := by
  simp only [bit_or (row_eq n m s 111 (.or 55 110) rfl rfl (by decide)), S55 hR hs, S110 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S112 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 112 x y z ↔ Jump m R A x y := by
  simp only [bit_and (row_eq n m s 112 (.and 54 111) rfl rfl (by decide)), S54 hR hs, S111 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S113 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 113 x y z ↔ (Res m (Low m R) x y) ∧ (Jump m R A x y) := by
  simp only [bit_and (row_eq n m s 113 (.and 95 112) rfl rfl (by decide)), S95 hR hs, S112 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S114 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 114 x y z ↔ ∃ y : Fin n, ((Res m (Low m R) x y) ∧ (Jump m R A x y)) := by
  simp only [bit_ex2 (row_eq n m s 114 (.ex 2 113) rfl rfl (by decide)), S113 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S115 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 115 x y z ↔ ∃ x : Fin n, (∃ y : Fin n, ((Res m (Low m R) x y) ∧ (Jump m R A x y))) := by
  simp only [bit_ex1 (row_eq n m s 115 (.ex 1 114) rfl rfl (by decide)), S114 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S116 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 116 x y z ↔ Okay m (Low m R) (Jump m R A) := by
  simp only [bit_not (row_eq n m s 116 (.not 115) rfl rfl (by decide)), S115 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

theorem S117 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 117 x y z ↔ x = x := by
  unfold Holds
  rw [(row_eq n m s 117 (.eq 1 1) rfl rfl (by decide))]
  simp [evalRule, testBit_maskOf, pack_lt, Fin.ext_iff]

theorem S118 (hR : ∀ x y z : Fin n, (Holds s 28 x y z ↔ R x) ∧ (Holds s 39 x y z ↔ R y) ∧ (Holds s 50 x y z ↔ R z)) (hs : ∀ x y z : Fin n, Holds s 112 x y z ↔ A x y) {x y z : Fin n} :
    Holds (UniformTemplate.round n 3 m template s) 118 x y z ↔ Okay m (Low m R) (Jump m R A) := by
  simp only [bit_and (row_eq n m s 118 (.and 116 117) rfl rfl (by decide)), S116 hR hs, S117 hR hs]
  all_goals first | rfl | solve | simp only [eq_self,and_true,exists_eq_left,exists_eq_right] | simp [Has,Low,Triple,Calm,Uni,Chosen,Active,Res,Next,Jump,Okay]

end
abbrev tape (n m k : ℕ) := iter n 3 m template k (template.map fun _ => 0)
theorem tape_succ (n m k : ℕ) : tape n m (k+1) = UniformTemplate.round n 3 m template (tape n m k) := by
  have h (s : List ℕ) : iter n 3 m template (k+1) s = UniformTemplate.round n 3 m template (iter n 3 m template k s) := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih => exact ih (UniformTemplate.round n 3 m template s)
  exact h _

theorem packed {n t : ℕ} (hn : 0 < n) (ht : t < n^3) : ∃ x y z : Fin n, pack x y z = t := by
  have h1 : t / n < n*n := (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [pow_succ] using ht)
  have h2 : t / n / n < n := (Nat.div_lt_iff_lt_mul hn).mpr h1
  refine ⟨⟨t%n,Nat.mod_lt _ hn⟩, ⟨t/n%n,Nat.mod_lt _ hn⟩, ⟨t/n/n,h2⟩,?_⟩
  exact (congrArg (fun v : Nat => t%n + n*v) (Nat.mod_add_div (t/n) n)).trans (Nat.mod_add_div t n)

noncomputable def evenSet {n} (m : Nat) (D : Fin n → Prop) (S : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun p => Next m D (fun x y => (x,y)∈S) p.1 p.2)

theorem mem_even {n m} {D : Fin n → Prop} (S : Finset (Fin n × Fin n)) (x y : Fin n) :
    (x,y)∈evenSet m D S ↔ Next m D (fun x y => (x,y)∈S) x y := by classical simp [evenSet]

noncomputable def waves {n} (m : Nat) : Nat → Finset (Fin n × Fin n)
  | 0 => ∅
  | k+1 => by
    classical
    exact if gone (n:=n) m (k+1) = gone (n:=n) m k then evenSet m (·∈gone (n:=n) m (k+1)) (waves (n:=n) m k) else ∅

theorem gone_grow {n} (m k : Nat) : gone (n:=n) m k ⊆ gone (n:=n) m (k+1) := by
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih => exact peel_mono m ih

theorem low_eq {n} (m k : Nat) : Low m (·∈gone (n:=n) m k) = (·∈gone (n:=n) m (k+1)) := by
  funext x
  exact propext (mem_peel _ x).symm

theorem calm_eq {n} (m k : Nat) : Calm m (·∈gone (n:=n) m k) ↔ gone (n:=n) m (k+1)=gone (n:=n) m k := by
  unfold Calm
  rw [low_eq]
  constructor
  · intro h
    apply Finset.Subset.antisymm _ (gone_grow m k)
    intro a ha
    by_contra na
    exact h ⟨a,ha,na⟩
  · intro h
    rw [h]
    simp

theorem jump_eq {n} (m k : Nat) (x y : Fin n) :
    Jump m (·∈gone (n:=n) m k) (fun x y => (x,y) ∈ waves (n:=n) m k) x y ↔ (x,y) ∈ waves (n:=n) m (k+1) := by
  classical
  unfold Jump
  rw [calm_eq,low_eq,waves]
  split <;> rename_i h
  · simp [h,mem_even]
  · simp [h]

theorem representation {n m : Nat} (k : Nat) :
    (∀ x y z : Fin n, (Holds (tape n m k) 28 x y z ↔ x∈gone (n:=n) m k) ∧
      (Holds (tape n m k) 39 x y z ↔ y∈gone (n:=n) m k) ∧ (Holds (tape n m k) 50 x y z ↔ z∈gone (n:=n) m k)) ∧
    (∀ x y z : Fin n,Holds (tape n m k) 112 x y z ↔ (x,y)∈waves (n:=n) m k) := by
  induction k with
  | zero =>
    constructor
    · intro x y z; change (((0:Nat).testBit (pack x y z)=true ↔ _ ) ∧ ((0:Nat).testBit (pack x y z)=true ↔ _) ∧ ((0:Nat).testBit (pack x y z)=true ↔ _))
      simp [gone]
    · intro x y z; change (0:Nat).testBit (pack x y z)=true ↔ _; simp [waves]
  | succ k ih =>
    rw [tape_succ]
    constructor
    · intro x y z
      exact ⟨(S28 ih.1 ih.2).trans (mem_peel _ x).symm,(S39 ih.1 ih.2).trans (mem_peel _ y).symm,(S50 ih.1 ih.2).trans (mem_peel _ z).symm⟩
    · intro x y z; exact (S112 ih.1 ih.2).trans (jump_eq m k x y)

theorem state_low {n m} (k : Nat) (x y z : Fin n) : Holds (tape n m (k+1)) 118 x y z ↔
    Okay m (·∈gone (n:=n) m (k+1)) (fun x y => (x,y)∈waves (n:=n) m (k+1)) := by
  rw [tape_succ,S118 (representation k).1 (representation k).2,low_eq]
  simp only [Okay,jump_eq]

theorem state_high (n m k t : Nat) (ht : n^3≤t) : (getRel (tape n m (k+1)) 118).testBit t = false := by
  rw [tape_succ,row_eq n m _ 118 (.and 116 117) rfl rfl (by decide)]
  change (_ &&& getRel (UniformTemplate.round n 3 m template (tape n m k)) 117).testBit t = false
  rw [Nat.testBit_and,row_eq n m _ 117 (.eq 1 1) rfl rfl (by decide)]
  simp [evalRule,testBit_maskOf,not_lt.mpr ht]

theorem state_out (n m k : Nat) (hn : 0<n) (hk : template.length*n^3=k+1) :
    answer n 3 m template=true ↔ Okay m (·∈gone (n:=n) m (k+1)) (fun x y : Fin n => (x,y)∈waves (n:=n) m (k+1)) := by
  unfold answer
  rw [hk,beq_iff_eq]
  change getRel (tape n m (k+1)) 118 = 2^(n^3)-1 ↔ _
  constructor
  · intro h
    let x : Fin n := ⟨0,hn⟩
    apply (state_low k x x x).mp
    unfold Holds
    simp [h,Nat.testBit_two_pow_sub_one,pack_lt]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t<n^3
    · obtain ⟨x,y,z,rfl⟩ := packed hn ht
      simpa [Holds,pack_lt] using (state_low k x y z).mpr h
    · simpa [ht] using state_high n m k t (by omega)

noncomputable def level {n} (m : Nat) (D : Fin n → Prop) : Nat → Finset (Fin n × Fin n)
  | 0 => ∅
  | k+1 => evenSet m D (level m D k)

theorem constant {n} (m j : Nat) (hj : gone (n:=n) m (j+1)=gone (n:=n) m j) (u : Nat) : gone (n:=n) m (j+u)=gone (n:=n) m j := by
  induction u with
  | zero => rfl
  | succ u ih => exact (congrArg (peel m) ih).trans hj

theorem restart {n} (m : Nat) : ∃ j≤n,
    (gone (n:=n) m (j+1)=gone (n:=n) m j) ∧
    ∀ u, waves (n:=n) m (j+u) = level m (·∈gone (n:=n) m j) u := by
  classical
  have last : gone (n:=n) m (n+1)=gone (n:=n) m n :=
    finset_iterate_stabilizes_from_empty (peel m) (peel_mono m) (gone (n:=n) m) rfl (fun _=>rfl) n (by simp)
  have someFix : ∃ j, gone (n:=n) m (j+1)=gone (n:=n) m j := ⟨n,last⟩
  let j := Nat.find someFix
  have hj : gone (n:=n) m (j+1)=gone (n:=n) m j := Nat.find_spec someFix
  have zero : waves (n:=n) m j=∅ := by
    cases e:j with
    | zero => rfl
    | succ a =>
      have prev : gone (n:=n) m (a+1)≠gone (n:=n) m a := Nat.find_min someFix (show a<j by omega)
      simp only [waves,if_neg prev]
  refine ⟨j,Nat.find_min' someFix last,hj,?_⟩
  intro u
  induction u with
  | zero => exact zero
  | succ u ih =>
    have c1 := constant m j hj u
    have c2 := constant m j hj (u+1)
    change waves (n:=n) m ((j+u)+1)=evenSet m (·∈gone (n:=n) m j) (level m (·∈gone (n:=n) m j) u)
    have c2a : gone (n:=n) m ((j+u)+1)=gone m j := by simpa only [Nat.add_assoc] using c2
    rw [waves,c2a,c1,if_pos rfl,ih]

theorem res_sym {n m} {D : Fin n → Prop} (x y : Fin n) (h : Res m D x y) : Res m D y x :=
  ⟨(sym_edge m y x).trans h.1,h.2.2,h.2.1⟩

theorem level_mem {n m k} {D : Fin n → Prop} (x y : Fin n) : (x,y)∈level m D (k+1) ↔ Next m D (fun x y => (x,y)∈level m D k) x y :=
  mem_even _ x y
theorem level_sym {n m k : ℕ} {D : Fin n → Prop} (x y : Fin n) : (x,y) ∈ level m D k → (y,x) ∈ level m D k := by
  induction k generalizing x y with
  | zero => simp [level]
  | succ k ih =>
    simp only [level_mem,Next]
    rintro (h | ⟨z,l,r⟩ | ⟨z,l,r⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl ⟨z,res_sym _ _ r,res_sym _ _ l⟩)
    · exact Or.inr (Or.inr ⟨z,ih _ _ r,ih _ _ l⟩)

theorem colorsOkay {n m : ℕ} {D : Fin n → Prop} (k : ℕ) (b : Fin n → Bool) (proper : ∀ x y, Res m D x y → b x ≠ b y) :
    Okay m D (fun x y : Fin n => (x,y) ∈ level m D k) := by
  have within (t) (x y : Fin n) : (x,y) ∈ level m D t → b x = b y := by
    induction t generalizing x y with
    | zero => simp [level]
    | succ t ih =>
      rw [level_mem]
      rintro (h | ⟨z,l,r⟩ | ⟨z,l,r⟩)
      · exact congrArg b h
      · have two : ∀ i j k : Bool, i ≠ j → j ≠ k → i = k := by decide
        exact two _ _ _ (proper _ _ l) (proper _ _ r)
      · exact (ih _ _ l).trans (ih _ _ r)
  rintro ⟨x,y,edge,h⟩
  exact proper x y edge (within k x y h)

theorem complete {n m : ℕ} {D : Fin n → Prop} (k : ℕ) (bound : n*n ≤ k)
    (h : Okay m D (fun x y : Fin n => (x,y) ∈ level m D k)) :
    ∃ b : Fin n → Bool, ∀ x y, Res m D x y → b x ≠ b y := by
  classical
  have mem (s : Finset (Fin n × Fin n)) (p : Fin n × Fin n) : p ∈ evenSet m D s ↔
      Next m D (fun x y => (x,y) ∈ s) p.1 p.2 := by simp [evenSet]
  have mon : Monotone (evenSet (n:=n) m D) := by
    intro s t le p hp
    apply (mem t p).mpr
    rcases (mem s p).mp hp with h|h|⟨z,l,r⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨z,le l,le r⟩)
  have fix := finset_iterate_stabilizes_from_empty (evenSet (n:=n) m D) mon (level m D) rfl
    (fun i => rfl) k (by simpa using bound)
  have close (x y : Fin n) (h : Next m D (fun x y => (x,y) ∈ level m D k) x y) : (x,y) ∈ level m D k :=
    fix ▸ (level_mem x y).mpr h
  exact EvenWalks.color_of_no_edge_inside (Res m D) _ res_sym
    (fun x => close x x (Or.inl rfl)) level_sym
    (fun x y z xy yz => close x z (Or.inr (Or.inr ⟨y,xy,yz⟩)))
    (fun x z y xz zy => close x y (Or.inr (Or.inl ⟨z,xz,zy⟩))) h

theorem choose {n m} {D : Fin n → Prop} (a : Fin n) (ha : Uni m D a) : ∃ x, Chosen m D x := by
  classical
  let U := Finset.univ.filter (Uni m D)
  have pos : U.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  let v := U.min' pos
  refine ⟨v,(Finset.mem_filter.mp (U.min'_mem pos)).2,?_⟩
  rintro ⟨w,hlt,hw⟩
  exact (not_lt_of_ge (U.min'_le w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩))) hlt

theorem unico {n m} {D : Fin n → Prop} {x y} (hx : Chosen m D x) (hy : Chosen m D y) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · exact (hy.2 ⟨x,h,hx.1⟩).elim
  · exact h
  · exact (hx.2 ⟨y,h,hy.1⟩).elim

theorem reduced {n m} {D : Fin n → Prop} (a : Fin n) (ha : Chosen m D a) :
    Coloring m (fun v=>¬D v) ↔ ∃ b : Fin n → Bool, ∀ x y, Res m D x y → b x≠b y := by
  classical
  constructor
  · rintro ⟨c,proper⟩
    have pick : ∀ t : Fin 3, ∃ f : Fin 3 → Bool, ∀ x y, x≠t → y≠t → x≠y → f x≠f y := by decide
    obtain ⟨f,sep⟩ := pick (c a)
    have avoid (x : Fin n) (h : Active m D x) : c x≠c a := by
      have ne : a≠x := fun eq => h.2 (eq ▸ ha)
      have edge : adj m a x=true := by
        by_contra bad
        exact ha.1.2 ⟨x,h.1,fun he=>he.elim ne bad⟩
      exact (proper a x ha.1.1 h.1 edge).symm
    exact ⟨fun x=>f (c x),fun x y h=>sep _ _ (avoid x h.2.1) (avoid y h.2.2) (proper x y h.2.1.1 h.2.2.1 h.1)⟩
  · rintro ⟨b,proper⟩
    let code (q : Bool) : Fin 3 := if q then 1 else 0
    have safe : ∀ q, code q ≠ 2 := by decide
    have inj : Function.Injective code := by intro x y; cases x <;> cases y <;> decide
    refine ⟨fun x=>if Chosen m D x then 2 else code (b x),?_⟩
    intro x y aliveX aliveY e
    by_cases hx : Chosen m D x <;> by_cases hy : Chosen m D y
    · obtain rfl := unico hx hy
      simp [adj] at e
    · simpa [hx,hy] using (safe (b y)).symm
    · simpa [hx,hy] using safe (b x)
    · simpa [hx,hy] using inj.ne (proper x y ⟨e,⟨aliveX,hx⟩,aliveY,hy⟩)

end PEqualNP.Outside.L_lib_24619_aux
open PEqualNP.Outside.L_lib_24619_aux PEqualNP.UniformTemplate in
theorem PEqualNP.Outside.L_lib_24619 : ∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 160 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∃ (c : ℕ → Bool) (p : ℕ → ℕ),
      (∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false →
        u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
        PEqualNP.UniformTemplate.adj m v u1 = true → PEqualNP.UniformTemplate.adj m v u2 = true →
        PEqualNP.UniformTemplate.adj m v u3 = true →
        (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False) ∧
      (∀ v : ℕ, v < n → c v = true → ∃ u1 u2 u3 : ℕ, u1 < n ∧ u2 < n ∧ u3 < n ∧
        u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧ c u1 = true ∧ c u2 = true ∧ c u3 = true ∧
        PEqualNP.UniformTemplate.adj m v u1 = true ∧ PEqualNP.UniformTemplate.adj m v u2 = true ∧
        PEqualNP.UniformTemplate.adj m v u3 = true) ∧
      (∃ a : ℕ, a < n ∧ c a = true ∧ ∀ v : ℕ, v < n → c v = true → v ≠ a → PEqualNP.UniformTemplate.adj m a v = true)) →
    PEqualNP.UniformTemplate.answer n 3 m rules = PEqualNP.UniformTemplate.threeCol n m := by
  refine ⟨template,by decide,by decide,?_⟩
  intro n m hn promise
  obtain ⟨c,p,prune,mindeg,a,ha,ca,univ⟩ := promise
  let core := fun v : Fin n=>c v
  let ord := fun v : Fin n=>p v
  have outside : Out m core ord := by
    intro v cv
    rintro ⟨x,⟨ex,hx⟩,y,⟨xy,ey,hy⟩,z,yz,ez,hz⟩
    exact prune v x y z v.isLt x.isLt y.isLt z.isLt cv (Nat.ne_of_lt xy) (Nat.ne_of_lt (lt_trans xy yz)) (Nat.ne_of_lt yz) ex ey ez hx hy hz
  have inside : Inside m core := by
    intro v cv
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz,cx,cy,cz,ex,ey,ez⟩ := mindeg v v.isLt cv
    exact sort3 ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨ex,cx⟩ ⟨ey,cy⟩ ⟨ez,cz⟩
      (fun h=>xy (congrArg Fin.val h)) (fun h=>xz (congrArg Fin.val h)) (fun h=>yz (congrArg Fin.val h))
  obtain ⟨j,hj,fix,replay⟩ := restart (n:=n) m
  have idcore := recover outside inside j fix
  obtain ⟨v,selected⟩ : ∃ v : Fin n, Chosen m (·∈gone m j) v := by
    apply choose ⟨a,ha⟩
    refine ⟨(idcore ⟨a,ha⟩).mpr ca,?_⟩
    rintro ⟨v,live,absent⟩
    by_cases eq : a=v.val
    · exact absent (Or.inl (Fin.ext eq))
    · exact absent (Or.inr (univ v v.isLt ((idcore v).mp live) (Ne.symm eq)))
  have sq : n*n≤n^3 := by simpa [pow_succ] using Nat.le_mul_of_pos_right (n*n) hn
  have lin : n≤n*n := Nat.le_mul_of_pos_left n hn
  have length : template.length=118 := by decide
  let K := template.length*n^3
  have room : j+n*n≤K := by dsimp [K]; rw [length]; omega
  have kp : 0<K := Nat.mul_pos (by decide) (Nat.pow_pos hn)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
  let u := K-j
  have hsplit : k+1=j+u := by dsimp [u]; omega
  have bound : n*n≤u := by dsimp [u]; omega
  apply Bool.eq_iff_iff.mpr
  rw [state_out n m k hn hk,hsplit,constant m j fix u,replay u]
  constructor
  · intro ok
    obtain ⟨f,proper⟩ := (reduced v selected).mpr (complete u bound ok)
    have base : Coloring m (fun x=>core x=true) :=
      ⟨f,fun x y hx hy => proper x y ((idcore x).mpr hx) ((idcore y).mpr hy)⟩
    obtain ⟨g,valid⟩ := extend_color outside base
    exact writeColors n m g (fun x y => valid x y trivial trivial)
  · intro colors
    obtain ⟨g,valid⟩ := readColors n m colors
    have base : Coloring m (fun x:Fin n=> x∉gone m j) := ⟨g,fun x y _ _ => valid x y⟩
    obtain ⟨b,proper⟩ := (reduced v selected).mp base
    exact colorsOkay u b proper
