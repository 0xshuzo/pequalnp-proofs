import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.RowSpine

abbrev V := Fin 21
inductive F where
  | row (i : V)
  | col (j : V)
  | node (isAnd : Bool) (x y : F)
deriving DecidableEq

def comb (b : Bool) (p q : Prop) : Prop := if b then p ∧ q else p ∨ q

def ev : F → (V → Prop) → (V → Prop) → Prop
  | .row i, u, _ => u i
  | .col j, _, v => v j
  | .node b x y, u, v => comb b (ev x u v) (ev y u v)

def rows : F → List V
  | .row i => [i]
  | .col _ => []
  | .node _ x y => rows x ++ rows y

def zero : V → Prop := fun _ => False
def allOn : V → Prop := fun _ => True
def atRow (r : V) : V → Prop := fun i => i=r

theorem agree (t : F) (u w v : V → Prop) (h : ∀ i ∈ rows t, u i ↔ w i) :
    ev t u v ↔ ev t w v := by
  induction t with
  | row i => exact h i (by simp [rows])
  | col => rfl
  | node b x y ix iy =>
    change comb b _ _ ↔ comb b _ _
    rw [ix (fun i hi => h i (List.mem_append_left _ hi)),
      iy (fun i hi => h i (List.mem_append_right _ hi))]

theorem off (t : F) (r : V) (v : V → Prop) (notMem : r ∉ rows t) :
    ev t (atRow r) v ↔ ev t zero v := by
  apply agree
  intro i hi
  change i=r ↔ False
  exact iff_false_intro (fun e => notMem (e ▸ hi))

def live (t : F) := ∀ r ∈ rows t, ¬ev t zero allOn ∧ ev t (atRow r) allOn

def clean : F → Prop
  | .node b x y => clean x ∧ clean y ∧ (b=true → rows x=[] ∨ rows y=[])
  | _ => True

private theorem leftLive (b : Bool) {p q z : Prop} (lo : ¬comb b p z)
    (hi : comb b q z) : ¬p ∧ q := by
  cases b <;> simp [comb] at * <;> tauto

private theorem rightLive (b : Bool) {p q z : Prop} (lo : ¬comb b z p)
    (hi : comb b z q) : ¬p ∧ q := by
  cases b <;> simp [comb] at * <;> tauto

theorem spine (t : F) (once : (rows t).Nodup) (hl : live t) : clean t := by
  induction t with
  | row => trivial
  | col => trivial
  | node b x y ix iy =>
    change (rows x ++ rows y).Nodup at once
    obtain ⟨ox,oy,d⟩ := List.nodup_append.mp once
    have dis : ∀ z ∈ rows x, z ∉ rows y := fun z hz hy => d z hz z hy rfl
    have lx : live x := by
      intro r hr
      obtain ⟨lo,hi⟩ := hl r (List.mem_append_left _ hr)
      change ¬comb b _ _ at lo
      change comb b _ _ at hi
      rw [off y r allOn (dis r hr)] at hi
      exact leftLive b lo hi
    have ly : live y := by
      intro r hr
      obtain ⟨lo,hi⟩ := hl r (List.mem_append_right _ hr)
      change ¬comb b _ _ at lo
      change comb b _ _ at hi
      rw [off x r allOn (fun hx => dis r hx hr)] at hi
      exact rightLive b lo hi
    refine ⟨ix ox lx, iy oy ly,?_⟩
    rintro rfl
    by_cases h : rows x = []
    · exact Or.inl h
    · right
      by_contra hy
      obtain ⟨r,rr⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨s,ss⟩ := List.exists_mem_of_ne_nil _ hy
      have on := (hl r (List.mem_append_left _ rr)).2
      change ev x (atRow r) allOn ∧ ev y (atRow r) allOn at on
      exact (ly s ss).1 ((off y r allOn (dis r rr)).mp on.2)

def guards (r : V) : F → List F
  | .node b x y =>
    if r ∈ rows x then (if b then [y] else []) ++ guards r x
    else (if b then [x] else []) ++ guards r y
  | _ => []

theorem coefficient (t : F) (r : V) (v : V → Prop)
    (once : (rows t).Nodup) (mem : r ∈ rows t) :
    ev t (atRow r) v ↔ ev t zero v ∨ ∀ g ∈ guards r t, ev g zero v := by
  induction t with
  | row i =>
    have h : r=i := by simpa [rows] using mem
    subst i
    simp [ev,guards,atRow]
  | col i => simp [rows] at mem
  | node b x y ix iy =>
    change (rows x ++ rows y).Nodup at once
    obtain ⟨ox,oy,d⟩ := List.nodup_append.mp once
    change r ∈ rows x ++ rows y at mem
    by_cases hx : r ∈ rows x
    · have hy : r ∉ rows y := fun h => d r hx r h rfl
      cases b <;> simp [ev,guards,comb,hx,off y r v hy,ix ox hx] <;> tauto
    · have hy := (List.mem_append.mp mem).resolve_left hx
      cases b <;> simp [ev,guards,comb,hx,off x r v hx,iy oy hy] <;> tauto

def cols : F → List V
  | .row _ => []
  | .col j => [j]
  | .node _ x y => cols x ++ cols y

def bank : F → List F
  | .row _ => []
  | .col j => [.col j]
  | .node b x y =>
    if rows x = [] ∧ rows y = [] then [.node b x y] else bank x ++ bank y

theorem pureBank (t : F) (h : rows t = []) : t ∈ bank t := by
  cases t with
  | row => simp [rows] at h
  | col => simp [bank]
  | node b x y =>
    have h' : rows x = [] ∧ rows y = [] := by simpa [rows] using h
    simp [bank,h']

theorem guards_mem (t : F) (r : V) (hr : r ∈ rows t) (h : clean t) :
    ∀ g ∈ guards r t, g ∈ bank t := by
  induction t with
  | row => simp [guards]
  | col => simp [guards]
  | node b x y ix iy =>
    obtain ⟨lx,ly,struct⟩ := h
    have nonempty : ¬(rows x=[] ∧ rows y=[]) := by
      rintro ⟨he,hf⟩
      simp [rows,he,hf] at hr
    simp only [bank,if_neg nonempty]
    by_cases rx : r ∈ rows x
    · simp only [guards,if_pos rx]
      intro g hg
      rcases List.mem_append.mp hg with head|tail
      · cases b with
        | false => simp at head
        | true =>
          have ey : rows y=[] := (struct rfl).resolve_left (fun e => by simp [e] at rx)
          have gy : g=y := by simpa using head
          exact List.mem_append_right _ (gy ▸ pureBank y ey)
      · exact List.mem_append_left _ (ix rx lx g tail)
    · have ry : r ∈ rows y := (List.mem_append.mp hr).resolve_left rx
      simp only [guards,if_neg rx]
      intro g hg
      rcases List.mem_append.mp hg with head|tail
      · cases b with
        | false => simp at head
        | true =>
          have ex : rows x=[] := (struct rfl).resolve_right (fun e => by simp [e] at ry)
          have gx : g=x := by simpa using head
          exact List.mem_append_left _ (gx ▸ pureBank x ex)
      · exact List.mem_append_right _ (iy ry ly g tail)

theorem bankCost (t : F) : ((bank t).map fun g => (cols g).length).sum = (cols t).length := by
  induction t with
  | row => rfl
  | col => rfl
  | node b x y ix iy =>
    rw [bank]
    split_ifs <;> simp [cols, List.map_append, List.sum_append, ix,iy]

theorem colMono (t : F) (a b : V → Prop) (sub : ∀ j, a j → b j) :
    ev t zero a → ev t zero b := by
  induction t with
  | row => exact id
  | col i => exact sub i
  | node flag x y ix iy =>
    cases flag <;> simp [ev,comb] at * <;> tauto

theorem colSupport (t : F) (v w : V → Prop) (eq : ∀ j ∈ cols t, v j ↔ w j) :
    ev t zero v ↔ ev t zero w := by
  induction t with
  | row => rfl
  | col j => exact eq j (by simp [cols])
  | node b x y ix iy =>
    change comb b _ _ ↔ comb b _ _
    rw [ix (fun j hj => eq j (List.mem_append_left _ hj)),
      iy (fun j hj => eq j (List.mem_append_right _ hj))]

def represents (t : F) (N : V → Finset V) := ∀ u v : V → Prop,
  ev t u v ↔ ∃ r, u r ∧ ∃ c ∈ N r, v c

theorem sameGuard (t : F) (N : V → Finset V) (rep : represents t N)
    (once : (rows t).Nodup) (cls : clean t) (r : V) (hr : r ∈ rows t) :
    ∃ g ∈ bank t, (∀ j, ev g zero (atRow j) ↔ j ∈ N r) ∧
      ∀ j ∈ N r, j ∈ cols g := by
  classical
  have neg (k : V → Prop) : ¬ev t zero k := by
    intro ht
    obtain ⟨i,hi,_⟩ := (rep _ _).mp ht
    exact hi
  have coef (v : V → Prop) :
      (∀ g ∈ guards r t, ev g zero v) ↔ ∃ j ∈ N r, v j := by
    have h := rep (atRow r) v
    rw [coefficient t r v once hr,or_iff_right (neg v)] at h
    constructor
    · intro hh
      obtain ⟨i,hi,j,hj,vj⟩ := h.mp hh
      change i=r at hi
      subst i
      exact ⟨j,hj,vj⟩
    · intro hh
      exact h.mpr ⟨r,rfl,hh⟩
  let outside : V → Prop := fun j => j ∉ N r
  have bad : ¬∀ g ∈ guards r t, ev g zero outside := by
    intro hg
    obtain ⟨j,hj,hno⟩ := (coef outside).mp hg
    exact hno hj
  push_neg at bad
  obtain ⟨g,gg,fail⟩ := bad
  have inside (j : V) (hj : j ∈ N r) : ev g zero (atRow j) :=
    (coef (atRow j)).mpr ⟨j,hj,rfl⟩ g gg
  refine ⟨g, guards_mem t r hr cls g gg,?_,?_⟩
  · intro j
    refine ⟨?_,inside j⟩
    intro hj
    by_contra hn
    apply fail
    exact colMono g _ _ (fun k (h : k=j) => h ▸ hn) hj
  · intro j hj
    by_contra miss
    apply fail
    have hz : ev g zero zero := (colSupport g (atRow j) zero (by
      intro c hc
      exact iff_false_intro (fun (e : c=j) => miss (e ▸ hc)))).mp (inside j hj)
    exact colMono g _ _ (fun _ z => z.elim) hz

theorem priceList {α : Type*} [DecidableEq α] (c : α → Nat) (s : List α)
    (A : Finset α) (h : ∀ i ∈ A, i ∈ s) : (∑ i ∈ A, c i) ≤ (s.map c).sum := by
  induction s generalizing A with
  | nil =>
    have e : A=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun z hz => by simpa using h z hz)
    simp [e]
  | cons x s ih =>
    have t : ∀ i ∈ A.erase x, i ∈ s := by
      intro i hi
      have ⟨ne,mem⟩ := Finset.mem_erase.mp hi
      exact (List.mem_cons.mp (h i mem)).resolve_left ne
    have e := ih (A.erase x) t
    by_cases hx : x∈A
    · have eq := Finset.sum_erase_add A c hx
      simp only [List.map_cons,List.sum_cons]
      omega
    · rw [Finset.erase_eq_of_notMem hx] at e
      simp only [List.map_cons,List.sum_cons]
      omega

def internal : F → Nat
  | .row _ | .col _ => 0
  | .node _ x y => internal x + internal y + 1

theorem nodeCount (t : F) : (rows t).length + (cols t).length = internal t+1 := by
  induction t with
  | row => rfl
  | col => rfl
  | node b x y ix iy => simp only [rows,cols,internal,List.length_append]; omega

theorem cardinalBound (t : F) (N : V → Finset V) (inj : Function.Injective N)
    (rep : represents t N) (once : (rows t).Nodup) (nonempty : ∀ r, (N r).Nonempty) :
    21 + (∑ r : V, (N r).card) ≤ internal t+1 := by
  classical
  have neg : ¬ev t zero allOn := by
    intro ht
    obtain ⟨i,hi,_⟩ := (rep _ _).mp ht
    exact hi
  have each (r : V) : ev t (atRow r) allOn := by
    obtain ⟨j,hj⟩ := nonempty r
    exact (rep _ _).mpr ⟨r,rfl,j,hj,True.intro⟩
  have rt (r : V) : r ∈ rows t := by
    by_contra miss
    exact neg ((off t r allOn miss).mp (each r))
  have cv := spine t once (fun r _ => ⟨neg,each r⟩)
  choose g gb sg cg using fun r => sameGuard t N rep once cv r (rt r)
  have gi : Function.Injective g := by
    intro r s e
    apply inj
    ext j
    rw [← sg r j,← sg s j,e]
  let price (z : F) := (cols z).length
  have cost (r : V) : (N r).card ≤ price (g r) :=
    (Finset.card_le_card (show N r ⊆ (cols (g r)).toFinset from
      fun j hj => List.mem_toFinset.mpr (cg r j hj))).trans (List.toFinset_card_le _)
  have colprice : (∑ r : V, (N r).card) ≤ (cols t).length := by
    calc
      _ ≤ ∑ r : V, price (g r) := Finset.sum_le_sum (fun r _ => cost r)
      _ = ∑ z ∈ Finset.univ.image g, price z :=
        (Finset.sum_image (fun _ _ _ _ h => gi h)).symm
      _ ≤ ((bank t).map price).sum := priceList price _ _ (by
        intro z hz
        obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hz
        exact gb r)
      _ = _ := bankCost t
  have allsub : Finset.univ ⊆ (rows t).toFinset := fun i _ => List.mem_toFinset.mpr (rt i)
  have rp := (Finset.card_le_card allsub).trans (List.toFinset_card_le _)
  have rows21 : 21 ≤ (rows t).length := by simpa using rp
  have total := nodeCount t
  omega

def neighbors (r : V) : Finset V := Finset.univ.filter fun c =>
  (([1179808, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480] : List Nat).getD r.val 0).testBit c.val

theorem actualInj : Function.Injective neighbors := by
  change ∀ a b : V, neighbors a=neighbors b → a=b
  decide +kernel

theorem actualNonempty : ∀ r, (neighbors r).Nonempty := by decide +kernel

theorem actualSum : (∑ r : V, (neighbors r).card) = 104 := by decide +kernel

theorem actualFormula (t : F) (rep : represents t neighbors)
    (once : (rows t).Nodup) : 124 ≤ internal t := by
  have h := cardinalBound t neighbors actualInj rep once actualNonempty
  rw [actualSum] at h
  omega

end PEqualNP.Outside.L_meta_9743.RowSpine
