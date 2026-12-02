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

end PEqualNP.Outside.L_meta_9743.RowSpine
