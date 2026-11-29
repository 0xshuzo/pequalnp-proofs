import PEqualNP.Defs
namespace JointRefund9838
abbrev W (X : Type) := X → Bool
def one {X} (u : Bool → Bool) (a : W X) : W X := fun x => u (a x)
def two {X} (f : Bool → Bool → Bool) (a b : W X) : W X := fun x => f (a x) (b x)
inductive Run {X} (src : List (W X)) : Nat → List (W X) → Prop
  | start : Run src 0 src
  | unary {k ws} (h : Run src k ws) (a : W X) (ha : a∈ws) (u : Bool → Bool) :
      Run src k (one u a :: ws)
  | binary {k ws} (h : Run src k ws) (a b : W X) (ha : a∈ws) (hb : b∈ws)
      (f : Bool → Bool → Bool) : Run src (k+1) (two f a b :: ws)
def pin {X Y} (e : Y → X) (w : W X) : W Y := fun y => w (e y)
def Fixed {X Y} (e : Y → X) (w : W X) : Prop := ∃ b, ∀ y, w (e y) = b
def Clean {X Y} (e : Y → X) (r s : X) (ws : List (W X)) : Prop :=
  ∀ w∈ws, w r ≠ w s → Fixed e w
theorem mapped {X Y} (e : Y → X) {a : W X} {ws : List (W X)} (h : a∈ws) :
    pin e a ∈ ws.map (pin e) := List.mem_map.mpr ⟨a,h,rfl⟩
theorem restrictRun {X Y} (e : Y → X) {src k ws} (p : @Run X src k ws) :
    Run (src.map (pin e)) k (ws.map (pin e)) := by
  induction p with
  | start => exact Run.start
  | unary _ a ha u ih => exact ih.unary (pin e a) (mapped e ha) u
  | binary _ a b ha hb f ih => exact ih.binary (pin e a) (pin e b) (mapped e ha) (mapped e hb) f

theorem stepDown {X Y} (e : Y → X) (r s : X) {src k ws} (p : @Run X src k ws)
    (inputs : Clean e r s src) :
    (∃ t, t<k ∧ Run (src.map (pin e)) t (ws.map (pin e))) ∨ Clean e r s ws := by
  induction p with
  | start => exact Or.inr inputs
  | @unary k ws prev a ha u ih =>
    rcases ih with ⟨t,lt,short⟩ | same
    · exact Or.inl ⟨t,lt,short.unary (pin e a) (mapped e ha) u⟩
    · right
      intro w hw diff
      rcases List.mem_cons.mp hw with eq | old
      · subst w
        have d : a r ≠ a s := fun eq => diff (congrArg u eq)
        obtain ⟨v,hv⟩ := same a ha d
        exact ⟨u v,fun y => congrArg u (hv y)⟩
      · exact same w old diff
  | @binary k ws prev a b ha hb f ih =>
    rcases ih with ⟨t,lt,short⟩ | same
    · exact Or.inl ⟨t+1,by omega,short.binary (pin e a) (pin e b) (mapped e ha) (mapped e hb) f⟩
    · have old := restrictRun e prev
      by_cases da : a r = a s
      · by_cases db : b r = b s
        · right
          intro w hw diff
          rcases List.mem_cons.mp hw with eq | back
          · subst w
            exact (diff (congrArg₂ f da db)).elim
          · exact same w back diff
        · obtain ⟨v,fixed⟩ := same b hb db
          left; refine ⟨k,by omega,?_⟩
          have eq : pin e (two f a b) = one (fun z => f z v) (pin e a) := by
            funext y; simp [pin,two,one,fixed y]
          change Run _ k (pin e (two f a b) :: ws.map (pin e))
          rw [eq]
          exact old.unary _ (mapped e ha) _
      · obtain ⟨v,fixed⟩ := same a ha da
        left; refine ⟨k,by omega,?_⟩
        have eq : pin e (two f a b) = one (f v) (pin e b) := by
          funext y; simp [pin,two,one,fixed y]
        change Run _ k (pin e (two f a b) :: ws.map (pin e))
        rw [eq]
        exact old.unary _ (mapped e hb) _
theorem multi {X Y} (e : Y → X) (r s : X) {src k ws} (p : @Run X src k ws)
    (inputs : Clean e r s src) {c : W X} (port : c ∈ ws) (sep : c r ≠ c s)
    (survive : ∃ i j, c (e i) ≠ c (e j)) :
    ∃ t, t<k ∧ Run (src.map (pin e)) t (ws.map (pin e)) := by
  rcases stepDown e r s p inputs with answer | allFixed
  · exact answer
  · obtain ⟨b,hb⟩ := allFixed c port sep
    obtain ⟨i,j,diff⟩ := survive
    exact (diff ((hb i).trans (hb j).symm)).elim
end JointRefund9838
