import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_42698
open PEqualNP.CircuitLowerBounds

private def run (gs : List Gate) (w : List Bool) := gs.foldl
  (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) w

private def tick (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def code : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, w =>
    let a := tick w g
    match g.op with
    | .not => (g.op.eval (g.inputs.map fun i => w.getD i false)) :: code gs a
    | _ => code gs a

private def mark (g : Gate) : Bool := match g.op with | .not => true | _ => false

private theorem code_len (gs : List Gate) (w : List Bool) :
    (code gs w).length = (gs.filter mark).length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.op <;> simp [code,h,mark,List.filter_cons,ih]

private def ordered (x y : List Bool) :=
  x.length=y.length ∧ ∀ i, x.getD i false=true → y.getD i false=true

private theorem extend_order {x y : List Bool} (w : ordered x y) {a b : Bool}
    (ab : a=true → b=true) : ordered (x++[a]) (y++[b]) := by
  refine ⟨by simp [w.1],?_⟩
  intro i
  by_cases before : i < x.length
  · rw [List.getD_append _ _ _ _ before,List.getD_append _ _ _ _ (w.1 ▸ before)]
    exact w.2 i
  · rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by rw [←w.1]; omega),←w.1]
    cases i-x.length <;> simpa using ab <;> simp

private theorem output_order {gs : List Gate}
    (ops : ∀ g∈gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {x y : List Bool} (w : ordered x y) (same : code gs x=code gs y) :
    ordered (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact w
  | cons g gs ih =>
    have rest (a) (ha : a∈gs) := ops a (List.mem_cons_of_mem _ ha)
    change ordered (run gs (tick x g)) (run gs (tick y g))
    have casesG := ops g (List.mem_cons_self ..)
    rcases casesG with h|h|h
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.all_eq_true,List.mem_map,forall_exists_index,and_imp]
      intro all z i hi ei
      subst z
      exact w.2 i (all _ _ hi rfl)
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.any_eq_true,List.mem_map]
      rintro ⟨z,⟨i,hi,rfl⟩,yes⟩
      exact ⟨_,⟨i,hi,rfl⟩,w.2 i yes⟩
    · simp only [code,h,List.cons.injEq] at same
      apply ih rest (extend_order w ?_) same.2
      rw [h]
      exact fun e => same.1.symm.trans e

private theorem input_order {n : Nat} {x y : Fin n → Bool} (xy : ∀ i, x i=true → y i=true) :
    ordered (List.ofFn x ++ [false,true]) (List.ofFn y ++ [false,true]) := by
  refine ⟨by simp,?_⟩
  intro i
  by_cases h : i<n
  · rw [List.getD_append _ _ _ _ (by simpa),List.getD_append _ _ _ _ (by simpa)]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h] using xy ⟨i,h⟩
  · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h),
        List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp

private def inp (x : Fin 256) := (List.ofFn (fun j : Fin 8 => x.val.testBit j.val)) ++ [false,true]
private def covers (x : Fin 256) : Prop :=
  ∀ i j : Fin 8, i < j → (134067336 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true →
  x.val.testBit i.val = true ∨ x.val.testBit j.val = true

def traceLe42698 : List Bool → List Bool → Prop
  | [], [] => True
  | a::as, b::bs => (a=true → b=true) ∧ traceLe42698 as bs
  | _, _ => False
theorem traceRefl42698 (t : List Bool) : traceLe42698 t t := by
  induction t with
  | nil => trivial
  | cons a ts ih => exact ⟨id,ih⟩
private theorem output_trace42698 {gs : List Gate}
    (ops : ∀ g∈gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {x y : List Bool} (w : ordered x y) (same : traceLe42698 (code gs x) (code gs y)) :
    ordered (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact w
  | cons g gs ih =>
    have rest (a) (ha : a∈gs) := ops a (List.mem_cons_of_mem _ ha)
    change ordered (run gs (tick x g)) (run gs (tick y g))
    have casesG := ops g (List.mem_cons_self ..)
    rcases casesG with h|h|h
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.all_eq_true,List.mem_map,forall_exists_index,and_imp]
      intro all z i hi ei
      subst z
      exact w.2 i (all _ _ hi rfl)
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.any_eq_true,List.mem_map]
      rintro ⟨z,⟨i,hi,rfl⟩,yes⟩
      exact ⟨_,⟨i,hi,rfl⟩,w.2 i yes⟩
    · simp only [code,h,traceLe42698] at same
      apply ih rest (extend_order w ?_) same.2
      rw [h]
      exact same.1


def ltInputs42698 (x y : Fin 256) := ∀ i : Fin 8, x.val.testBit i.val=true → y.val.testBit i.val=true
def left42698 (x : Fin 256) := xor (x.val.testBit 0) (x.val.testBit 5)
def right42698 (x : Fin 256) := xor (x.val.testBit 5) (x.val.testBit 3)
def desc42698 (x y : Fin 256) := covers x ∧ covers y ∧ ltInputs42698 x y ∧
    ((left42698 x=true ∧ left42698 y=false) ∨ (right42698 x=true ∧ right42698 y=false))
theorem allInverters42698 {C : Circuit} (fan : PEqualNP.MetaComplexity.FanInTwo C)
    {p q : Nat} (good : ∀ x : Fin 256, covers x →
      (C.wires (inp x)).getD p false=left42698 x ∧ (C.wires (inp x)).getD q false=right42698 x)
    {x y : Fin 256} (h : desc42698 x y) : ¬ traceLe42698 (code C.gates (inp x)) (code C.gates (inp y)) := by
  rintro orderedCode
  obtain ⟨cx,cy,ord,drop⟩ := h
  have mono := output_trace42698 (gs:=C.gates) (fun g hg=>(fan g hg).1)
    (input_order (x:=fun i : Fin 8=>x.val.testBit i.val) (y:=fun i : Fin 8=>y.val.testBit i.val) ord) orderedCode
  change ordered (C.wires (inp x)) (C.wires (inp y)) at mono
  obtain ⟨px,qx⟩ := good x cx
  obtain ⟨py,qy⟩ := good y cy
  rcases drop with ⟨u,v⟩ | ⟨u,v⟩
  · exact Bool.noConfusion ((py.trans v).symm.trans (mono.2 p (px.trans u)))
  · exact Bool.noConfusion ((qy.trans v).symm.trans (mono.2 q (qx.trans u)))
def upRead42698 (tr : Fin 256 → List Bool) (f : Fin 256 → Bool) (y : Fin 256) (codes : List Bool) : Prop :=
  ∃ x, covers x ∧ f x=true ∧ ltInputs42698 x y ∧ traceLe42698 (tr x) codes
theorem traceCondition42698 (tr : Fin 256 → List Bool) :
    (∀ x y, desc42698 x y → ¬ traceLe42698 (tr x) (tr y)) ↔
    ∀ y, covers y →
    (upRead42698 tr left42698 y (tr y) ↔ left42698 y=true) ∧
    (upRead42698 tr right42698 y (tr y) ↔ right42698 y=true) := by
  constructor
  · intro sep y cy
    have calcRead (f : Fin 256 → Bool) (which : f=left42698 ∨ f=right42698) :
        upRead42698 tr f y (tr y) ↔ f y=true := by
      constructor
      · rintro ⟨x,cx,fx,ord,mono⟩
        cases fy : f y with
        | true => rfl
        | false =>
          exfalso
          apply sep x y _ mono
          refine ⟨cx,cy,ord,?_⟩
          rcases which with rfl | rfl
          · exact Or.inl ⟨fx,fy⟩
          · exact Or.inr ⟨fx,fy⟩
      · intro fy
        exact ⟨y,cy,fy,fun _=>id,traceRefl42698 _⟩
    exact ⟨calcRead _ (Or.inl rfl),calcRead _ (Or.inr rfl)⟩
  · intro read x y dh mono
    obtain ⟨cx,cy,ord,drop⟩ := dh
    obtain ⟨p,q⟩ := read y cy
    rcases drop with ⟨u,v⟩ | ⟨u,v⟩
    · exact Bool.noConfusion (v.symm.trans (p.mp ⟨x,cx,u,ord,mono⟩))
    · exact Bool.noConfusion (v.symm.trans (q.mp ⟨x,cx,u,ord,mono⟩))
def coverRows42698 : Finset (Fin 256) := {63, 127, 187, 191, 207, 221, 223, 227, 231, 234, 235, 238, 239, 241, 243, 245, 247, 248, 249, 250, 251, 252, 253, 254, 255}
def descendingRows42698 : Finset (Fin 256 × Fin 256) := {(207,239), (207,255), (221,253), (221,255), (223,255), (227,235), (227,239), (227,251), (227,255), (231,239), (231,255), (234,235), (234,239), (234,251), (234,255), (238,239), (238,255), (241,249), (241,251), (241,253), (241,255), (243,251), (243,255), (245,253), (245,255), (247,255), (248,249), (248,251), (248,253), (248,255), (250,251), (250,255), (252,253), (252,255), (254,255)}
set_option maxHeartbeats 0 in
theorem listedCovers42698 : ∀ x : Fin 256, covers x ↔ x ∈ coverRows42698 := by
  unfold covers coverRows42698
  decide +kernel
theorem thirtyFive42698 : descendingRows42698.card = 35 := by decide +kernel
set_option maxHeartbeats 0 in
theorem listedTransitions42698 (x y : Fin 256) : desc42698 x y ↔ (x,y) ∈ descendingRows42698 := by
  have lib : ∀ a ∈ coverRows42698, ∀ b ∈ coverRows42698,
      (ltInputs42698 a b ∧ ((left42698 a=true ∧ left42698 b=false) ∨ (right42698 a=true ∧ right42698 b=false))) ↔
      (a,b) ∈ descendingRows42698 := by
    unfold coverRows42698 ltInputs42698 left42698 right42698 descendingRows42698
    decide +kernel
  have valid : ∀ e ∈ descendingRows42698, e.1 ∈ coverRows42698 ∧ e.2 ∈ coverRows42698 := by
    intro e he
    simp only [descendingRows42698, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  constructor
  · rintro ⟨cx,cy,ord,v⟩
    exact (lib x ((listedCovers42698 x).mp cx) y ((listedCovers42698 y).mp cy)).mp ⟨ord,v⟩
  · intro h
    obtain ⟨cx,cy⟩ := valid (x,y) h
    exact ⟨(listedCovers42698 x).mpr cx,(listedCovers42698 y).mpr cy,(lib x cx y cy).mpr h⟩
end PEqualNP.Outside.L_meta_42698
