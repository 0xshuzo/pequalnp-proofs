import PEqualNP.Defs
namespace CloneCost
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev V := Fin 10
abbrev X := Fin 1024
abbrev K := Fin 8
abbrev I := Fin 4
abbrev W := X → Bool
def raw (x : X) (i : V) := x.val.testBit i.val
def z : W := fun _ => false
def Agrees (S : Finset W) (a b : X) := ∀ f ∈ S, f a=f b
def Determines (S T : Finset W) := ∀ a b, Agrees S a b → Agrees T a b
def starting : List W := List.ofFn (fun i : V => fun x => raw x i)
def result (w : List W) (g : Gate) : W :=
  fun x => g.op.eval (g.inputs.map (fun i => (w.getD i z) x))
def next (w : List W) (g : Gate) := w++[result w g]
def run (w : List W) (gs : List Gate) := gs.foldl next w
def prior (w : List W) (f : W) := f=z ∨ f∈w
theorem compress (T : Finset W) (w : List W) (gs : List Gate)
    (small : ∀ g∈gs, g.inputs.length≤2) (ok : ∀ f∈T, prior (run w gs) f) :
    ∃ S : Finset W, (∀ f∈S, prior w f) ∧ S.card≤T.card+gs.length ∧ Determines S T := by
  classical
  induction gs generalizing w T with
  | nil => exact ⟨T,ok,by simp,fun _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨U,avail,count,determ⟩:=ih T (next w g) (fun a h => small a (by simp [h])) ok
    let f := result w g
    have unpack (c : W) (m : c∈U) : prior w c ∨ c=f := by
      rcases avail c m with basec|seen
      · exact Or.inl (Or.inl basec)
      · rcases List.mem_append.mp seen with sw|sg
        · exact Or.inl (Or.inr sw)
        · exact Or.inr (by simpa [f] using sg)
    by_cases inside : f∈U
    · let ps := (g.inputs.map fun i => w.getD i z).toFinset
      let S := U.erase f ∪ ps
      have b : ps.card≤2 := (List.toFinset_card_le _).trans (by simpa using small g (by simp))
      have a : ∀ s∈S, prior w s := by
        intro s h
        rcases Finset.mem_union.mp h with er|pa
        · obtain ⟨ne,mem⟩:=Finset.mem_erase.mp er
          exact (unpack s mem).resolve_right ne
        · obtain ⟨i,_,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp pa)
          by_cases lt : i<w.length
          · exact Or.inr (by simpa [List.getD_eq_getElem?_getD,lt] using List.getElem_mem lt)
          · left
            simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt lt),z]
      refine ⟨S,a,?_,?_⟩
      · have sz:=Finset.card_union_le (U.erase f) ps
        have er:=Finset.card_erase_of_mem inside
        have pos:=Finset.card_pos.mpr ⟨f,inside⟩
        change (U.erase f ∪ ps).card ≤ T.card+(g::gs).length
        simp only [List.length_cons]
        omega
      · intro x y ag
        apply determ x y
        intro s h
        by_cases eq : s=f
        · subst s
          apply congrArg g.op.eval
          apply List.map_congr_left
          intro i hi
          exact ag (w.getD i z) (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩)))
        · exact ag s (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,h⟩))
    · refine ⟨U,?_,?_,determ⟩
      · intro c h
        exact (unpack c h).resolve_right (fun eq => inside (eq ▸ h))
      · simp only [List.length_cons]
        omega

def read (w : List W) (x : X) := w.map (fun f => f x)
theorem read_at (w : List W) (x : X) (i : Nat) :
    (read w x).getD i false = (w.getD i z) x := by
  induction w generalizing i with
  | nil => simp [read,List.getD_eq_getElem?_getD,z]
  | cons a w ih => cases i with
    | zero => rfl
    | succ i => exact ih i
theorem read_next (w : List W) (x : X) (g : Gate) :
    read (next w g) x=read w x++[g.op.eval (g.inputs.map fun i => (read w x).getD i false)] := by
  simp only [read,next,List.map_append,List.map_cons,List.map_nil]
  apply congrArg (fun a : List Bool => (w.map (fun f => f x))++a)
  apply congrArg (fun b : Bool => [b])
  apply congrArg g.op.eval
  exact List.map_congr_left (fun i _ => (read_at w x i).symm)
theorem read_run (w : List W) (x : X) (gs : List Gate) :
    read (run w gs) x = gs.foldl (fun a g=>a++[g.op.eval (g.inputs.map fun i=>a.getD i false)]) (read w x) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change read (run (next w g) gs) x=_
    rw [ih,read_next]; rfl

theorem eightInputs (lo hi : K → X) (tap : I → W)
    (need : ∀ v, ∃ i, tap i (lo v) ≠ tap i (hi v))
    (apart : ∀ a b : K, ∀ j : V, raw (lo a) j ≠ raw (hi a) j →
      raw (lo b) j ≠ raw (hi b) j → a=b)
    (gs : List Gate) (small : ∀ g∈gs,g.inputs.length≤2)
    (actual : ∀ i, prior (run starting gs) (tap i)) : 4 ≤ gs.length := by
  classical
  let T := Finset.univ.image tap
  have av : ∀ f∈T, prior (run starting gs) f := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact actual i
  obtain ⟨S,orig,budget,det⟩ := compress T starting gs small av
  have hit : ∀ a : K, ∃ f : ↥S, f.val (lo a) ≠ f.val (hi a) := by
    intro a
    by_contra! h
    obtain ⟨i,bad⟩ := need a
    exact bad (det _ _ (fun f hf => h ⟨f,hf⟩) (tap i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  choose f hf using hit
  have inj : Function.Injective f := by
    intro a b eq
    have ha := hf a
    have hb := hf b
    rw [←eq] at hb
    rcases orig (f a).val (f a).property with zero | inp
    · rw [zero] at ha; exact False.elim (ha rfl)
    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp inp
      rw [←hj] at ha hb
      exact apart a b j ha hb
  have low := Fintype.card_le_of_injective f inj
  have sic : 8 ≤ S.card := by simpa using low
  have tc : T.card ≤ 4 := (Finset.card_image_le).trans (by simp)
  omega

theorem physical (lo hi : K → X) (tap : I → Nat) (gs : List Gate)
    (small : ∀ g∈gs, g.inputs.length≤2)
    (need : ∀ v, ∃ i, ((Circuit.mk gs 0).wires (List.ofFn (raw (lo v)))).getD (tap i) false ≠
                       ((Circuit.mk gs 0).wires (List.ofFn (raw (hi v)))).getD (tap i) false)
    (apart : ∀ a b : K, ∀ j : V, raw (lo a) j ≠ raw (hi a) j →
      raw (lo b) j ≠ raw (hi b) j → a=b) : 4 ≤ gs.length := by
  let w := run starting gs
  let fs : I → W := fun i => w.getD (tap i) z
  have eq (i : I) (x : X) : fs i x = ((Circuit.mk gs 0).wires (List.ofFn (raw x))).getD (tap i) false := by
    change (w.getD (tap i) z) x=_
    rw [←read_at]
    change (read (run starting gs) x).getD (tap i) false=_
    rw [read_run]
    have st : read starting x = List.ofFn (raw x) := by simp [read,starting,List.map_ofFn]
    rw [st] <;> rfl
  refine eightInputs lo hi fs ?_ apart gs small ?_
  · intro v
    obtain ⟨i,h⟩ := need v
    exact ⟨i,by rwa [eq,eq]⟩
  · intro i
    by_cases lt : tap i<w.length
    · right; simpa [fs,List.getD_eq_getElem?_getD,lt] using List.getElem_mem (l:=w) lt
    · left; simp [fs,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt lt)]
end CloneCost
