import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9755.PhysicalReader
open PEqualNP.CircuitLowerBounds

def readGate (g : Gate) (w : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)
def forward (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun old g => old ++ [readGate g old]) w

def Except (v : ℕ) (s t : List Bool) : Prop :=
  s.length = t.length ∧ ∀ i, i ≠ v → s.getD i false = t.getD i false

theorem snoc_old (L : List Bool) (b : Bool) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [b]).getD j false = L.getD j false := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem snoc {v : ℕ} {s t : List Bool} (same : Except v s t) (b : Bool) :
    Except v (s ++ [b]) (t ++ [b]) := by
  obtain ⟨len,rest⟩ := same
  refine ⟨by simp [len], ?_⟩
  intro i iv
  by_cases atEnd : i = s.length
  · have other := atEnd.trans len
    calc
      (s ++ [b]).getD i false = b := by rw [atEnd]; simp
      _ = (t ++ [b]).getD i false := by rw [other]; simp
  · rw [snoc_old _ _ _ atEnd, snoc_old _ _ _ (by simpa [←len] using atEnd)]
    exact rest _ iv

theorem propagate {v : ℕ} {s t : List Bool} {gs : List Gate}
    (same : Except v s t) (avoid : ∀ g ∈ gs, v ∉ g.inputs) :
    Except v (forward gs s) (forward gs t) := by
  induction gs generalizing s t with
  | nil => exact same
  | cons g gs ih =>
    have vals : readGate g s = readGate g t := by
      unfold readGate
      congr 1
      apply List.map_congr_left
      intro i hi
      apply same.2
      intro eq
      exact avoid g (by simp) (eq ▸ hi)
    change Except v (forward gs (s ++ [readGate g s])) (forward gs (t ++ [readGate g t]))
    rw [vals]
    exact ih (snoc same _) (fun a ha => avoid a (List.mem_cons_of_mem _ ha))

theorem one_reader {Y : Type} (inputs : Y → Bool → List Bool)
    (v out : ℕ) (pre post : List Gate) (g : Gate)
    (raw : ∀ y b, Except v (inputs y false) (inputs y b))
    (avoids : ∀ a ∈ pre ++ post, v ∉ a.inputs) (out_ne : out ≠ v) :
    ∃ decode : Y → Bool → Bool, ∀ y b,
      decode y (readGate g (forward pre (inputs y b))) =
        (Circuit.mk (pre ++ g :: post) out).eval (inputs y b) := by
  refine ⟨fun y h => (forward post (forward pre (inputs y false) ++ [h])).getD out false, ?_⟩
  intro y b
  have prior := propagate (gs := pre) (raw y b)
    (fun a ha => avoids a (List.mem_append_left _ ha))
  have all := propagate (gs := post) (snoc prior (readGate g (forward pre (inputs y b))))
    (fun a ha => avoids a (List.mem_append_right _ ha))
  have eq := all.2 out out_ne
  simpa [Circuit.eval,Circuit.wires,forward,readGate,List.foldl_append] using eq

def setRaw {n : ℕ} (v : Fin n) (b : Bool) (x : Fin n → Bool) (i : Fin n) :=
  if i=v then b else x i

theorem rawChange {n : ℕ} (v : Fin n) (x : Fin n → Bool) (b : Bool) :
    Except v.val (List.ofFn (setRaw v false x)) (List.ofFn (setRaw v b x)) := by
  refine ⟨by simp, ?_⟩
  intro j ne
  by_cases hj : j < n
  · have hne : (⟨j,hj⟩ : Fin n) ≠ v := fun eq => ne (congrArg Fin.val eq)
    simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, setRaw, hne]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj]

end PEqualNP.Outside.L_meta_9755.PhysicalReader
