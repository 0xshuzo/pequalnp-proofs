import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9822_aux.RootSupport

def inc (a b : Nat) : Bool := a &&& b == a
def edges : List Nat := [6, 24, 17, 33, 66, 132, 264, 528, 160, 640, 576, 320, 288]
def covers : List Nat := [973, 946, 915, 907, 884, 822, 815, 747, 636, 621, 500, 498, 469, 467, 252, 250]
def split (T : List Nat) (a b : Nat) : Bool :=
  T.all (fun t => inc t a || inc t b) && T.any (fun t => inc t a) && T.any (fun t => inc t b)

def truth (T : List Nat) (w : Nat) := T.any (fun t => inc t w)
def minimal (T : List Nat) : Bool :=
  T.all fun s => T.all fun t => !inc s t || (s == t)
theorem minEdges : minimal edges = true := by decide +kernel
theorem minCovers : minimal covers = true := by decide +kernel

private theorem parts {t w u : Nat} (h : inc t (w &&& u) = true) :
    inc t w = true ∧ inc t u = true := by
  have e : t &&& (w &&& u) = t := by simpa [inc] using h
  have l : (w &&& u) &&& w = w &&& u := by
    rw [Nat.and_comm w u,Nat.and_assoc,Nat.and_self]
  have r : (w &&& u) &&& u = w &&& u := by rw [Nat.and_assoc,Nat.and_self]
  constructor
  · have z := congrArg (fun v => v &&& w) e
    change (t &&& (w &&& u)) &&& w = t &&& w at z
    rw [Nat.and_assoc,l,e] at z
    simpa [inc] using z.symm
  · have z := congrArg (fun v => v &&& u) e
    change (t &&& (w &&& u)) &&& u = t &&& u at z
    rw [Nat.and_assoc,r,e] at z
    simpa [inc] using z.symm

theorem branchTerms (T : List Nat) (U V : Nat) (A B : Nat → Bool)
    (antichain : minimal T = true)
    (link : ∀ w, (A w || B w) = truth T w)
    (left : ∀ w, A w = true → A (w &&& U) = true)
    (right : ∀ w, B w = true → B (w &&& V) = true)
    (liveA : ∃ w, A w = true) (liveB : ∃ w, B w = true) : split T U V = true := by
  have la {w : Nat} (h : A w = true) : ∃ t ∈ T, inc t w = true ∧ inc t U = true := by
    have hh := link (w &&& U)
    rw [left _ h,Bool.true_or] at hh
    obtain ⟨t,ht,hinc⟩ := List.any_eq_true.mp hh.symm
    exact ⟨t,ht,parts hinc⟩
  have rb {w : Nat} (h : B w = true) : ∃ t ∈ T, inc t w = true ∧ inc t V = true := by
    have hh := link (w &&& V)
    rw [right _ h,Bool.or_true] at hh
    obtain ⟨t,ht,hinc⟩ := List.any_eq_true.mp hh.symm
    exact ⟨t,ht,parts hinc⟩
  simp only [minimal,List.all_eq_true] at antichain
  have same (a b : Nat) (ha : a ∈ T) (hb : b ∈ T) (hab : inc a b = true) : a=b := by
    have z := antichain a ha b hb
    simpa [hab] using z
  simp only [split,Bool.and_eq_true,List.all_eq_true,List.any_eq_true]
  constructor
  · constructor
    · intro t ht
      have tt : truth T t = true :=
        List.any_eq_true.mpr ⟨t,ht,by simp [inc,Nat.and_self]⟩
      have hit := (link t).trans tt
      rcases Bool.or_eq_true_iff.mp hit with h|h
      · obtain ⟨a,ha,hat,hU⟩ := la h
        obtain rfl := same a t ha ht hat
        simp [hU]
      · obtain ⟨a,ha,hat,hV⟩ := rb h
        obtain rfl := same a t ha ht hat
        simp [hV]
    · obtain ⟨w,h⟩ := liveA
      obtain ⟨t,ht,_,hU⟩ := la h
      exact ⟨t,ht,hU⟩
  · obtain ⟨w,h⟩ := liveB
    obtain ⟨t,ht,_,hV⟩ := rb h
    exact ⟨t,ht,hV⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem dualBoard : ∀ w : Fin 1024, truth covers w.val = !truth edges (1023-w.val) := by
  decide +kernel
end PEqualNP.Outside.L_meta_9822_aux.RootSupport
