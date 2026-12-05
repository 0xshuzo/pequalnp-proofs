import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24710 : ∀ n m u v : ℕ, u < n → v < n →
  ((List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n))).length = n * n ∧
  (((List.range (n * n)).map (fun i => PEqualNP.UniformTemplate.adj m (i / n) (i % n))).reverse).getD ((n - 1 - u) * n + (n - 1 - v)) false = PEqualNP.UniformTemplate.adj m u v := by
  intro n m u v hu hv
  constructor
  · simp
  · let q := (n - 1 - u)*n + (n - 1 - v)
    have h₁ : n - 1 - u + u = n - 1 := by omega
    have h₂ : n - 1 - v + v + 1 = n := by omega
    have h₃ : n - 1 + 1 = n := by omega
    have sum : q + (u*n+v) + 1 = n*n := calc
      _ = (n-1-u+u)*n + (n-1-v+v+1) := by dsimp [q]; ring
      _ = (n-1)*n+n := by rw [h₁,h₂]
      _ = (n-1+1)*n := by ring
      _ = n*n := by rw [h₃]
    have index : n*n-1-q = u*n+v := by omega
    let bits := (List.range (n*n)).map (fun i => PEqualNP.UniformTemplate.adj m (i/n) (i%n))
    have valid : q < bits.reverse.length := by simpa [bits] using (show q < n*n by omega)
    change bits.reverse.getD q false = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem valid, Option.getD_some, List.getElem_reverse]
    simp only [bits,List.length_map,List.length_range,List.getElem_map,List.getElem_range,index]
    have hd : (u*n+v)/n = u := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < n), Nat.div_eq_of_lt hv, Nat.zero_add]
    rw [hd,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hv]
