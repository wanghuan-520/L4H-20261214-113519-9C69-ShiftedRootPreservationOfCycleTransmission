import Target

open SimpleGraph

theorem wishpool_solution : wishpool_target_prop := by
  intro p n F u a root gone different _ _ _ _
  let C := cycleGraph n
  let deleted := deleteVertices C {gone}
  let stays : {j : Fin n // j ∉ ({gone} : Finset (Fin n))} := ⟨root, by simpa using different⟩
  let d : ℤ := F.dist u a
  let S : ℤ := ∑ j : Fin n, (C.dist root j : ℤ)
  let T : ℤ := ∑ j, (deleted.dist stays j : ℤ)
  change (∑ j, ((F.dist u a + deleted.dist stays j : ℕ) : ℤ)) =
    (∑ j : Fin n, ((F.dist u a + C.dist root j : ℕ) : ℤ)) ↔ T - S = d
  push_cast
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  let R := {j : Fin n // j ∉ ({gone} : Finset (Fin n))}
  have hn : Fintype.card R + 1 = n := by
    let e : Option R ≃ Fin n :=
      (Equiv.optionCongr (Equiv.subtypeEquivRight fun _ => Finset.mem_singleton.not)).trans
        (Equiv.optionSubtypeNe gone)
    simpa [Nat.add_comm] using Fintype.card_congr e
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
  change (Fintype.card R : ℤ) * d + T = (n : ℤ) * d + S ↔ _
  have hz : (Fintype.card R : ℤ) + 1 = n := by exact_mod_cast hn
  rw [← hz, add_mul, one_mul]
  omega
