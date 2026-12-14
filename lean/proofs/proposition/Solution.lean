import Target

open scoped BigOperators

namespace IsolatedOnes

private abbrev Sequence := ℤ → ZMod 2

/-- A cell survives exactly when it is a one with two zero neighbors. -/
private def cell (left center right : ZMod 2) : ZMod 2 :=
  (1 - left) * center * (1 - right)

private def isolate (x : Sequence) (t : ℤ) : ZMod 2 :=
  cell (x (t - 1)) (x t) (x (t + 1))

private def family : ℕ → Sequence → Sequence
  | 0 => id
  | _ + 1 => isolate

private theorem isolate_shift (x : Sequence) (t : ℤ) :
    isolate (fun i => x (i + 1)) t = isolate x (t + 1) := by
  unfold isolate
  have h : t - 1 + 1 = t + 1 - 1 := by omega
  simp only [h]

private theorem isolate_zero : isolate (0 : Sequence) = 0 := by
  funext t
  simp [isolate, cell]

private theorem cell_iterate (a b c d e : ZMod 2) :
    cell (cell a b c) (cell b c d) (cell c d e) = cell b c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> decide

private theorem cell_remove (a b c d e : ZMod 2) :
    cell (b + cell a b c) (c + cell b c d) (d + cell c d e) = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> decide

private theorem isolate_iterate (x : Sequence) : isolate (isolate x) = isolate x := by
  funext t
  simp only [isolate, sub_add_cancel, add_sub_cancel_right]
  exact cell_iterate _ _ _ _ _

private theorem isolate_remove (x : Sequence) (t : ℤ) :
    isolate (fun u => x u + isolate x u) t = 0 := by
  simp only [isolate, sub_add_cancel, add_sub_cancel_right]
  exact cell_remove _ _ _ _ _

private theorem isolate_combination (a b : ZMod 2) (x : Sequence) (t : ℤ) :
    isolate (fun u => a * x u + b * isolate x u) t = (a + b) * isolate x t := by
  have hone : (1 : ZMod 2) + 1 = 0 := by decide
  fin_cases a <;> fin_cases b
  · change isolate (fun u => 0 * x u + 0 * isolate x u) t = (0 + 0) * isolate x t
    simp only [zero_mul, add_zero]
    exact congrFun isolate_zero t
  · change isolate (fun u => 0 * x u + 1 * isolate x u) t = (0 + 1) * isolate x t
    simpa only [zero_mul, one_mul, zero_add] using congrFun (isolate_iterate x) t
  · change isolate (fun u => 1 * x u + 0 * isolate x u) t = (1 + 0) * isolate x t
    simp only [one_mul, zero_mul, add_zero]
  · change isolate (fun u => 1 * x u + 1 * isolate x u) t = (1 + 1) * isolate x t
    simpa only [one_mul, hone, zero_mul] using isolate_remove x t

private def pulse (k : ℤ) (t : ℤ) : ZMod 2 := if t = k then 1 else 0

private theorem isolate_not_additive :
    isolate (pulse 0 + pulse 1) ≠ isolate (pulse 0) + isolate (pulse 1) := by
  intro h
  have at_zero := congrFun h 0
  have value : isolate (pulse 0 + pulse 1) 0 = 0 := by decide
  have sum : (isolate (pulse 0) + isolate (pulse 1)) 0 = 1 := by decide
  rw [value, sum] at at_zero
  exact zero_ne_one at_zero

private theorem family_polynomial (j s : ℕ) (α : Fin (s + 1) → ZMod 2)
    (x : Sequence) (t : ℤ) :
    family j (fun u => ∑ i : Fin (s + 1), α i * family i.val x u) t =
      ∑ i : Fin (s + 1), α i * family (i.val + j) x t := by
  cases j with
  | zero => simp [family]
  | succ j =>
    have positive (i : Fin (s + 1)) : family (i.val + (j + 1)) x t = isolate x t := by
      rw [← Nat.add_assoc]
      rfl
    have input :
        (fun u => ∑ i : Fin (s + 1), α i * family i.val x u) =
          (fun u => α 0 * x u + (∑ i : Fin s, α i.succ) * isolate x u) := by
      funext u
      rw [Fin.sum_univ_succ]
      simp [Finset.sum_mul, family]
    have output :
        (∑ i : Fin (s + 1), α i * family (i.val + (j + 1)) x t) =
          (α 0 + ∑ i : Fin s, α i.succ) * isolate x t := by
      simp only [positive]
      rw [← Finset.sum_mul, Fin.sum_univ_succ α]
    change isolate (fun u => ∑ i : Fin (s + 1), α i * family i.val x u) t = _
    calc
      _ = isolate (fun u => α 0 * x u + (∑ i : Fin s, α i.succ) * isolate x u) t :=
        congrArg (fun w => isolate w t) input
      _ = (α 0 + ∑ i : Fin s, α i.succ) * isolate x t :=
        isolate_combination (α 0) (∑ i : Fin s, α i.succ) x t
      _ = _ := output.symm

theorem solution : wishpool_target_prop := by
  refine ⟨family, ?_, ?_, ⟨1, pulse 0, pulse 1, isolate_not_additive⟩, family_polynomial⟩
  · intro j x t
    cases j with
    | zero => rfl
    | succ j => exact isolate_shift x t
  · intro j
    cases j with
    | zero =>
      exact ⟨0, 0, fun x y h => h 0 (by omega) (by omega)⟩
    | succ j =>
      refine ⟨1, 1, fun x y h => ?_⟩
      change cell (x (-1)) (x 0) (x 1) = cell (y (-1)) (y 0) (y 1)
      rw [h (-1) (by omega) (by omega), h 0 (by omega) (by omega),
        h 1 (by omega) (by omega)]

end IsolatedOnes

theorem wishpool_solution : wishpool_target_prop := IsolatedOnes.solution
