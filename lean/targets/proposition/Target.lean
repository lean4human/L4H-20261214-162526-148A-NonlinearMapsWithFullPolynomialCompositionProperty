import Mathlib

def wishpool_target_prop : Prop :=
  let V := ℤ → ZMod 2
  ∃ γ : ℕ → V → V,
    (∀ (j : ℕ) (x : V) (t : ℤ),
      γ j (fun i => x (i + 1)) t = γ j x (t + 1)) ∧
    (∀ j : ℕ, ∃ k m : ℕ, ∀ x y : V,
      (∀ t : ℤ, -(k : ℤ) ≤ t → t ≤ (m : ℤ) → x t = y t) →
        γ j x 0 = γ j y 0) ∧
    (∃ (j : ℕ) (x y : V), γ j (x + y) ≠ γ j x + γ j y) ∧
    ∀ (j s : ℕ) (α : Fin (s + 1) → ZMod 2) (x : V) (t : ℤ),
      γ j (fun u => Finset.univ.sum (fun i : Fin (s + 1) => α i * γ i.val x u)) t =
        Finset.univ.sum (fun i : Fin (s + 1) => α i * γ (i.val + j) x t)
