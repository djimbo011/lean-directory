import LeanMultisig.Model.StateMachine

namespace LeanMultisig.Model.B004

open LeanMultisig.Model

/-- One use either keeps the period (and spends exactly `u` from the remaining amount)
or moves `lastReset` strictly forward. -/
theorem step (sl t : SpendingLimit) (u n : Nat)
    (h : spendingLimitUse sl u n = .ok t) :
    (t.lastReset = sl.lastReset ∧ t.remainingAmount + u = sl.remainingAmount) ∨
      sl.lastReset < t.lastReset := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset : (sl.periodSeconds > 0 && n > sl.lastReset && n - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ n > sl.lastReset ∧ n - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    split at h
    · cases h
    · cases h
      right
      have h1 : 1 ≤ (n - sl.lastReset) / sl.periodSeconds := by
        rw [Nat.le_div_iff_mul_le hc.1]; omega
      have h2 : sl.periodSeconds ≤ (n - sl.lastReset) / sl.periodSeconds * sl.periodSeconds := by
        calc sl.periodSeconds = 1 * sl.periodSeconds := by omega
          _ ≤ _ := Nat.mul_le_mul_right _ h1
      simp only
      omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i hu
      cases h
      left
      simp only at hu ⊢
      exact ⟨trivial, by omega⟩

theorem fold (uses : List (Nat × Nat)) : ∀ (sl sl' : SpendingLimit),
    uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
    sl.lastReset ≤ sl'.lastReset ∧
    (sl'.lastReset = sl.lastReset →
      (uses.map Prod.fst).sum + sl'.remainingAmount = sl.remainingAmount) := by
  induction uses with
  | nil =>
    intro sl sl' h
    simp only [List.foldlM_nil] at h
    cases h
    simp
  | cons u rest ih =>
    intro sl sl' h
    simp only [List.foldlM_cons] at h
    cases hf : spendingLimitUse sl u.1 u.2 with
    | error e => rw [hf] at h; cases h
    | ok t =>
      rw [hf] at h
      have hr := ih t sl' h
      rcases step sl t u.1 u.2 hf with ⟨he, hs⟩ | hlt
      · refine ⟨by omega, fun hq => ?_⟩
        have := hr.2 (by omega)
        simp only [List.map_cons, List.sum_cons]
        omega
      · refine ⟨by omega, fun hq => ?_⟩
        omega

end LeanMultisig.Model.B004

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  have := (LeanMultisig.Model.B004.fold uses sl sl' h).2 hsame
  omega
