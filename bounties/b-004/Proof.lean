import LeanMultisig.Model.StateMachine

theorem LeanMultisig.Model.LB_b004_step (sl s : SpendingLimit) (a n : Nat)
    (h : spendingLimitUse sl a n = .ok s) :
    (s.lastReset = sl.lastReset ∧ s.remainingAmount + a = sl.remainingAmount) ∨
      sl.lastReset < s.lastReset := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset : (sl.periodSeconds > 0 && n > sl.lastReset && n - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ n > sl.lastReset ∧ n - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    by_cases hgt : a > sl.amount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      right
      simp only
      have hp : 1 ≤ (n - sl.lastReset) / sl.periodSeconds :=
        (Nat.le_div_iff_mul_le hc.1).2 (by omega)
      have : sl.periodSeconds ≤ (n - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
        Nat.le_mul_of_pos_left _ hp
      omega
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : a > sl.remainingAmount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      left
      refine ⟨rfl, ?_⟩
      show sl.remainingAmount - a + a = sl.remainingAmount
      omega

theorem LeanMultisig.Model.LB_b004_fold (uses : List (Nat × Nat)) :
    ∀ (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset ∧
        (sl'.lastReset = sl.lastReset →
          (uses.map Prod.fst).sum + sl'.remainingAmount ≤ sl.remainingAmount) := by
  induction uses with
  | nil =>
    intro sl sl' h
    simp only [List.foldlM_nil] at h
    cases h
    simp
  | cons u us ih =>
    intro sl sl' h
    simp only [List.foldlM_cons] at h
    cases hs : spendingLimitUse sl u.1 u.2 with
    | error e =>
      rw [hs] at h
      cases h
    | ok s =>
      rw [hs] at h
      have h2 := ih s sl' h
      have h1 := LeanMultisig.Model.LB_b004_step sl s u.1 u.2 hs
      simp only [List.map_cons, List.sum_cons]
      omega

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  have := (LeanMultisig.Model.LB_b004_fold uses sl sl' h).2 hsame
  omega
