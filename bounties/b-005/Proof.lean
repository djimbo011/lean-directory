import Postbasis.Policy

namespace Postbasis.Policy

theorem lb5_check_auth (s : State) (a : Action) (f : Facts)
    (op : a.op ≠ 6) (hc : check s a f = 0) : checkAuthorized s a f = 0 := by
  simp only [check, op, beq_iff_eq, ↓reduceIte] at hc
  split at hc <;> try simp_all
  split at hc <;> try simp_all
  split at hc <;> try simp_all

theorem lb5_amount_le (s : State) (a : Action) (f : Facts)
    (op : a.op = 1) (hc : check s a f = 0) : a.amount ≤ s.balance := by
  have h := lb5_check_auth s a f (by rw [op]; decide) hc
  by_cases hle : a.amount ≤ s.balance
  · exact hle
  have hgt : a.amount > s.balance := by
    simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at hle ⊢
    omega
  simp only [checkAuthorized, op, hgt] at h
  simp at h
  repeat (split at h <;> try simp at h)

theorem lb5_pending (t : State) (a : Action) (f : Facts) (hp : t.pending = 1)
    (hc : check t a f = 0) : a.op = 4 ∨ a.op = 6 := by
  by_cases h6 : a.op = 6
  · exact Or.inr h6
  have h := lb5_check_auth t a f h6 hc
  left
  by_cases h4 : a.op = 4
  · exact h4
  have hne : (a.op != 4) = true := by simp [h4]
  have hpe : (t.pending == 1) = true := by simp [hp]
  simp only [checkAuthorized, hpe, hne, Bool.and_self, ↓reduceIte] at h
  repeat (split at h <;> try simp at h)

theorem lb5_step_bal (s : State) (a : Action) (f : Facts) :
    (step s a f).state.balance.toNat +
      (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) = s.balance.toNat := by
  by_cases hc : check s a f = 0
  · have he : step s a f = commit s a := by simp [step, hc]
    rw [he]
    by_cases op1 : a.op = 1
    · have hle := lb5_amount_le s a f op1 hc
      have hle' : a.amount.toNat ≤ s.balance.toNat := UInt64.le_iff_toNat_le.mp hle
      simp [commit, op1, UInt64.toNat_sub_of_le _ _ hle]
      omega
    · simp [commit, op1]
  · simp [step, hc]

theorem lb5_fold (tr : List (Action × Facts)) (s : State) (n : Nat) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, n)
    r.1.balance.toNat + r.2 = s.balance.toNat + n := by
  induction tr generalizing s n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    have := lb5_step_bal s x.1 x.2
    omega

end Postbasis.Policy

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  refine ⟨?_, ?_⟩
  · have := Postbasis.Policy.lb5_fold tr s 0
    simpa using this
  · intro t a f hp hc
    by_cases hk : check t a f = 0
    · exact Postbasis.Policy.lb5_pending t a f hp hk
    · simp [step, hk] at hc
