import Postbasis.Policy

namespace B005
open Postbasis.Policy

theorem ite_eq_zero_iff {c : Prop} [Decidable c] {x y : UInt64} :
    (if c then x else y) = 0 ↔ (c ∧ x = 0) ∨ (¬c ∧ y = 0) := by
  by_cases hc : c <;> simp [hc]

theorem amt_le (s : State) (a : Action) (f : Facts) (h : check s a f = 0) (hop : a.op = 1) :
    a.amount ≤ s.balance := by
  simp [check, checkAuthorized, checkCompletion, hop, ite_eq_zero_iff] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2

theorem check_pending (t : State) (a : Action) (f : Facts) (hp : t.pending = 1)
    (hc : check t a f = 0) : a.op = 4 ∨ a.op = 6 := by
  by_cases h6 : a.op = 6
  · exact Or.inr h6
  · left
    refine Classical.byContradiction fun h4 => ?_
    simp [check, checkAuthorized, checkCompletion, hp, h6, h4, ite_eq_zero_iff] at hc

theorem pending_ops (t : State) (a : Action) (f : Facts) (hp : t.pending = 1)
    (h : (step t a f).code = 0) : a.op = 4 ∨ a.op = 6 := by
  by_cases hc : check t a f = 0
  · exact check_pending t a f hp hc
  · have hs : step t a f = { code := check t a f, effect := 0, state := t } := by simp [step, hc]
    rw [hs] at h; exact absurd h hc

theorem step_bal (s : State) (a : Action) (f : Facts) :
    (step s a f).state.balance.toNat +
      (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) = s.balance.toNat := by
  by_cases hc : check s a f = 0
  · have hs : step s a f = commit s a := by simp [step, hc]
    rw [hs]
    by_cases hop : a.op = 1
    · have hle := amt_le s a f hc hop
      simp only [commit, hop, beq_self_eq_true, ↓reduceIte, true_and]
      have := UInt64.toNat_sub_of_le _ _ hle
      have := UInt64.le_iff_toNat_le.mp hle
      omega
    · simp [commit, hop]
  · have hs : step s a f = { code := check s a f, effect := 0, state := s } := by simp [step, hc]
    rw [hs]; simp [hc]

theorem fold_bal (tr : List (Action × Facts)) : ∀ (acc : State × Nat),
    (tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) acc).1.balance.toNat +
    (tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) acc).2 =
      acc.1.balance.toNat + acc.2 := by
  induction tr with
  | nil => intro acc; rfl
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    have := step_bal acc.1 x.1 x.2
    simp only
    omega

end B005

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  intro r
  refine ⟨?_, fun t a f hp h => B005.pending_ops t a f hp h⟩
  have := B005.fold_bal tr (s, 0)
  simpa using this
