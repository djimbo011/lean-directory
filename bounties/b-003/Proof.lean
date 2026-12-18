import LeanBunker.Model.Trace

namespace LeanBunker.Model

variable {T : Sorts}

/-- A set approval bit is backed by a signature the oracle accepts for the slot's current key
    at the current nonce over the current pending hash. -/
def ExecBacked (o : Oracle T) (s : State T) : Prop :=
  ∀ j : Slot, s.approvals j = true →
    s.present j = true ∧ ∃ σ : T.Sig, o.valid (s.keys j) s.nonce s.pendingHash σ = .ok true

theorem execBacked_step (o : Oracle T) (s s' : State T) (x : Instr T)
    (hs : ExecBacked o s) (h : step o s x = .ok s') : ExecBacked o s' := by
  unfold ExecBacked at hs ⊢
  cases x with
  | addKey c sg idx raw =>
    obtain ⟨-, -, -, hi, k, -, hp, -, rfl⟩ := step_addKey_ok h
    intro j hj
    obtain ⟨hpj, σ, hσ⟩ := hs j hj
    have hne : j ≠ ⟨idx, hi⟩ := by
      rintro rfl
      rw [hp] at hpj
      cases hpj
    refine ⟨?_, σ, ?_⟩
    · simpa [setBit, hne] using hpj
    · simpa [setKey, hne] using hσ
  | finalize c sg =>
    obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok h
    exact hs
  | propose hash idx σ =>
    obtain ⟨-, hi, -, hp, hv, hcase⟩ := step_propose_ok h
    rcases hcase with ⟨-, hph, -, rfl⟩ | ⟨-, rfl⟩
    · intro j hj
      by_cases e : j = ⟨idx, hi⟩
      · subst e
        exact ⟨hp, σ, by rw [hph]; exact hv⟩
      · have hj' : s.approvals j = true := by
          have hb : setBit s.approvals ⟨idx, hi⟩ j = s.approvals j := by simp [setBit, e]
          rw [← hb]
          exact hj
        exact hs j hj'
    · intro j hj
      have e : j = ⟨idx, hi⟩ := by simpa [onlyBit] using hj
      subst e
      exact ⟨hp, σ, hv⟩
  | approve idx σ =>
    obtain ⟨-, -, hi, -, hp, -, hv, rfl⟩ := step_approve_ok h
    intro j hj
    by_cases e : j = ⟨idx, hi⟩
    · subst e
      exact ⟨hp, σ, hv⟩
    · have hj' : s.approvals j = true := by
        have hb : setBit s.approvals ⟨idx, hi⟩ j = s.approvals j := by simp [setBit, e]
        rw [← hb]
        exact hj
      exact hs j hj'
  | execute b c =>
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok (step_execute_ok h).2.2.2.2.2
    intro j hj
    simp [noBits] at hj
  | executeWithSigs es b c =>
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok (step_executeWithSigs_ok h).2.2.2.2.2
    intro j hj
    simp [noBits] at hj

theorem execBacked_reachable (o : Oracle T) (s : State T) (hr : Reachable o s) :
    ExecBacked o s := by
  obtain ⟨a, t, n, zk, zh, s0, tr, hi, rfl⟩ := hr
  refine runs_preserves (ExecBacked o) o
    (fun u u' x hu hx => execBacked_step o u u' x hu hx) tr s0 ?_
  unfold ExecBacked
  unfold init at hi
  split at hi
  · cases hi
    intro j hj
    simp [noBits] at hj
  · cases hi

end LeanBunker.Model

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨-, -, hsha, q, hnd, hlen, hq⟩ :=
    LeanBunker.Model.I1_execute_needs_quorum o s s' action ctx h
  have hb := LeanBunker.Model.execBacked_reachable o s hr
  refine ⟨q, hnd, hlen, fun i hi => ?_⟩
  obtain ⟨ha, hp, hkc⟩ := hq i hi
  obtain ⟨-, σ, hσ⟩ := hb i ha
  exact ⟨hp, hkc, σ, by rw [hsha]; exact hσ⟩
