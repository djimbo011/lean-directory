import LeanBunker.Model.Trace

namespace B003

open LeanBunker.Model

/-- every set approval bit is backed by a signature accepted at the current key, nonce and
pending hash; before finalization no bit is set -/
def SigInv {T : Sorts} (o : Oracle T) (s : State T) : Prop :=
  (s.finalized = false → ∀ j, s.approvals j = false) ∧
  ∀ j, s.approvals j = true → ∃ σ : T.Sig, o.valid (s.keys j) s.nonce s.pendingHash σ = .ok true

theorem sigInv_init {T : Sorts} (o : Oracle T) (a : T.Addr) (t n : Nat) (zk : T.Key)
    (zh : T.Hash) (s : State T) (h : init a t n zk zh = .ok s) : SigInv o s := by
  unfold init at h
  split at h
  · cases h
    exact ⟨fun _ _ => rfl, fun j hj => by cases hj⟩
  · cases h

theorem sigInv_step {T : Sorts} (o : Oracle T) (s s' : State T) (i : Instr T)
    (hs : SigInv o s) (h : step o s i = .ok s') : SigInv o s' := by
  obtain ⟨h1, h2⟩ := hs
  cases i with
  | addKey c sg idx raw =>
    obtain ⟨-, -, hf, hi, k, -, -, -, rfl⟩ := step_addKey_ok h
    have hz := h1 hf
    exact ⟨fun _ => hz, fun j hj => by rw [hz j] at hj; cases hj⟩
  | finalize c sg =>
    obtain ⟨-, -, hf, -, -, rfl⟩ := step_finalize_ok h
    exact ⟨fun hf' => (by cases hf'), h2⟩
  | propose hash idx σ =>
    obtain ⟨hf, hi, -, -, hv, hc⟩ := step_propose_ok h
    rcases hc with ⟨-, hph, -, rfl⟩ | ⟨-, rfl⟩
    · refine ⟨fun hf' => by simp [hf] at hf', fun j hj => ?_⟩
      by_cases hji : j = ⟨idx, hi⟩
      · subst hji; exact ⟨σ, by rw [hph]; exact hv⟩
      · have : s.approvals j = true := by simpa [setBit, hji] using hj
        exact h2 j this
    · refine ⟨fun hf' => by simp [hf] at hf', fun j hj => ?_⟩
      have hji : j = ⟨idx, hi⟩ := by simpa [onlyBit] using hj
      subst hji; exact ⟨σ, hv⟩
  | approve idx σ =>
    obtain ⟨hf, -, hi, -, -, -, hv, rfl⟩ := step_approve_ok h
    refine ⟨fun hf' => by simp [hf] at hf', fun j hj => ?_⟩
    by_cases hji : j = ⟨idx, hi⟩
    · subst hji; exact ⟨σ, hv⟩
    · have : s.approvals j = true := by simpa [setBit, hji] using hj
      exact h2 j this
  | execute b c =>
    obtain ⟨-, -, -, -, -, hr⟩ := step_execute_ok h
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok hr
    exact ⟨fun _ _ => rfl, fun j hj => by cases hj⟩
  | executeWithSigs es b c =>
    obtain ⟨-, -, -, -, -, hr⟩ := step_executeWithSigs_ok h
    obtain ⟨ks, t, -, rfl⟩ := runAction_ok hr
    exact ⟨fun _ _ => rfl, fun j hj => by cases hj⟩

theorem sigInv_reachable {T : Sorts} (o : Oracle T) (s : State T) (hr : Reachable o s) :
    SigInv o s := by
  obtain ⟨a, t, n, zk, zh, s0, tr, hi, rfl⟩ := hr
  exact runs_preserves (SigInv o) o (fun s s' i hs h => sigInv_step o s s' i hs h) tr s0
    (sigInv_init o a t n zk zh s0 hi)

end B003

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  obtain ⟨-, -, hh, q, hn, hq, hmem⟩ := I1_execute_needs_quorum o s s' action ctx h
  have hinv := (B003.sigInv_reachable o s hr).2
  refine ⟨q, hn, hq, fun i hi => ?_⟩
  obtain ⟨ha, hp, hk⟩ := hmem i hi
  refine ⟨hp, hk, ?_⟩
  rw [hh]
  exact hinv i ha
