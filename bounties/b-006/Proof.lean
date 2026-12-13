import ProtectedTransfer

namespace B006
open LeanSVM

theorem u64_eq_of_toNat {a : UInt64} {n : Nat} (h : a.toNat = n) (hn : n < 2 ^ 64) : a = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp; rw [h]
  first | exact (UInt64.toNat_ofNat_of_lt hn).symm | exact (Nat.mod_eq_of_lt hn).symm | (simp; omega)

theorem byte_of_readU64 (s : SvmState) (a j : UInt64) (hj : j < 8) :
    (s.readU64 a >>> (8 * j)).toUInt8 = s.mem (a + j) := by
  have hj' : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hj
  have hc : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨ j.toNat = 5 ∨
      j.toNat = 6 ∨ j.toNat = 7 := by omega
  rcases hc with h | h | h | h | h | h | h | h <;> rw [u64_eq_of_toNat h (by omega)] <;>
  · apply UInt8.toBitVec_inj.mp
    simp only [SvmState.readU64, SvmState.readU32, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
      UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or,
      UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32]
    ext i hi
    simp [BitVec.getElem_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, UInt64.add_assoc]
    all_goals
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := (by omega)
      all_goals simp [BitVec.getLsbD_eq_getElem]

theorem bytes_of_word (s : SvmState) (a b : UInt64) (h : s.readU64 a = s.readU64 b) (j : UInt64) (hj : j < 8) :
    s.mem (a + j) = s.mem (b + j) := by
  rw [← byte_of_readU64 s a j hj, ← byte_of_readU64 s b j hj, h]

theorem pubkeyEq_true (p1 p2 : Ptr) (s s' : SvmState) (h : pubkeyEq p1 p2 s = .ok true s') :
    s' = s ∧ s.readU64 p1 = s.readU64 p2 ∧ s.readU64 (p1 + 8) = s.readU64 (p2 + 8) ∧
      s.readU64 (p1 + 16) = s.readU64 (p2 + 16) ∧ s.readU64 (p1 + 24) = s.readU64 (p2 + 24) := by
  unfold pubkeyEq at h
  simp only [bind, SolanaM.bind, rawLoadU64, pure, SolanaM.pure] at h
  split at h
  · cases h
  · rename_i h0
    simp only [SolanaM.bind, rawLoadU64] at h
    split at h
    · cases h
    · rename_i h1
      simp only [SolanaM.bind, rawLoadU64] at h
      split at h
      · cases h
      · rename_i h2
        simp only [SolanaM.bind, rawLoadU64, SolanaM.pure] at h
        injection h with h3 hs
        simp at h0 h1 h2 h3
        exact ⟨hs.symm, h0, h1, h2, h3⟩

theorem sub_lt8 (k c : UInt64) (hc : c.toNat ≤ k.toNat) (hk : k.toNat < c.toNat + 8) : k - c < 8 := by
  apply UInt64.lt_iff_toNat_lt.mpr
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hc)]
  simp; omega

theorem split_add (p k c : UInt64) : p + k = p + c + (k - c) := by
  rw [UInt64.add_assoc]
  first | rw [UInt64.add_comm c, UInt64.sub_add_cancel] | simp | (congr 1; apply UInt64.toBitVec_inj.mp; simp)

theorem pk_bytes (p1 p2 : Ptr) (s s' : SvmState) (h : pubkeyEq p1 p2 s = .ok true s') :
    s' = s ∧ ∀ k : UInt64, k < 32 → s.readU8 (p1 + k) = s.readU8 (p2 + k) := by
  obtain ⟨hs, w0, w1, w2, w3⟩ := pubkeyEq_true p1 p2 s s' h
  refine ⟨hs, fun k hk => ?_⟩
  have hk' : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
  simp only [SvmState.readU8]
  by_cases a : k.toNat < 8
  · exact bytes_of_word s p1 p2 w0 k (UInt64.lt_iff_toNat_lt.mpr (by simpa using a))
  by_cases b : k.toNat < 16
  · rw [split_add p1 k 8, split_add p2 k 8]
    exact bytes_of_word s _ _ w1 _ (sub_lt8 k 8 (by simp; omega) (by simp; omega))
  by_cases c : k.toNat < 24
  · rw [split_add p1 k 16, split_add p2 k 16]
    exact bytes_of_word s _ _ w2 _ (sub_lt8 k 16 (by simp; omega) (by simp; omega))
  · rw [split_add p1 k 24, split_add p2 k 24]
    exact bytes_of_word s _ _ w3 _ (sub_lt8 k 24 (by simp; omega) (by simp; omega))


open LeanSVM ProtectedTransfer ProtectedTransfer.Verify in
theorem pubkeyEq_state (p1 p2 : Ptr) (s s' : SvmState) (b : Bool) (h : pubkeyEq p1 p2 s = .ok b s') : s' = s := by
  unfold pubkeyEq at h
  simp only [bind, SolanaM.bind, rawLoadU64, pure, SolanaM.pure] at h
  split at h
  · injection h with _ h; exact h.symm
  · simp only [SolanaM.bind, rawLoadU64] at h
    split at h
    · injection h with _ h; exact h.symm
    · simp only [SolanaM.bind, rawLoadU64] at h
      split at h
      · injection h with _ h; exact h.symm
      · simp only [SolanaM.bind, rawLoadU64, SolanaM.pure] at h
        injection h with _ h; exact h.symm

open LeanSVM ProtectedTransfer ProtectedTransfer.Verify in
theorem cv_state (vault progId : Ptr) (s t : SvmState) (u : Unit)
    (hcv : (do
        AccountView.requireNonDup vault
        SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
        SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
        SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic) Err.uninitializedAccount
        : SolanaM Unit) s = .ok u t) : t = s := by
  obtain ⟨_, t1, e1, hcv⟩ := bind_ok hcv
  have q1 := ((AccountView.requireNonDup_ok_iff _ _ _ _).mp e1).2
  obtain ⟨_, t2, e2, hcv⟩ := bind_ok hcv
  injection e2 with _ q2
  obtain ⟨_, t3, e3, hcv⟩ := bind_ok hcv
  have q3 := (require_ok e3).2
  obtain ⟨_, t4, e4, hcv⟩ := bind_ok hcv
  have q4 := pubkeyEq_state _ _ _ _ _ e4
  obtain ⟨_, t5, e5, hcv⟩ := bind_ok hcv
  have q5 := (require_ok e5).2
  obtain ⟨_, t6, e6, hcv⟩ := bind_ok hcv
  injection e6 with _ q6
  obtain ⟨_, t7, e7, hcv⟩ := bind_ok hcv
  have q7 := (require_ok e7).2
  obtain ⟨_, t8, e8, hcv⟩ := bind_ok hcv
  injection e8 with _ q8
  have q9 := (require_ok hcv).2
  subst_vars
  rfl

open LeanSVM ProtectedTransfer ProtectedTransfer.Verify in
theorem settle_key (vault sender : Ptr) (op : UInt8) (ok : Bool) (s t : SvmState)
    (hop : op = opCancel ∨ op = opReclaim)
    (h : (do
        let now ← (do
          let buf ← stackAlloc 40
          let rc ← getClock buf
          SolanaM.require (rc == 0) Err.unsupportedSysvar
          loadU64 buf 32 : SolanaM UInt64)
        let releaseAt ← AccountView.readDataU64 vault offRelAt
        let amount ← AccountView.readDataU64 vault offAmount
        let lam ← AccountView.lamports vault
        let (r, sd) ← payoutStep op ok now releaseAt amount lam
        AccountView.writeDataU64 vault offMagic 0
        AccountView.setLamports vault 0
        (do
          let bal ← AccountView.lamports sender
          let nb ← checkedAdd64 bal r
          AccountView.setLamports sender nb : SolanaM Unit)
        (do
          let bal ← AccountView.lamports sender
          let nb ← checkedAdd64 bal sd
          AccountView.setLamports sender nb : SolanaM Unit)
        : SolanaM Unit) s = .ok () t) : ok = true := by
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, hpay, _⟩ := bind_ok h
  rcases hop with rfl | rfl
  · exact (cancel_requires_sender hpay).1
  · exact (reclaim_requires_sender_and_delay hpay).1

open LeanSVM ProtectedTransfer ProtectedTransfer.Verify in
theorem cancel_core (sender progId : Ptr) (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) = s.readU8 (AccountView.keyPtr sender + k) := by
  unfold cancel at h
  obtain ⟨vault, s1, hv, h1⟩ := bind_ok h
  have hv' := AccountView.nextCursor_exact sender s
  rw [hv] at hv'
  injection hv' with _ e1
  rw [e1] at h1 hv
  obtain ⟨_, s2, hnd, h2⟩ := bind_ok h1
  have e2 := ((AccountView.requireNonDup_ok_iff _ _ _ _).mp hnd).2
  rw [e2] at h2
  obtain ⟨_, s3, hcv, h3⟩ := bind_ok h2
  have e3 := cv_state vault progId _ _ _ hcv
  rw [e3] at h3
  obtain ⟨_, s4, hw, h4⟩ := bind_ok h3
  injection hw with _ e4
  rw [← e4] at h4
  obtain ⟨_, s5, hreq, h5⟩ := bind_ok h4
  have e5 := (require_ok hreq).2
  rw [e5] at h5
  obtain ⟨isS, s6, hpk, h6⟩ := bind_ok h5
  have e6 := pubkeyEq_state _ _ _ _ _ hpk
  rw [e6] at h6
  obtain ⟨sg, s7, hsg, h7⟩ := bind_ok h6
  injection hsg with hsg e7
  rw [← e7] at h7
  have key : (isS && sg) = true := settle_key vault sender op _ _ _ hop h7
  rw [Bool.and_eq_true] at key
  obtain ⟨hisS, hsgT⟩ := key
  rw [hisS] at hpk
  refine ⟨?_, vault, hv, (pk_bytes _ _ _ _ hpk).2⟩
  rw [hsgT] at hsg
  intro hz
  simp [SvmState.readU8] at hsg
  exact hsg hz

end B006

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  exact B006.cancel_core sender progId op s s' hop h
