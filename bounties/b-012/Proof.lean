import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have skip0 : ∀ (c : Ptr) (s : SvmState), Input.skipAccounts c 0 s = .ok c s := by
    intro c s
    rw [Input.skipAccounts]
    rfl
  unfold SolanaM.runEntry at accepted
  by_cases count : state.readU64 input = 2
  · have nc : ∃ p, AccountView.nextCursor authority state = .ok p state := by
      unfold AccountView.nextCursor
      simp only [Bind.bind, SolanaM.bind, rawLoadU8, rawLoadU64]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨after, hn⟩ := nc
    simp [entrypoint, Input.parse2, Input.numAccounts, Bind.bind, SolanaM.bind, SolanaM.require,
        rawLoadU64, second, count, hn, SolanaM.pure, Pure.pure, skip0] at accepted
    have pk : ∀ p1 p2 : Ptr, pubkeyEq p1 p2 state =
        .ok (decide (readPubkey state p1 = readPubkey state p2)) state := fun p1 p2 =>
      (pubkeyEq_ok_iff p1 p2 _ state state).mpr ⟨rfl, rfl⟩
    simp only [AccountView.requireNonDup, AccountView.requireWritable, AccountView.requireSigner,
      AccountView.isSigner, AccountView.isWritable, rawLoadU8, Bind.bind, SolanaM.bind, SolanaM.require,
      Pure.pure, requireKeyEq, AccountView.dataLen, rawLoadU64, loadU64] at accepted
    by_cases c1 : state.readU64 after ≠ 24
    · simp [c1, SolanaM.fail, Err.invalidInstructionData] at accepted
    have c1 := Decidable.of_not_not c1
    by_cases c2 : state.readU8 (Input.firstAccount input) ≠ ABI.nonDupMarker
    · simp [c1, c2, SolanaM.pure, SolanaM.fail, Err.invalidAccountData] at accepted
    have c2 := Decidable.of_not_not c2
    by_cases c3 : state.readU8 authority ≠ ABI.nonDupMarker
    · simp [c1, c2, c3, SolanaM.pure, SolanaM.fail, Err.invalidAccountData] at accepted
    have c3 := Decidable.of_not_not c3
    by_cases c4 : state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) = 0
    · simp [c1, c2, c3, c4, SolanaM.pure, SolanaM.fail, Err.invalidAccountData] at accepted
    by_cases sig : state.readU8 (authority + ABI.accIsSignerOffset) = 0
    · simp [c1, c2, c3, c4, sig, SolanaM.pure, SolanaM.fail, Err.missingRequiredSignature] at accepted
    refine ⟨sig, ?_⟩
    apply Decidable.byContradiction
    intro key
    by_cases c5 : readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) ≠
        readPubkey state (after + 8 + state.readU64 after)
    · rw [c1] at c5
      simp [c1, c2, c3, c4, sig, c5, pk, SolanaM.pure, SolanaM.fail, Err.illegalOwner] at accepted
    have c5 := Decidable.of_not_not c5
    by_cases c6 : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) ≠ quotaSize
    · simp [c1, c2, c3, c4, sig, c5, c6, pk, SolanaM.pure, SolanaM.fail, Err.invalidAccountData] at accepted
    have c6 := Decidable.of_not_not c6
    simp [c1, c2, c3, c4, sig, c5, c6, pk, SolanaM.pure, SolanaM.fail] at accepted
    by_cases o1 : state.readU64 (after + 8) = 1
    · have rej := initializeQuotaRejectsInitialized (Input.firstAccount input) authority
        (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16)) state (by rw [initialized]; decide)
      simp only [o1, ↓reduceIte] at accepted
      unfold SolanaM.runEntry at rej
      rw [accepted] at rej
      exact rej.1 rfl
    by_cases o2 : state.readU64 (after + 8) = 2
    · have init'' : state.readU64 (Input.firstAccount input + ABI.accDataOffset) = 1 := initialized
      have key' := key
      simp only [AccountView.dataPtr] at key'
      simp [o1, o2, reserveQuota, AccountView.readDataU64, rawLoadU64, Bind.bind, SolanaM.bind,
        SolanaM.require, SolanaM.pure, SolanaM.fail, requireKeyEq, pk, init'', key, key',
        Err.incorrectProgramId] at accepted
    · simp [o1, o2, SolanaM.fail, Err.invalidInstructionData] at accepted
  · simp [entrypoint, Input.numAccounts, Bind.bind, SolanaM.bind, SolanaM.require,
      rawLoadU64, count, SolanaM.fail, Err.invalidArgument] at accepted
