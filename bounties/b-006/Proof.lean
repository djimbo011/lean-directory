import ProtectedTransfer

namespace LBb006

open LeanSVM
open ProtectedTransfer

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  simp only [Bind.bind, SolanaM.bind] at h
  cases hm : m s with
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩
  | err c s1 => rw [hm] at h; cases h

theorem pure_ok {α : Type} {a b : α} {s s' : SvmState}
    (h : (pure a : SolanaM α) s = .ok b s') : a = b ∧ s' = s := by
  simp only [Pure.pure, SolanaM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

theorem require_ok {c : Bool} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : SolanaM.require c e s = .ok u s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  by_cases hc : c = true
  · simp only [hc, ite_true, SolanaM.pure] at h
    cases h; exact ⟨hc, rfl⟩
  · simp only [hc] at h
    cases h

theorem rawLoadU8_ok {p : Ptr} {s s' : SvmState} {v : UInt8}
    (h : rawLoadU8 p s = .ok v s') : v = s.readU8 p ∧ s' = s := by
  unfold rawLoadU8 at h
  cases h
  exact ⟨rfl, rfl⟩

theorem rawLoadU64_ok {p : Ptr} {s s' : SvmState} {v : UInt64}
    (h : rawLoadU64 p s = .ok v s') : v = s.readU64 p ∧ s' = s := by
  unfold rawLoadU64 at h
  cases h
  exact ⟨rfl, rfl⟩

theorem rawLoadU64_bind_ok {α : Type} {p : Ptr} {f : UInt64 → SolanaM α} {r : α}
    {s s' : SvmState} (h : (rawLoadU64 p >>= f) s = .ok r s') :
    f (s.readU64 p) s = .ok r s' := by
  obtain ⟨a, s1, hx, hf⟩ := bind_ok h
  obtain ⟨hv, hs1⟩ := rawLoadU64_ok hx
  rw [hv, hs1] at hf
  exact hf

theorem bne_false_eq {a b : UInt64} (h : (a != b) = false) : a = b := by
  have h' : (a == b) = true := by
    cases hx : (a == b) with
    | true => rfl
    | false => simp [bne, hx] at h
  exact beq_iff_eq.mp h'

theorem isSigner_ok (acc : AccountView) (s s' : SvmState) (b : Bool)
    (h : AccountView.isSigner acc s = .ok b s') :
    s' = s ∧ b = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) := by
  unfold AccountView.isSigner at h
  obtain ⟨x, s1, hx, hp⟩ := bind_ok h
  obtain ⟨hv, hs1⟩ := rawLoadU8_ok hx
  obtain ⟨hb, hs'⟩ := pure_ok hp
  refine ⟨hs'.trans hs1, ?_⟩
  rw [← hb, hv]

theorem isWritable_ok (acc : AccountView) (s s' : SvmState) (b : Bool)
    (h : AccountView.isWritable acc s = .ok b s') :
    s' = s ∧ b = (s.readU8 (acc + ABI.accIsWritableOffset) != 0) := by
  unfold AccountView.isWritable at h
  obtain ⟨x, s1, hx, hp⟩ := bind_ok h
  obtain ⟨hv, hs1⟩ := rawLoadU8_ok hx
  obtain ⟨hb, hs'⟩ := pure_ok hp
  refine ⟨hs'.trans hs1, ?_⟩
  rw [← hb, hv]

theorem pubkeyEq_ok (p1 p2 : Ptr) (s s' : SvmState) (b : Bool)
    (h : pubkeyEq p1 p2 s = .ok b s') :
    s' = s ∧ (b = true → s.readU64 p1 = s.readU64 p2 ∧
                 s.readU64 (p1 + 8) = s.readU64 (p2 + 8) ∧
                 s.readU64 (p1 + 16) = s.readU64 (p2 + 16) ∧
                 s.readU64 (p1 + 24) = s.readU64 (p2 + 24)) := by
  unfold pubkeyEq at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure, rawLoadU64] at h
  by_cases h0 : (s.readU64 p1 != s.readU64 p2) = true
  · simp only [h0, ite_true, SolanaM.pure] at h
    cases h
    exact ⟨rfl, fun hb => by cases hb⟩
  · have h0b : (s.readU64 p1 != s.readU64 p2) = false := by
      cases hv : (s.readU64 p1 != s.readU64 p2) <;> simp_all
    simp only [h0b, Bool.false_eq_true, ite_false] at h
    have ha := rawLoadU64_bind_ok h
    have hb1 := rawLoadU64_bind_ok ha
    by_cases h1 : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = true
    · simp only [h1, ite_true, SolanaM.pure] at hb1
      cases hb1
      exact ⟨rfl, fun hb => by cases hb⟩
    · have h1b : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) = false := by
        cases hv : (s.readU64 (p1 + 8) != s.readU64 (p2 + 8)) <;> simp_all
      simp only [h1b, Bool.false_eq_true, ite_false] at hb1
      have ha2 := rawLoadU64_bind_ok hb1
      have hb2 := rawLoadU64_bind_ok ha2
      by_cases h2 : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = true
      · simp only [h2, ite_true, SolanaM.pure] at hb2
        cases hb2
        exact ⟨rfl, fun hb => by cases hb⟩
      · have h2b : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) = false := by
          cases hv : (s.readU64 (p1 + 16) != s.readU64 (p2 + 16)) <;> simp_all
        simp only [h2b, Bool.false_eq_true, ite_false] at hb2
        have ha3 := rawLoadU64_bind_ok hb2
        have hb3 := rawLoadU64_bind_ok ha3
        obtain ⟨hb, hs'⟩ := pure_ok hb3
        refine ⟨hs', ?_⟩
        intro hbtrue
        have heq3 : s.readU64 (p1 + 24) = s.readU64 (p2 + 24) := by
          have h3 : (s.readU64 (p1 + 24) == s.readU64 (p2 + 24)) = true := by
            rw [hb]; exact hbtrue
          exact beq_iff_eq.mp h3
        exact ⟨bne_false_eq h0b, bne_false_eq h1b, bne_false_eq h2b, heq3⟩

theorem readU8_eq_readU32_byte_nat (s : SvmState) (a : UInt64) (i : Nat) (hi : i < 4) :
    s.readU8 (a + UInt64.ofNat i) = (s.readU32 a >>> UInt32.ofNat (8 * i)).toUInt8 := by
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · unfold SvmState.readU8 SvmState.readU32
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
      BitVec.getLsbD_setWidth]
    simp [hj, show j < 16 by omega, show j < 24 by omega, show j < 32 by omega]
  · unfold SvmState.readU8 SvmState.readU32
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
      BitVec.getLsbD_setWidth]
    simp [hj, show 8 + j < 16 by omega, show 8 + j < 24 by omega, show 8 + j < 32 by omega,
      show ¬ (8 + j < 8) by omega]
  · unfold SvmState.readU8 SvmState.readU32
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
      BitVec.getLsbD_setWidth]
    have hg0 : (s.mem a).toBitVec.getLsbD (16 + j) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have hg1 : (s.mem (a + 1)).toBitVec.getLsbD (16 + j - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hj, show 16 + j < 24 by omega, show 16 + j < 32 by omega,
      show ¬ (16 + j < 16) by omega, show ¬ (16 + j < 8) by omega,
      hg0, hg1]
  · unfold SvmState.readU8 SvmState.readU32
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
      BitVec.getLsbD_setWidth]
    have hg0 : (s.mem a).toBitVec.getLsbD (24 + j) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have hg1 : (s.mem (a + 1)).toBitVec.getLsbD (24 + j - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have hg2 : (s.mem (a + 2)).toBitVec.getLsbD (24 + j - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hj, show 24 + j < 32 by omega, show ¬ (24 + j < 24) by omega,
      show ¬ (24 + j < 16) by omega, show ¬ (24 + j < 8) by omega,
      hg0, hg1, hg2]

theorem u64_low_shift_byte (v : UInt64) (j : Nat) (hj : j + 8 ≤ 32) :
    (v >>> UInt64.ofNat j).toUInt8 = (v.toUInt32 >>> UInt32.ofNat j).toUInt8 := by
  have h64 : j % 64 = j := Nat.mod_eq_of_lt (by omega)
  have h32 : j % 32 = j := Nat.mod_eq_of_lt (by omega)
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth]
  simp [hb, h64, h32, show j + b < 32 by omega]

theorem u64_high_shift_byte (v : UInt64) (j : Nat) (hj : j + 8 ≤ 32) :
    (v >>> UInt64.ofNat (32 + j)).toUInt8 =
      ((v >>> 32).toUInt32 >>> UInt32.ofNat j).toUInt8 := by
  have h64 : (32 + j) % 64 = 32 + j := Nat.mod_eq_of_lt (by omega)
  have h32 : j % 32 = j := Nat.mod_eq_of_lt (by omega)
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.getLsbD_setWidth]
  simp [hb, h64, h32, show j + b < 32 by omega, show 32 + j + b = 32 + (j + b) by omega]

theorem readU64_low (s : SvmState) (a : UInt64) :
    (s.readU64 a).toUInt32 = s.readU32 a := by
  unfold SvmState.readU64
  dsimp only
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt32.toBitVec_toUInt64, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  simp [hb, show b < 64 by omega]

theorem readU64_high (s : SvmState) (a : UInt64) :
    (s.readU64 a >>> 32).toUInt32 = s.readU32 (a + 4) := by
  unfold SvmState.readU64
  dsimp only
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, UInt32.toBitVec_toUInt64, BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth]
  simp [hb, show b < 64 by omega, show 32 + b < 64 by omega, show ¬ (32 + b < 32) by omega]

theorem readU8_eq_readU64_byte_nat (s : SvmState) (a : UInt64) (i : Nat) (hi : i < 8) :
    s.readU8 (a + UInt64.ofNat i) =
      (s.readU64 a >>> UInt64.ofNat (8 * i)).toUInt8 := by
  by_cases h4 : i < 4
  · rw [readU8_eq_readU32_byte_nat s a i h4]
    have hlow := u64_low_shift_byte (s.readU64 a) (8 * i) (by omega)
    rw [hlow, readU64_low s a]
  · have hi4 : 4 ≤ i := by omega
    let j := i - 4
    have hj : j < 4 := by omega
    have hij : i = 4 + j := by omega
    have h := readU8_eq_readU32_byte_nat s (a + 4) j hj
    have hidx : a + UInt64.ofNat i = (a + 4) + UInt64.ofNat j := by
      rw [hij, UInt64.ofNat_add]
      have h4u : UInt64.ofNat 4 = (4 : UInt64) := rfl
      rw [h4u, UInt64.add_assoc]
    have h8i : 8 * i = 32 + 8 * j := by omega
    rw [hidx, h, h8i]
    have hhigh := u64_high_shift_byte (s.readU64 a) (8 * j) (by omega)
    rw [hhigh, readU64_high s a]

theorem readU8_eq_readU64_byte (s : SvmState) (a k : UInt64) (hk : k < 8) :
    s.readU8 (a + k) = (s.readU64 a >>> UInt64.ofNat (8 * k.toNat)).toUInt8 := by
  have hk' : k.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hk
  have h := readU8_eq_readU64_byte_nat s a k.toNat hk'
  rwa [UInt64.ofNat_toNat] at h

theorem readU64_bytes_eq (s : SvmState) (a b : UInt64)
    (h : s.readU64 a = s.readU64 b) :
    ∀ k : UInt64, k < 8 → s.readU8 (a + k) = s.readU8 (b + k) := by
  intro k hk
  rw [readU8_eq_readU64_byte s a k hk, readU8_eq_readU64_byte s b k hk, h]

theorem u64_add_sub_cancel (a c k : UInt64) (hc : c ≤ k) :
    a + k = (a + c) + (k - c) := by
  have hck : c + (k - c) = k := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ hc]
    have hc' := UInt64.le_iff_toNat_le.mp hc
    have hklt := k.toNat_lt
    have : c.toNat + (k.toNat - c.toNat) = k.toNat := by omega
    rw [this, Nat.mod_eq_of_lt hklt]
  calc
    a + k = a + (c + (k - c)) := by rw [hck]
    _ = (a + c) + (k - c) := (UInt64.add_assoc a c (k - c)).symm

theorem pubkeyEq_true_bytes (p1 p2 : Ptr) (s s' : SvmState)
    (h : pubkeyEq p1 p2 s = .ok true s') :
    s' = s ∧ ∀ k : UInt64, k < 32 → s.readU8 (p1 + k) = s.readU8 (p2 + k) := by
  obtain ⟨hs', hwords⟩ := pubkeyEq_ok p1 p2 s s' true h
  obtain ⟨h0, h1, h2, h3⟩ := hwords rfl
  refine ⟨hs', ?_⟩
  intro k hk
  by_cases hk8 : k < 8
  · exact readU64_bytes_eq s p1 p2 h0 k hk8
  · have hkge8 : (8 : UInt64) ≤ k := Nat.not_lt.mp hk8
    by_cases hk16 : k < 16
    · let j := k - 8
      have h8 : (8 : UInt64).toNat = 8 := by decide
      have hj : j < 8 := by
        have hklt : k.toNat < 16 := by
          have := UInt64.lt_iff_toNat_lt.mp hk16
          simpa using this
        have hge : 8 ≤ k.toNat := by
          have := UInt64.le_iff_toNat_le.mp hkge8
          simpa [h8] using this
        have hjnat : j.toNat = k.toNat - 8 := by
          dsimp [j]
          rw [UInt64.toNat_sub_of_le _ _ hkge8, h8]
        rw [UInt64.lt_iff_toNat_lt, hjnat, h8]
        omega
      have e1 : p1 + k = (p1 + 8) + j := u64_add_sub_cancel p1 8 k hkge8
      have e2 : p2 + k = (p2 + 8) + j := u64_add_sub_cancel p2 8 k hkge8
      rw [e1, e2]
      exact readU64_bytes_eq s (p1 + 8) (p2 + 8) h1 j hj
    · have hkge16 : (16 : UInt64) ≤ k := Nat.not_lt.mp hk16
      by_cases hk24 : k < 24
      · let j := k - 16
        have h16 : (16 : UInt64).toNat = 16 := by decide
        have hj : j < 8 := by
          have hklt : k.toNat < 24 := by
            have := UInt64.lt_iff_toNat_lt.mp hk24
            simpa using this
          have hge : 16 ≤ k.toNat := by
            have := UInt64.le_iff_toNat_le.mp hkge16
            simpa [h16] using this
          have hjnat : j.toNat = k.toNat - 16 := by
            dsimp [j]
            rw [UInt64.toNat_sub_of_le _ _ hkge16, h16]
          rw [UInt64.lt_iff_toNat_lt, hjnat]
          have h8 : (8 : UInt64).toNat = 8 := by decide
          rw [h8]
          omega
        have e1 : p1 + k = (p1 + 16) + j := u64_add_sub_cancel p1 16 k hkge16
        have e2 : p2 + k = (p2 + 16) + j := u64_add_sub_cancel p2 16 k hkge16
        rw [e1, e2]
        exact readU64_bytes_eq s (p1 + 16) (p2 + 16) h2 j hj
      · have hkge24 : (24 : UInt64) ≤ k := Nat.not_lt.mp hk24
        let j := k - 24
        have h24 : (24 : UInt64).toNat = 24 := by decide
        have hj : j < 8 := by
          have hklt : k.toNat < 32 := by
            have := UInt64.lt_iff_toNat_lt.mp hk
            simpa using this
          have hge : 24 ≤ k.toNat := by
            have := UInt64.le_iff_toNat_le.mp hkge24
            simpa [h24] using this
          have hjnat : j.toNat = k.toNat - 24 := by
            dsimp [j]
            rw [UInt64.toNat_sub_of_le _ _ hkge24, h24]
          rw [UInt64.lt_iff_toNat_lt, hjnat]
          have h8 : (8 : UInt64).toNat = 8 := by decide
          rw [h8]
          omega
        have e1 : p1 + k = (p1 + 24) + j := u64_add_sub_cancel p1 24 k hkge24
        have e2 : p2 + k = (p2 + 24) + j := u64_add_sub_cancel p2 24 k hkge24
        rw [e1, e2]
        exact readU64_bytes_eq s (p1 + 24) (p2 + 24) h3 j hj

def myReadUnixTime : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  loadU64 buf 32

def myCredit (acc : AccountView) (amt : UInt64) : SolanaM Unit := do
  let bal ← AccountView.lamports acc
  let nb ← checkedAdd64 bal amt
  AccountView.setLamports acc nb

def myCheckVault (vault : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup vault
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == vSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 vault offMagic) == magic) Err.uninitializedAccount

def mySettle (vault toRecip toSender : AccountView) (op : UInt8) (senderOk : Bool) :
    SolanaM Unit := do
  let now ← myReadUnixTime
  let releaseAt ← AccountView.readDataU64 vault offRelAt
  let amount ← AccountView.readDataU64 vault offAmount
  let lam ← AccountView.lamports vault
  let (r, s) ← payoutStep op senderOk now releaseAt amount lam
  AccountView.writeDataU64 vault offMagic 0
  AccountView.setLamports vault 0
  myCredit toRecip r
  myCredit toSender s

def myCancel (sender : AccountView) (progId : Ptr) (op : UInt8) : SolanaM Unit := do
  let vault ← AccountView.nextCursor sender
  AccountView.requireNonDup sender
  myCheckVault vault progId
  SolanaM.require (← AccountView.isWritable sender) Err.invalidAccountData
  let isSender ← pubkeyEq (AccountView.dataPtr vault + offSender) (AccountView.keyPtr sender)
  let signed ← AccountView.isSigner sender
  mySettle vault sender sender op (isSender && signed)

theorem myCancel_eq (sender : AccountView) (progId : Ptr) (op : UInt8) :
    ProtectedTransfer.cancel sender progId op = myCancel sender progId op := by
  rfl

theorem requireNonDup_pure (acc : AccountView) (err : UInt64) {s s' : SvmState}
    (h : AccountView.requireNonDup acc err s = .ok () s') : s' = s :=
  ((AccountView.requireNonDup_ok_iff acc err s s').mp h).2

theorem dataLen_pure (acc : AccountView) {v : UInt64} {s s' : SvmState}
    (h : AccountView.dataLen acc s = .ok v s') : s' = s := by
  unfold AccountView.dataLen at h
  exact (rawLoadU64_ok h).2

theorem readDataU64_pure (acc : AccountView) (off : UInt64) {v : UInt64} {s s' : SvmState}
    (h : AccountView.readDataU64 acc off s = .ok v s') : s' = s := by
  unfold AccountView.readDataU64 at h
  exact (rawLoadU64_ok h).2

theorem nextCursor_pure {acc v : AccountView} {s s' : SvmState}
    (h : AccountView.nextCursor acc s = .ok v s') : s' = s := by
  rw [AccountView.nextCursor_exact] at h
  cases h
  rfl

theorem checkVault_pure (vault : AccountView) (progId : Ptr) {s s' : SvmState}
    (h : myCheckVault vault progId s = .ok () s') : s' = s := by
  unfold myCheckVault at h
  obtain ⟨u1, s1, h1, h2⟩ := bind_ok h
  have e1 : s1 = s := requireNonDup_pure vault _ h1
  subst s1
  obtain ⟨b1, s2, h3, h4⟩ := bind_ok h2
  have e2 : s2 = s := (isWritable_ok vault s s2 b1 h3).1
  subst s2
  obtain ⟨u2, s3, h5, h6⟩ := bind_ok h4
  have e3 : s3 = s := (require_ok h5).2
  subst s3
  obtain ⟨b2, s4, h7, h8⟩ := bind_ok h6
  have e4 : s4 = s := (pubkeyEq_ok _ _ s s4 b2 h7).1
  subst s4
  obtain ⟨u3, s5, h9, h10⟩ := bind_ok h8
  have e5 : s5 = s := (require_ok h9).2
  subst s5
  obtain ⟨d, s6, h11, h12⟩ := bind_ok h10
  have e6 : s6 = s := dataLen_pure vault h11
  subst s6
  obtain ⟨u4, s7, h13, h14⟩ := bind_ok h12
  have e7 : s7 = s := (require_ok h13).2
  subst s7
  obtain ⟨m, s8, h15, h16⟩ := bind_ok h14
  have e8 : s8 = s := readDataU64_pure vault offMagic h15
  subst s8
  exact (require_ok h16).2

theorem mySettle_senderOk (vault toRecip toSender : AccountView) (op : UInt8) (senderOk : Bool)
    (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : mySettle vault toRecip toSender op senderOk s = .ok () s') : senderOk = true := by
  unfold mySettle at h
  obtain ⟨now, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rel, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨amt, s5, h5, h6⟩ := bind_ok h4
  obtain ⟨lam, s6, h7, h8⟩ := bind_ok h6
  obtain ⟨p, s7, h9, h10⟩ := bind_ok h8
  obtain ⟨r, sd⟩ := p
  rcases hop with hc | hq
  · rw [hc] at h9
    exact (ProtectedTransfer.Verify.cancel_requires_sender h9).1
  · rw [hq] at h9
    exact (ProtectedTransfer.Verify.reclaim_requires_sender_and_delay h9).1

end LBb006

open LeanSVM in
theorem ProtectedTransfer.cancel_ok_only_if_stored_sender_signed (sender progId : Ptr)
    (op : UInt8) (s s' : SvmState) (hop : op = opCancel ∨ op = opReclaim)
    (h : cancel sender progId op s = .ok () s') :
    s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 ∧
    ∃ vault : Ptr, AccountView.nextCursor sender s = .ok vault s ∧
      ∀ k : UInt64, k < 32 →
        s.readU8 (AccountView.dataPtr vault + offSender + k) =
          s.readU8 (AccountView.keyPtr sender + k) := by
  have h' : LBb006.myCancel sender progId op s = .ok () s' := by
    rw [← LBb006.myCancel_eq]
    exact h
  unfold LBb006.myCancel at h'
  obtain ⟨vault, s1, hnc, h2⟩ := LBb006.bind_ok h'
  have hs1 : s1 = s := LBb006.nextCursor_pure hnc
  subst s1
  obtain ⟨u1, s2, hnd, h3⟩ := LBb006.bind_ok h2
  have hs2 : s2 = s := LBb006.requireNonDup_pure sender _ hnd
  subst s2
  obtain ⟨u2, s3, hcv, h4⟩ := LBb006.bind_ok h3
  have hs3 : s3 = s := LBb006.checkVault_pure vault progId hcv
  subst s3
  obtain ⟨w, s4, hw, h5⟩ := LBb006.bind_ok h4
  have hs4 : s4 = s := (LBb006.isWritable_ok sender s s4 w hw).1
  subst s4
  obtain ⟨u3, s5, hreq, h6⟩ := LBb006.bind_ok h5
  have hs5 : s5 = s := (LBb006.require_ok hreq).2
  subst s5
  obtain ⟨isSender, s6, his, h7⟩ := LBb006.bind_ok h6
  have hs6 : s6 = s := (LBb006.pubkeyEq_ok _ _ s s6 isSender his).1
  subst s6
  obtain ⟨signed, s7, hsign, h8⟩ := LBb006.bind_ok h7
  have hs7 : s7 = s := (LBb006.isSigner_ok sender s s7 signed hsign).1
  subst s7
  have hsenderOk : (isSender && signed) = true :=
    LBb006.mySettle_senderOk vault sender sender op (isSender && signed) s s' hop h8
  have hisT : isSender = true := by
    cases isSender <;> cases signed <;> simp_all
  have hsignedT : signed = true := by
    cases isSender <;> cases signed <;> simp_all
  have hsignEq := (LBb006.isSigner_ok sender s s signed hsign).2
  have hne : s.readU8 (sender + ABI.accIsSignerOffset) ≠ 0 := by
    rw [hsignedT] at hsignEq
    intro hz
    simp [hz] at hsignEq
  have his' : pubkeyEq (AccountView.dataPtr vault + offSender)
      (AccountView.keyPtr sender) s = .ok true s := by
    rw [his, hisT]
  have ⟨_, hbytes⟩ := LBb006.pubkeyEq_true_bytes
    (AccountView.dataPtr vault + offSender) (AccountView.keyPtr sender) s s his'
  exact ⟨hne, vault, hnc, hbytes⟩