import Geppetto

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n48 : (48 : UInt64).toNat = 48 := rfl
  have n56 : (56 : UInt64).toNat = 56 := rfl
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n72 : (72 : UInt64).toNat = 72 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n88 : (88 : UInt64).toNat = 88 := rfl
  have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
  have hT : target.toNat + 256 ≤ 2 ^ 64 := by
    have h1 := UInt64.le_iff_toNat_le.mp htgt
    have h2 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hRnat : (recipient + 72).toNat + 9 ≤ 2 ^ 64 := by
    have h1 : (recipient + 72).toNat ≤ (0xFFFFFFFFFFFFFFF7 : UInt64).toNat :=
      UInt64.le_iff_toNat_le.mp hrec
    omega
  have haddT : ∀ c : UInt64, c.toNat ≤ 128 →
      (target + c).toNat = target.toNat + c.toNat := by
    intro c hc
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have haddT8 : ∀ c : UInt64, c.toNat ≤ 96 →
      ((target + c) + 8).toNat = target.toNat + c.toNat + 8 := by
    intro c hc
    have hc' := haddT c (by omega)
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), hc']
    omega
  have haddR8 : ((recipient + 72) + 8).toNat = (recipient + 72).toNat + 8 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  have hleT : ∀ c : UInt64, c.toNat ≤ 128 → target + c ≤ 0xFFFFFFFFFFFFFFF7 := by
    intro c hc
    apply UInt64.le_iff_toNat_le.mpr
    rw [haddT c hc]
    omega
  have hdisjNat : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat := by
    rcases hdisj with hd | hd
    · left
      have h1 : ((recipient + 72) + 8).toNat ≤ (target + 40).toNat :=
        UInt64.le_iff_toNat_le.mp hd
      rw [haddR8, haddT 40 (by omega)] at h1
      omega
    · right
      have h1 : ((target + 88) + 8).toNat ≤ (recipient + 72).toNat :=
        UInt64.le_iff_toNat_le.mp hd
      rw [haddT8 88 (by omega)] at h1
      omega
  have hdisjTT : ∀ c d : UInt64, c.toNat ≤ 96 → d.toNat ≤ 96 →
      (c.toNat + 8 ≤ d.toNat ∨ d.toNat + 8 ≤ c.toNat) →
      (target + c) + 8 ≤ target + d ∨ (target + d) + 8 ≤ target + c := by
    intro c d hc hd hor
    rcases hor with hor | hor
    · left
      apply UInt64.le_iff_toNat_le.mpr
      rw [haddT8 c hc, haddT d (by omega)]
      omega
    · right
      apply UInt64.le_iff_toNat_le.mpr
      rw [haddT8 d hd, haddT c (by omega)]
      omega
  have hdisjRT : ∀ c : UInt64, 40 ≤ c.toNat → c.toNat ≤ 88 →
      (target + c) + 8 ≤ recipient + 72 ∨ (recipient + 72) + 8 ≤ target + c := by
    intro c hc1 hc2
    rcases hdisjNat with hd | hd
    · right
      apply UInt64.le_iff_toNat_le.mpr
      rw [haddR8, haddT c (by omega)]
      omega
    · left
      apply UInt64.le_iff_toNat_le.mpr
      rw [haddT8 c (by omega)]
      omega
  unfold Geppetto.AccountView.close at h
  obtain ⟨w1, s1, hm1, h⟩ := LeanSVM.CPI.bind_ok_elim h
  try dsimp only at h
  rcases (Geppetto.Verify.requireWritable_ok_iff target _ s s1).mp hm1 with ⟨hs1, -⟩
  rw [hs1] at h
  obtain ⟨w2, s2, hm2, h⟩ := LeanSVM.CPI.bind_ok_elim h
  try dsimp only at h
  rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s s2).mp hm2 with ⟨hs2, -⟩
  rw [hs2] at h
  obtain ⟨same, s3, hm3, h⟩ := LeanSVM.CPI.bind_ok_elim h
  try dsimp only at h
  have hs3 : s3 = s := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ same s s3).mp hm3 |>.2
  rw [hs3] at h
  obtain ⟨w4, s4, hm4, h⟩ := LeanSVM.CPI.bind_ok_elim h
  try dsimp only at h
  rcases (LeanSVM.Verify.require_ok_iff _ _ w4 s s4).mp hm4 with ⟨-, hs4⟩
  rw [hs4] at h
  obtain ⟨lam, s5, hm5, h⟩ := LeanSVM.CPI.bind_ok_elim h
  try dsimp only at h
  unfold LeanSVM.AccountView.lamports at hm5
  rcases (LeanSVM.Verify.rawLoadU64_ok_iff _ lam s s5).mp hm5 with ⟨hlam, hs5⟩
  rw [hlam, hs5] at h
  obtain ⟨recLam, s6, hm6, h⟩ := LeanSVM.CPI.bind_ok_elim h
  try dsimp only at h
  unfold LeanSVM.AccountView.lamports at hm6
  rcases (LeanSVM.Verify.rawLoadU64_ok_iff _ recLam s s6).mp hm6 with ⟨hrecLam, hs6⟩
  rw [hrecLam, hs6] at h
  obtain ⟨newRec, s7, hm7, h⟩ := LeanSVM.CPI.bind_ok_elim h
  try dsimp only at h
  rcases (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s s7).mp hm7 with ⟨-, hnew, -, hs7⟩
  rw [hnew, hs7] at h
  obtain ⟨w8, s8, hm8, h⟩ := LeanSVM.CPI.bind_ok_elim h
  try dsimp only at h
  unfold LeanSVM.AccountView.setLamports at hm8
  have hs8 : s8 = s.writeU64 (target + 72) 0 :=
    (LeanSVM.Verify.rawStoreU64_ok_iff _ 0 w8 s s8).mp hm8
  obtain ⟨w9, s9, hm9, h⟩ := LeanSVM.CPI.bind_ok_elim h
  try dsimp only at h
  unfold LeanSVM.AccountView.setLamports at hm9
  have hs9 : s9 = s8.writeU64 (recipient + 72)
      (s.readU64 (recipient + ABI.accLamportsOffset) +
        s.readU64 (target + ABI.accLamportsOffset)) :=
    (LeanSVM.Verify.rawStoreU64_ok_iff _ _ w9 s8 s9).mp hm9
  obtain ⟨dlen, s10, hm10, h⟩ := LeanSVM.CPI.bind_ok_elim h
  try dsimp only at h
  unfold LeanSVM.AccountView.dataLen at hm10
  rcases (LeanSVM.Verify.rawLoadU64_ok_iff _ dlen s9 s10).mp hm10 with ⟨-, hs10⟩
  rw [hs10] at h
  have finish : ∀ s11 : SvmState, (s11 = s9 ∨ s11 = s9.writeU64 (target + 88) 0) →
      (do rawStoreU64 (target + 80) 0
          rawStoreU64 (target + 40) 0
          rawStoreU64 (target + 40 + 8) 0
          rawStoreU64 (target + 40 + 16) 0
          rawStoreU64 (target + 40 + 24) 0 : SolanaM Unit) s11 = .ok () s' →
      s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
      s'.readU64 (recipient + ABI.accLamportsOffset) =
        s.readU64 (recipient + ABI.accLamportsOffset) +
          s.readU64 (target + ABI.accLamportsOffset) ∧
      s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
      ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
    intro s11 hs11 hrest
    obtain ⟨w12, s12, hm12, hrest⟩ := LeanSVM.CPI.bind_ok_elim hrest
    try dsimp only at hrest
    have hs12 : s12 = s11.writeU64 (target + 80) 0 :=
      (LeanSVM.Verify.rawStoreU64_ok_iff _ 0 w12 s11 s12).mp hm12
    subst hs12
    obtain ⟨w13, s13, hm13, hrest⟩ := LeanSVM.CPI.bind_ok_elim hrest
    try dsimp only at hrest
    have hs13 : s13 = (s11.writeU64 (target + 80) 0).writeU64 (target + 40) 0 :=
      (LeanSVM.Verify.rawStoreU64_ok_iff _ 0 w13 _ s13).mp hm13
    subst hs13
    obtain ⟨w14, s14, hm14, hrest⟩ := LeanSVM.CPI.bind_ok_elim hrest
    try dsimp only at hrest
    have hs14 : s14 =
        ((s11.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
          (target + 40 + 8) 0 :=
      (LeanSVM.Verify.rawStoreU64_ok_iff _ 0 w14 _ s14).mp hm14
    subst hs14
    obtain ⟨w15, s15, hm15, hrest⟩ := LeanSVM.CPI.bind_ok_elim hrest
    try dsimp only at hrest
    have hs15 : s15 =
        (((s11.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
          (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0 :=
      (LeanSVM.Verify.rawStoreU64_ok_iff _ 0 w15 _ s15).mp hm15
    subst hs15
    have hs' : s' =
        ((((s11.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64
          (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0).writeU64
          (target + 40 + 24) 0 :=
      (LeanSVM.Verify.rawStoreU64_ok_iff _ 0 () _ s').mp hrest
    have e48 : target + 40 + 8 = target + 48 := by rw [UInt64.add_assoc]; congr 1
    have e56 : target + 40 + 16 = target + 56 := by rw [UInt64.add_assoc]; congr 1
    have e64 : target + 40 + 24 = target + 64 := by rw [UInt64.add_assoc]; congr 1
    rw [e48, e56, e64] at hs'
    rw [hs']
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
            (hdisjTT 64 72 (by omega) (by omega) (Or.inl (by omega)))
            (hleT 64 (by omega)) (hleT 72 (by omega)),
          LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
            (hdisjTT 56 72 (by omega) (by omega) (Or.inl (by omega)))
            (hleT 56 (by omega)) (hleT 72 (by omega)),
          LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
            (hdisjTT 48 72 (by omega) (by omega) (Or.inl (by omega)))
            (hleT 48 (by omega)) (hleT 72 (by omega)),
          LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
            (hdisjTT 40 72 (by omega) (by omega) (Or.inl (by omega)))
            (hleT 40 (by omega)) (hleT 72 (by omega)),
          LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
            (hdisjTT 80 72 (by omega) (by omega) (Or.inr (by omega)))
            (hleT 80 (by omega)) (hleT 72 (by omega))]
      rcases hs11 with hs11 | hs11
      · rw [hs11, hs9,
            LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
              (hdisjRT 72 (by omega) (by omega)).symm hrec (hleT 72 (by omega)),
            hs8]
        exact LeanSVM.SvmState.readU64_writeU64_same _ _ _
      · rw [hs11, LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
              (hdisjTT 88 72 (by omega) (by omega) (Or.inr (by omega)))
              (hleT 88 (by omega)) (hleT 72 (by omega)),
            hs9,
            LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
              (hdisjRT 72 (by omega) (by omega)).symm hrec (hleT 72 (by omega)),
            hs8]
        exact LeanSVM.SvmState.readU64_writeU64_same _ _ _
    · rw [LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
            (hdisjRT 64 (by omega) (by omega)) (hleT 64 (by omega)) hrec,
          LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
            (hdisjRT 56 (by omega) (by omega)) (hleT 56 (by omega)) hrec,
          LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
            (hdisjRT 48 (by omega) (by omega)) (hleT 48 (by omega)) hrec,
          LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
            (hdisjRT 40 (by omega) (by omega)) (hleT 40 (by omega)) hrec,
          LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
            (hdisjRT 80 (by omega) (by omega)) (hleT 80 (by omega)) hrec]
      rcases hs11 with hs11 | hs11
      · rw [hs11, hs9]
        exact LeanSVM.SvmState.readU64_writeU64_same _ _ _
      · rw [hs11, LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
              (hdisjRT 88 (by omega) (by omega)) (hleT 88 (by omega)) hrec,
            hs9]
        exact LeanSVM.SvmState.readU64_writeU64_same _ _ _
    · rw [LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
            (hdisjTT 64 80 (by omega) (by omega) (Or.inl (by omega)))
            (hleT 64 (by omega)) (hleT 80 (by omega)),
          LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
            (hdisjTT 56 80 (by omega) (by omega) (Or.inl (by omega)))
            (hleT 56 (by omega)) (hleT 80 (by omega)),
          LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
            (hdisjTT 48 80 (by omega) (by omega) (Or.inl (by omega)))
            (hleT 48 (by omega)) (hleT 80 (by omega)),
          LeanSVM.SvmState.readU64_writeU64_disjoint _ _ _ _
            (hdisjTT 40 80 (by omega) (by omega) (Or.inl (by omega)))
            (hleT 40 (by omega)) (hleT 80 (by omega))]
      exact LeanSVM.SvmState.readU64_writeU64_same _ _ _
    · intro k hk
      have hk' : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
      have hxnat : (target + 40 + k).toNat = target.toNat + 40 + k.toNat := by
        have h40' := haddT 40 (by omega)
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h40']
        omega
      have ha40 : (target + 40).toNat = target.toNat + 40 := by
        rw [haddT 40 (by omega)]; omega
      have ha48 : (target + 48).toNat = target.toNat + 48 := by
        rw [haddT 48 (by omega)]; omega
      have ha56 : (target + 56).toNat = target.toNat + 56 := by
        rw [haddT 56 (by omega)]; omega
      have ha64 : (target + 64).toNat = target.toNat + 64 := by
        rw [haddT 64 (by omega)]; omega
      by_cases hk8 : k.toNat < 8
      · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ (target + 64) (target + 40 + k) 0
              (by omega) (by omega),
            LeanSVM.CPI.mem_writeU64_outside_nat _ (target + 56) (target + 40 + k) 0
              (by omega) (by omega),
            LeanSVM.CPI.mem_writeU64_outside_nat _ (target + 48) (target + 40 + k) 0
              (by omega) (by omega)]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ (target + 40) (target + 40 + k)
          (by omega) (by omega) (by omega)
      by_cases hk16 : k.toNat < 16
      · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ (target + 64) (target + 40 + k) 0
              (by omega) (by omega),
            LeanSVM.CPI.mem_writeU64_outside_nat _ (target + 56) (target + 40 + k) 0
              (by omega) (by omega)]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ (target + 48) (target + 40 + k)
          (by omega) (by omega) (by omega)
      by_cases hk24 : k.toNat < 24
      · rw [LeanSVM.CPI.mem_writeU64_outside_nat _ (target + 64) (target + 40 + k) 0
              (by omega) (by omega)]
        exact LeanSVM.CPI.mem_writeU64_zero_inside _ (target + 56) (target + 40 + k)
          (by omega) (by omega) (by omega)
      · exact LeanSVM.CPI.mem_writeU64_zero_inside _ (target + 64) (target + 40 + k)
          (by omega) (by omega) (by omega)
  by_cases hd : dlen ≥ 8
  · rw [ite_eq_left hd] at h
    obtain ⟨w11, s11, hm11, h⟩ := LeanSVM.CPI.bind_ok_elim h
    try dsimp only at h
    unfold LeanSVM.AccountView.dataPtr at hm11
    have hs11 : s11 = s9.writeU64 (target + 88) 0 :=
      (LeanSVM.Verify.rawStoreU64_ok_iff _ 0 w11 s9 s11).mp hm11
    exact finish s11 (Or.inr hs11) h
  · rw [ite_eq_right hd] at h
    exact finish s9 (Or.inl rfl) h
