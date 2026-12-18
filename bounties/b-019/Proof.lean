import LeanBunker.Action


open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  have htake : ∀ (st : SvmState) (off size : UInt64) (present : Bool) (vo no : UInt64)
      (s1 : SvmState),
      LeanBunker.Action.takeOpt p len off size st = .ok (present, vo, no) s1 →
      s1 = st ∧ st.readU8 (p + off) = (if present then 1 else 0) ∧
        no = off + 1 + (if present then size else 0) := by
    intro st off size present vo no s1 ht
    unfold LeanBunker.Action.takeOpt at ht
    simp only [LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.require_ok_iff,
      LeanSVM.Verify.loadU8_ok_iff] at ht
    obtain ⟨u, s2, ⟨-, hs2⟩, flag, s3, ⟨rfl, hs3⟩, ht⟩ := ht
    subst s2
    subst s3
    by_cases hf : (st.readU8 (p + off) == 0) = true
    · simp only [hf, ↓reduceIte, LeanSVM.Verify.pure_ok_iff] at ht
      obtain ⟨h1, hs1⟩ := ht
      cases h1
      exact ⟨hs1, by simp [eq_of_beq hf], by simp⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, LeanSVM.Verify.bind_ok_iff,
        LeanSVM.Verify.require_ok_iff, LeanSVM.Verify.pure_ok_iff] at ht
      obtain ⟨u, s4, ⟨hcond, hs4⟩, h1, hs1⟩ := ht
      cases h1
      have hflag : st.readU8 (p + off) = 1 :=
        eq_of_beq (Bool.and_eq_true_iff.mp hcond).1
      exact ⟨hs1.trans hs4, by simp [hflag], by simp⟩
  unfold LeanBunker.Action.decode at h
  simp only [LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.require_ok_iff,
    LeanSVM.Verify.loadU8_ok_iff] at h
  obtain ⟨u, s2, ⟨-, hs2⟩, tag, s3, ⟨rfl, hs3⟩, h⟩ := h
  subst s2
  subst s3
  by_cases ht0 : (s.readU8 (p + 0) == 0) = true
  · simp only [ht0, ↓reduceIte, LeanSVM.Verify.bind_ok_iff,
      LeanSVM.Verify.require_ok_iff, LeanSVM.Verify.pure_ok_iff] at h
    obtain ⟨u, s4, ⟨hlen, -⟩, lamports, s5, -, ha, -⟩ := h
    exact Or.inl ⟨by rw [ha]; exact eq_of_beq ht0, eq_of_beq hlen⟩
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases ht1 : (s.readU8 (p + 0) == 1) = true
    · simp only [ht1, ↓reduceIte, LeanSVM.Verify.bind_ok_iff,
        LeanSVM.Verify.require_ok_iff, LeanSVM.Verify.pure_ok_iff] at h
      obtain ⟨u, s4, ⟨hlen, -⟩, ha, -⟩ := h
      exact Or.inr (Or.inl ⟨by rw [ha]; exact eq_of_beq ht1, eq_of_beq hlen⟩)
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ht2 : (s.readU8 (p + 0) == 2) = true
      · simp only [ht2, ↓reduceIte, LeanSVM.Verify.bind_ok_iff] at h
        obtain ⟨⟨hasUnixTs, tsOff, o1⟩, s4, ht1', h⟩ := h
        dsimp only at h
        obtain ⟨⟨hasEpoch, epOff, o2⟩, s5, ht2', h⟩ := h
        dsimp only at h
        obtain ⟨⟨hasCustodian, cuOff, o3⟩, s6, ht3', h⟩ := h
        dsimp only at h
        simp only [LeanSVM.Verify.require_ok_iff] at h
        obtain ⟨u, s7, ⟨hleno3, -⟩, h⟩ := h
        obtain ⟨hs4, hflag1, ho1⟩ := htake s 33 8 hasUnixTs tsOff o1 s4 ht1'
        subst s4
        obtain ⟨hs5, hflag2, ho2⟩ := htake s o1 8 hasEpoch epOff o2 s5 ht2'
        subst s5
        obtain ⟨hs6, hflag3, ho3⟩ := htake s o2 32 hasCustodian cuOff o3 s6 ht3'
        subst s6
        have hlen' : o3 = len := eq_of_beq hleno3
        cases hasUnixTs <;> cases hasEpoch <;>
          simp only [Bool.false_eq_true, ↓reduceIte,
            LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.pure_ok_iff] at h <;>
          obtain ⟨unixTs, s8, -, epoch, s9, -, ha, -⟩ := h <;>
          rw [ha] <;>
          refine Or.inr (Or.inr (Or.inl ⟨eq_of_beq ht2, hflag1, ?_, ?_, ?_⟩))
        · rw [ho1] at hflag2; dsimp only; rw [UInt64.add_assoc]; exact hflag2
        · rw [ho2, ho1] at hflag3; dsimp only; rw [UInt64.add_assoc, UInt64.add_assoc]; exact hflag3
        · rw [← hlen', ho3, ho2, ho1]; cases hasCustodian <;> rfl
        · rw [ho1] at hflag2; dsimp only; rw [UInt64.add_assoc]; exact hflag2
        · rw [ho2, ho1] at hflag3; dsimp only; rw [UInt64.add_assoc, UInt64.add_assoc]; exact hflag3
        · rw [← hlen', ho3, ho2, ho1]; cases hasCustodian <;> rfl
        · rw [ho1] at hflag2; dsimp only; rw [UInt64.add_assoc]; exact hflag2
        · rw [ho2, ho1] at hflag3; dsimp only; rw [UInt64.add_assoc, UInt64.add_assoc]; exact hflag3
        · rw [← hlen', ho3, ho2, ho1]; cases hasCustodian <;> rfl
        · rw [ho1] at hflag2; dsimp only; rw [UInt64.add_assoc]; exact hflag2
        · rw [ho2, ho1] at hflag3; dsimp only; rw [UInt64.add_assoc, UInt64.add_assoc]; exact hflag3
        · rw [← hlen', ho3, ho2, ho1]; cases hasCustodian <;> rfl
      · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases ht3 : (s.readU8 (p + 0) == 3) = true
        · simp only [ht3, ↓reduceIte, LeanSVM.Verify.bind_ok_iff,
            LeanSVM.Verify.require_ok_iff, LeanSVM.Verify.pure_ok_iff] at h
          obtain ⟨u, s4, ⟨hlen, -⟩, index, s5, -, ha, -⟩ := h
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [ha]; exact eq_of_beq ht3, ?_⟩)))
          have h2 : len = 2 + 897 := eq_of_beq hlen
          exact h2
        · simp only [ht3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases ht4 : (s.readU8 (p + 0) == 4) = true
          · simp only [ht4, ↓reduceIte, LeanSVM.Verify.bind_ok_iff,
              LeanSVM.Verify.require_ok_iff, LeanSVM.Verify.pure_ok_iff] at h
            obtain ⟨u, s4, ⟨hlen, -⟩, threshold, s5, -, ha, -⟩ := h
            exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by rw [ha]; exact eq_of_beq ht4, eq_of_beq hlen⟩)))
          · simp only [ht4, Bool.false_eq_true, ↓reduceIte] at h
            simp only [LeanSVM.Verify.fail_ok_iff] at h
