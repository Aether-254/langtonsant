import RotatedRecovery

/-! A reduced-memory audit of the original 128×128 recovery checker.
The half-plane mask is the 128-cell specialization of WidePacked.  Its output
proves the original full enumeration, not just an alternative entry theorem. -/
namespace LangtonsAnt.RecoveryMask

def halfRowLen (cut : Int) (x0 : Nat) : Nat := min 128 (cut + 129 - (x0 : Int)).toNat

def halfMaskAux (cut : Int) : Nat -> Nat
  | 0 => 0
  | n + 1 => halfMaskAux cut n ||| ((2 ^ halfRowLen cut n - 1) <<< (n * 128))

def halfMask (cut : Int) : Nat := halfMaskAux cut 128

theorem halfMaskAux_testBit (cut : Int) (n x0 y0 : Nat) (hx : x0 < n) (_hy : y0 < 128)
    (hl : y0 < halfRowLen cut x0) : (halfMaskAux cut n).testBit (x0 * 128 + y0) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [halfMaskAux, Nat.testBit_or, Bool.or_eq_true]
    by_cases hlt : x0 < n
    · exact Or.inl (ih hlt)
    · have he : x0 = n := by omega
      subst he
      right
      rw [Nat.testBit_shiftLeft]
      simp only [ge_iff_le, Nat.le_add_right, decide_true, Bool.true_and,
        Nat.add_sub_cancel_left, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      exact hl

theorem halfMask_testBit {cut : Int} {p : Point} (hp : InBox p) (hw : weight p <= cut) :
    (halfMask cut).testBit (bitIndex p) = true := by
  simp only [InBox] at hp
  simp only [weight] at hw
  unfold halfMask bitIndex
  apply halfMaskAux_testBit cut 128 _ _ (by omega) (by omega)
  unfold halfRowLen
  omega

/-- Agreement on the half-plane `weight <= cut` with a finite target, by one masked xor. -/
def quickAgreement (cut : Int) (s : PackedState) (t : FiniteState) : Bool :=
  (s.pos == t.pos) && (s.dir == t.dir) && t.black.all (fun p => decide (InBox p)) &&
    ((s.bits ^^^ packCells t.black) &&& halfMask cut) == 0

theorem boxPoints_inBox {p : Point} (h : p ∈ boxPoints) : InBox p := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hx
  have := List.mem_range.mp hy
  simp only [InBox]; omega

theorem quickAgreement_sound {cut : Int} {s : PackedState} {t : FiniteState}
    (h : quickAgreement cut s t = true) : checkPackedAgreement cut s t = true := by
  simp only [quickAgreement,checkPackedAgreement,Bool.and_eq_true,beq_iff_eq] at h ⊢
  refine ⟨h.1,List.all_eq_true.mpr ?_⟩
  have hbox : ∀ p, p ∈ t.black → InBox p := fun p hp =>
    of_decide_eq_true (List.all_eq_true.mp h.1.2 p hp)
  intro p hp
  have hin := boxPoints_inBox hp
  split
  · rename_i hw
    have ht := congrFun (packedBoard_packCells t.black hbox) p
    simp only [packedBoard,hin,ite_true] at ht
    have hm := halfMask_testBit hin hw
    have hz := congrArg (fun n => n.testBit (bitIndex p)) h.2
    simp only [Nat.testBit_and,Nat.testBit_xor,hm,Bool.and_true,Nat.zero_testBit,ht] at hz
    cases ha : s.bits.testBit (bitIndex p) <;>
      cases hb : decide (p ∈ t.black) <;> simp [ha,hb] at hz ⊢
  · rfl

def quickEntry (n : Nat) (s : PackedState) (cut : Int) (target : FiniteState) : Bool :=
  match packedRun n s with
  | none => false
  | some t => quickAgreement cut t target

theorem quickEntry_sound {n : Nat} {s : PackedState} {cut : Int} {target : FiniteState}
    (h : quickEntry n s cut target = true) : checkPackedEntry n s cut target = true := by
  unfold quickEntry at h
  unfold checkPackedEntry
  cases hr : packedRun n s with
  | none => simp [hr] at h
  | some t =>
    simp only [hr] at h
    exact quickAgreement_sound h

theorem high {cells : List Point} (hb : ∀ p, p ∈ cells → InBox p) {i : Nat} (hi : 16384 ≤ i) :
    (packCells cells).testBit i = false := by
  induction cells with
  | nil => simp [packCells]
  | cons p ps ih =>
    have h := hb p (by simp)
    have hlt : bitIndex p < i := by
      simp only [InBox] at h
      unfold bitIndex; omega
    have ht := ih (fun q hq => hb q (by simp [hq]))
    simp only [packCells,Nat.testBit_or,Nat.testBit_two_pow,ht]
    simp [Nat.ne_of_lt hlt]

def canonical (p : PackedState) : PackedState := ⟨p.bits % 2^16384,p.pos,p.dir⟩

set_option exponentiation.threshold 16384 in
theorem identify {s : FiniteState} {p : PackedState} (e : s.toState = p.toState) :
    s.black.all (fun q => decide (InBox q)) = true ∧ s.toPacked = canonical p := by
  have hb : ∀ q, q ∈ s.black → InBox q := by
    intro q hq
    have he := congrFun (congrArg State.board e) q
    by_cases hin : InBox q
    · exact hin
    · simp [FiniteState.toState,PackedState.toState,packedBoard,hq,hin] at he
  refine ⟨List.all_eq_true.mpr (fun q hq => decide_eq_true (hb q hq)), ?_⟩
  have hbits : packCells s.black = p.bits % 2^16384 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 16384
    · let q : Point := ((i / 128 : Nat) - (64 : Int),(i % 128 : Nat) - (64 : Int))
      have hin : InBox q := by simp only [q,InBox]; omega
      have hidx : bitIndex q = i := by simp only [q,bitIndex]; omega
      have he := congrFun (congrArg State.board (s.toPacked_toState hb |>.trans e)) q
      simp only [FiniteState.toPacked,PackedState.toState,packedBoard,hin,ite_true,hidx] at he
      simpa only [hi,decide_true,Bool.true_and] using he
    · simp [hi,high hb (Nat.le_of_not_gt hi)]
  have hp : s.pos = p.pos := congrArg State.pos e
  have hd : s.dir = p.dir := congrArg State.dir e
  simp only [FiniteState.toPacked,canonical,hbits,hp,hd]

def flipped (p : PackedState) : PackedState :=
  ⟨p.bits ^^^ (2 ^ bitIndex p.pos),p.pos,p.dir⟩

theorem flipped_toState (p : PackedState) (hp : InBox p.pos) :
    (flipped p).toState = flipCell p.toState p.toState.pos := by
  simp only [flipped,PackedState.toState,flipCell,packedBoard_flip _ _ hp]

def afterFlip (seed : FiniteState) (f : Nat) (k : PackedState → Bool) : Bool :=
  seed.black.all (fun q => decide (InBox q)) &&
    match packedRun f seed.toPacked with
    | none => false
    | some p => decide (InBox p.pos) && k (canonical (flipped p))

theorem afterFlip_sound {seed s : FiniteState} {f : Nat} {k : PackedState → Bool}
    (e : s.toState = flipCell (run seed.toState f) (run seed.toState f).pos)
    (h : afterFlip seed f k = true) :
    s.black.all (fun q => decide (InBox q)) = true ∧ k s.toPacked = true := by
  unfold afterFlip at h
  have hh := h
  rw [Bool.and_eq_true] at hh
  have hb : ∀ q, q ∈ seed.black → InBox q := fun q hq =>
    of_decide_eq_true (List.all_eq_true.mp hh.1 q hq)
  cases hr : packedRun f seed.toPacked with
  | none => simp [hr] at h
  | some p =>
    simp only [hr,Bool.and_eq_true,decide_eq_true_eq] at h
    have hep := packedRun_sound hr
    rw [FiniteState.toPacked_toState seed hb] at hep
    have he : s.toState = (flipped p).toState := by
      rw [flipped_toState p h.2.1,hep,e]
    have hs := identify he
    rw [hs.2]
    exact ⟨hs.1,h.2.2⟩

def boundedEntry (b c : Int) (target : FiniteState) : Nat → PackedState → Bool
  | 0, p => quickAgreement c p target
  | n+1, p => decide (InBox p.pos) && decide (weight p.pos ≤ b) && boundedEntry b c target n p.step

theorem boundedEntry_sound {b c : Int} {target : FiniteState} {n : Nat} {p : PackedState}
    (h : boundedEntry b c target n p = true) :
    checkPackedBounded b n p = true ∧ checkPackedEntry n p c target = true := by
  induction n generalizing p with
  | zero => exact ⟨rfl,quickAgreement_sound h⟩
  | succ n ih =>
    rw [boundedEntry,Bool.and_eq_true] at h
    have h' := ih h.2
    refine ⟨?_,?_⟩
    · rw [checkPackedBounded,Bool.and_eq_true]
      exact ⟨h.1,h'.1⟩
    · have hp := h.1
      rw [Bool.and_eq_true] at hp
      have hin : InBox p.pos := of_decide_eq_true hp.1
      simpa only [checkPackedEntry,packedRun,hin,ite_true] using h'.2

def compact (f d : Nat) (o : Point) : Bool :=
  decide (weight o ≤ 0) && afterFlip highwaySeed f
    (boundedEntry 0 (weight o) (highwaySeed.translate o) d)

theorem compact_sound {f d : Nat} {o : Point} (h : compact f d o = true) :
    checkRecovery f d o = true := by
  rw [compact,Bool.and_eq_true] at h
  have hs := afterFlip_sound (flippedAt_toState f) h.2
  have hb := boundedEntry_sound hs.2
  simp only [checkRecovery,Bool.and_eq_true]
  exact ⟨⟨⟨h.1,hs.1⟩,hb.1⟩,hb.2⟩

def compactRot (f d : Nat) (r : Direction) (o : Point) : Bool :=
  let v := rotatePoint (inverseRotation r) o
  (r == .east || r == .west) &&
    afterFlip highwaySeed f (checkPackedBounded 0 d) &&
    afterFlip (highwaySeed.rotate (inverseRotation r)) f
      (fun p => quickEntry d p (weight v) (highwaySeed.translate v)) &&
    (List.range 104).all (fun j => decide (weight (addPoint o (rotatePoint r (cyclePos j))) ≤ 0))

theorem compactRot_sound {f d : Nat} {r : Direction} {o : Point}
    (h : compactRot f d r o = true) : checkRotatedRecovery f d r o = true := by
  simp only [compactRot,Bool.and_eq_true] at h
  have hs := afterFlip_sound (flippedAt_toState f) h.1.1.2
  have e : (rotFlipped f r).toState =
      flipCell (run (highwaySeed.rotate (inverseRotation r)).toState f)
      (run (highwaySeed.rotate (inverseRotation r)).toState f).pos := by
    rw [rotFlipped_toState,flippedAt_toState,← flipCell_rotate,
      FiniteState.toState_rotate,rotate_run]
    rfl
  have hr := afterFlip_sound e h.1.2
  simp only [checkRotatedRecovery,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨h.1.1.1,hs.1⟩,hs.2⟩,hr.1⟩,quickEntry_sound hr.2⟩,h.2⟩

def front (f d : Nat) : Bool := afterFlip highwaySeed f (checkPackedBounded 0 d)

def side (f d : Nat) (r : Direction) (o : Point) : Bool :=
  let v := rotatePoint (inverseRotation r) o
  afterFlip (highwaySeed.rotate (inverseRotation r)) f
    (fun p => quickEntry d p (weight v) (highwaySeed.translate v))

theorem splitRot {f d : Nat} {r : Direction} {o : Point}
    (h : front f d = true) (e : side f d r o = true)
    (ht : ((r == .east || r == .west) &&
      (List.range 104).all (fun j => decide (weight (addPoint o (rotatePoint r (cyclePos j))) ≤ 0))) = true) :
    checkRotatedRecovery f d r o = true := by
  apply compactRot_sound
  rw [Bool.and_eq_true] at ht
  simp only [compactRot,Bool.and_eq_true]
  exact ⟨⟨⟨ht.1,h⟩,e⟩,ht.2⟩

end LangtonsAnt.RecoveryMask
