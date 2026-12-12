import TenRosterSound
import TenFastPair

namespace LangtonsAnt.WidthTen

def fastRightCheck (k : Nat) (r t : Row) (y : Int) : Bool :=
  if r.l.east y = 0 then true
  else match goNat k r.z 1 (y.toNat+1) true with
  | .wall | .seed => true
  | .timeout => false
  | .west z' h => z' == t.z && transfer (r.l.east y) t.l h .west

theorem fastRightCheck_eq {k : Nat} {r t : Row} {y : Int} (hy : 0 ≤ y) :
    fastRightCheck k r t y = rightCheck (2*k+1) r t y := by
  unfold fastRightCheck rightCheck
  rw [goNat_atLaunch,Int.toNat_of_nonneg hy]
  rfl

def fastRowCheck (n k : Nat) (rows : Nat → Row) (target : Nat → Int → Nat) (i : Nat) : Bool :=
  leftCheck (rows i) && launches.all (fun y =>
    decide (target i y < n) && fastRightCheck k (rows i) (rows (target i y)) y)

theorem fastRowCheck_eq (n k : Nat) (rows : Nat → Row) (target : Nat → Int → Nat) (i : Nat) :
    fastRowCheck n k rows target i = rowCheck n (2*k+1) rows target i := by
  unfold fastRowCheck rowCheck
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,Bool.and_eq_true]
  have hpos (y : Int) (hy : y ∈ launches) : 0 ≤ y := by
    simp only [launches,List.mem_cons,List.not_mem_nil,or_false] at hy
    omega
  constructor <;> intro h y hy
  · obtain ⟨h₁,h₂⟩ := h y hy
    exact ⟨h₁,(fastRightCheck_eq (hpos y hy)).symm ▸ h₂⟩
  · obtain ⟨h₁,h₂⟩ := h y hy
    exact ⟨h₁,fastRightCheck_eq (hpos y hy) ▸ h₂⟩

/-- One independently checkable chunk; the last one can contain padding.
Target accesses still refer to the full row function, and their returned
states are checked by the original semantics. -/
def chunkCheck (chunkSize n k : Nat) (rows : Nat → Row) (target : Nat → Int → Nat)
    (chunk : Nat) : Bool :=
  (List.range chunkSize).all fun off =>
    let i := chunk * chunkSize + off
    if i < n then fastRowCheck n k rows target i else true

theorem row_of_chunks {w n k : Nat} {rows : Nat → Row} {target : Nat → Int → Nat}
    (hw : 0 < w)
    (hc : ∀ j < (n+w-1)/w, chunkCheck w n k rows target j = true)
    {i : Nat} (hi : i < n) :
    rowCheck n (2*k+1) rows target i = true := by
  let j := i/w
  let off := i%w
  have hj : j < (n+w-1)/w := by
    dsimp [j]
    have h := Nat.mod_lt i hw
    have hh := Nat.div_add_mod i w
    apply (Nat.lt_div_iff_mul_lt (by omega : 0 < w)).2
    rw [Nat.mul_comm]
    omega
  have ho : off < w := Nat.mod_lt _ hw
  have h := hc j hj
  simp only [chunkCheck,List.all_eq_true,List.mem_range] at h
  have hd := h off ho
  have he : j*w+off = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i w
  rw [he,ite_eq_left hi,fastRowCheck_eq] at hd
  exact hd

theorem roster_of_chunks {w n k : Nat} {rows : Nat → Row} {target : Nat → Int → Nat}
    (hw : 0 < w) (hn : 0 < n) (hz : (rows 0).z = 0) (h0 : (rows 0).l.w.testBit 0 = true)
    (hc : ∀ j < (n+w-1)/w, chunkCheck w n k rows target j = true) :
    Roster (RowAt rows n) := by
  apply roster_of_check (f := 2*k+1) (target := target)
  simp only [rosterCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,List.mem_range]
  exact ⟨⟨⟨hn,hz⟩,h0⟩,fun i hi => row_of_chunks hw hc hi⟩

theorem eventual_standard_of_chunks {w n k : Nat} {rows : Nat → Row} {target : Nat → Int → Nat}
    (hw : 0 < w) (hn : 0 < n) (hz : (rows 0).z = 0) (h0 : (rows 0).l.w.testBit 0 = true)
    (hc : ∀ j < (n+w-1)/w, chunkCheck w n k rows target j = true)
    {s : State} (hf : FiniteSupport s.board) (B : Int) (N : Nat)
    (hs : ∀ j, N ≤ j → B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+10) :
    ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v :=
  eventual_standard_of_roster (roster_of_chunks hw hn hz h0 hc) hf B N hs

#print axioms fastRowCheck_eq
#print axioms row_of_chunks
#print axioms roster_of_chunks
#print axioms eventual_standard_of_chunks

end LangtonsAnt.WidthTen
