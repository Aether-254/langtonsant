import TenRosterDict

namespace LangtonsAnt.WidthTen

/-- Split the kernel computation into equal adjacent intervals. Only the
obligations are split: both halves still access the entire row table. -/
theorem chunkCheck_join {w n k : Nat} {rows : Nat → Row} {target : Nat → Int → Nat}
    {j : Nat} (hl : chunkCheck w n k rows target (2*j) = true)
    (hr : chunkCheck w n k rows target (2*j+1) = true) :
    chunkCheck (w+w) n k rows target j = true := by
  simp only [chunkCheck, List.all_eq_true, List.mem_range] at *
  intro off hoff
  by_cases h : off < w
  · have he : 2*j*w + off = j*(w+w) + off := by rw [Nat.mul_add, Nat.mul_assoc]; omega
    rw [← he]
    exact hl off h
  · have he : (2*j+1)*w + (off-w) = j*(w+w) + off := by
      rw [Nat.succ_mul, Nat.mul_add, Nat.mul_assoc]
      omega
    rw [← he]
    exact hr (off-w) (by omega)

#print axioms chunkCheck_join
end LangtonsAnt.WidthTen
