import PunchBudget

/-!
# The triangular count under an arbitrary tightened root budget
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

private theorem sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons];omega
  | trans _ _ ih ik => exact ih.trans ik

theorem root_lower {xs : List Nat} {d b : Nat} (hd : xs.Nodup) (hb : d∣b)
    (hs : ∀ x∈xs, b<x ∧ d∣x) :
    2*(b*xs.length)+d*(xs.length*(xs.length+1))≤2*xs.sum := by
  generalize he : xs.length=n
  induction n generalizing xs b with
  | zero => simp
  | succ n ih =>
    have hn : xs≠[] := List.ne_nil_iff_length_pos.mpr (by omega)
    let z := xs.min hn
    have hz : z∈xs := List.min_mem hn
    obtain ⟨hlt,hz'⟩ := hs _ hz
    have hstep : b+d≤z := by
      obtain ⟨i,hi⟩ := hb
      obtain ⟨j,hj⟩ := hz'
      rw [hi,hj] at hlt ⊢
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left hlt)
    have hm : ∀ y∈xs.erase z, z<y ∧ d∣y := by
      intro y hy
      have hy' := List.mem_of_mem_erase hy
      have hlo : z≤y := List.min_le_of_mem hy'
      have hne : z≠y := fun e => hd.not_mem_erase (e.symm ▸ hy)
      exact ⟨by omega,(hs _ hy').2⟩
    have hh := ih (hd.erase z) hz' hm (by rw [List.length_erase_of_mem hz,he];omega)
    have hu := Nat.mul_le_mul_right n hstep
    rw [sum_perm (List.perm_cons_erase hz),List.sum_cons]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at hh hu ⊢
    omega

theorem tighten {l : List Bool} {N : Nat} (hl : 0<l.length)
    (hb : (roots l).sum≤(shrink l).length*N) :
    let t := (roots l).length
    t*(t+1)≤if (shrink l).length%2=0 then 2*N else N := by
  let q := (shrink l).length
  let t := (roots l).length
  have hp : (roots l).Nodup := dedup_distinct _
  have hh := root_lower hp (Nat.dvd_zero (2*half q)) (fun _ h => root_stride h)
  rw [Nat.zero_mul,Nat.mul_zero,Nat.zero_add] at hh
  have he : (2*half q)*(t*(t+1))≤2*(q*N) := Nat.le_trans hh (Nat.mul_le_mul_left _ hb)
  have hq : 0<q := (shrink_size l).mpr hl
  change t*(t+1)≤if q%2=0 then 2*N else N
  split
  · next ho =>
    have hx : 2*half q=q := by rw [half,ite_eq_left ho];omega
    rw [hx,Nat.mul_left_comm 2 q N] at he
    exact Nat.le_of_mul_le_mul_left he hq
  next ho =>
    rw [half,ite_eq_right ho,←Nat.mul_assoc 2 q N] at he
    exact Nat.le_of_mul_le_mul_left he (by omega)

theorem compressed_count {l : List Bool} (hl : 0<l.length) :
    let m := shrink l
    let t := (roots l).length
    t*(t+1)≤if m.length%2=0 then 2*count m else count m :=
  tighten hl (compressed_total l)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.root_lower
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.tighten
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.compressed_count
