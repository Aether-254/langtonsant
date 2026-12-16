import NameTotal

/-!
# A triangular bound on the number of different least physical periods
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

private theorem gap {d a b : Nat} (ha : d∣a) (hb : d∣b) (h : a<b) : a+d≤b := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  rw [←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left h)

private theorem ordered {d b : Nat} {xs : List Nat}
    (hp : xs.Pairwise (fun a c => a+d≤c)) (hb : ∀ x∈xs, b+d≤x) :
    2*(b*xs.length)+d*(xs.length*(xs.length+1))≤2*xs.sum := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hr⟩ := List.pairwise_cons.mp hp
    have hh := ih hr hx
    have he := hb x List.mem_cons_self
    have hu := Nat.mul_le_mul_right xs.length he
    rw [List.length_cons,List.sum_cons]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at hh hu ⊢
    omega

theorem triangle (l : List Bool) :
    let m := shrink l
    let t := (roots l).length
    (2*half m.length)*(t*(t+1))≤2*(m.length*limit (half m.length) (fee m)) := by
  let le := fun a b : Nat => decide (a≤b)
  let xs := (roots l).mergeSort le
  let d := 2*half (shrink l).length
  have perm : xs.Perm (roots l) := List.mergeSort_perm _ _
  have hd : xs.Nodup := perm.nodup_iff.mpr (dedup_distinct _)
  have hs : xs.Pairwise (fun a b => le a b=true) :=
    List.pairwise_mergeSort (by simp only [le,decide_eq_true_eq];intros;omega)
      (by simp only [le,Bool.or_eq_true,decide_eq_true_eq];intros;omega) _
  have hpos : ∀ p∈xs, 0<p ∧ d∣p := fun _ h => root_stride (perm.mem_iff.mp h)
  have hgap : xs.Pairwise (fun a b => a+d≤b) := by
    apply List.Pairwise.imp_of_mem _ (hs.and (List.nodup_iff_pairwise_ne.mp hd))
    rintro a b ha hb ⟨hle,hne⟩
    have hab := of_decide_eq_true hle
    exact gap (hpos a ha).2 (hpos b hb).2 (by omega)
  have he := ordered (b:=0) hgap (fun x h => by
    rw [Nat.zero_add];exact Nat.le_of_dvd (hpos x h).1 (hpos x h).2)
  rw [Nat.zero_mul,Nat.mul_zero,Nat.zero_add,perm.length_eq] at he
  have hc := budget (l:=l) hd (fun _ h => roots_iff.mp (perm.mem_iff.mp h))
  exact Nat.le_trans he (Nat.mul_le_mul_left 2 hc)

theorem count_bound {l : List Bool} (hl : 0<l.length) :
    let m := shrink l
    let t := (roots l).length
    let N := limit (half m.length) (fee m)
    t*(t+1)≤if m.length%2=0 then 2*N else N := by
  let q := (shrink l).length
  let N := limit (half q) (fee (shrink l))
  let t := (roots l).length
  have hq : 0<q := (shrink_size l).mpr hl
  have he : (2*half q)*(t*(t+1))≤2*(q*N) := triangle l
  change t*(t+1)≤if q%2=0 then 2*N else N
  split
  · next ho =>
    have hx : 2*half q=q := by rw [half,ite_eq_left ho];omega
    rw [hx,Nat.mul_left_comm 2 q N] at he
    exact Nat.le_of_mul_le_mul_left he hq
  next ho =>
    rw [half,ite_eq_right ho,←Nat.mul_assoc 2 q N] at he
    exact Nat.le_of_mul_le_mul_left he (by omega)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.triangle
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.count_bound
