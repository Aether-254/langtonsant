import PatchRate

/-!
# A connected cloud of high local time

A single large peak pays for all members of the cloud at the same rate.
One does not multiply the successive boundary factors.
-/

namespace LangtonsAnt.RangePower.Patch
noncomputable section

/-- Reverse construction order: the first site is p, and each new site
is outside and touches the preceding list along a grid edge. -/
inductive Cluster (p : Point) : List Point → Prop
  | root : Cluster p [p]
  | grow {A : List Point} {q : Point} : Cluster p A → Rim A q → Cluster p (q::A)

def distance (p q : Point) := (p.1-q.1).natAbs + (p.2-q.2).natAbs

variable {p q : Point} {A : List Point} {s : State} {n K m k : Nat}

theorem Cluster.mem (h : Cluster p A) : p ∈ A := by
  induction h with
  | root => simp
  | grow _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Cluster.nodup (h : Cluster p A) : A.Nodup := by
  induction h with
  | root => simp
  | grow _ hi ih => exact List.nodup_cons.mpr ⟨hi.1,ih⟩

theorem Cluster.radius (h : Cluster p A) (hq : q∈A) : distance p q < A.length := by
  induction h generalizing q with
  | root =>
    rw [List.mem_singleton.mp hq]
    simp [distance]
  | grow _ hi ih =>
    rw [List.length_cons]
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨r,hr,ha⟩ := hi.2
      have h₁ := ih hr
      unfold Adj at ha
      unfold distance at h₁ ⊢
      omega
    · exact Nat.lt_succ_of_lt (ih hq)

theorem boundary (hp : p∈A) (hv : price A.length < visits s n p) :
    ∃ q, Rim A q ∧ visits s n p ≤ price A.length * visits s n q :=
  spill (k:=scale A.length) hp hv

private theorem cloud_at (hv : fee m k < visits s n p) :
    ∃ A : List Point, Cluster p A ∧ A.length=m+1 ∧
      ∀ q ∈ A, visits s n p ≤ fee m k * visits s n q := by
  induction m with
  | zero =>
    refine ⟨[p],.root,rfl,?_⟩
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact Nat.le_mul_of_pos_left _ (fee_pos _ _)
  | succ m ih =>
    have h₀ := fee_mono (Nat.le_succ m) k
    obtain ⟨A,hA,hl,ha⟩ := ih (Nat.lt_of_le_of_lt h₀ hv)
    obtain ⟨q,hq,hh⟩ := spill (k:=k) hA.mem (by rwa [hl])
    rw [hl] at hh
    refine ⟨q::A,.grow hA hq,by rw [List.length_cons,hl],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact hh
    · exact Nat.le_trans (ha _ hm) (Nat.mul_le_mul_right _ h₀)

theorem cloud (hv : price m < visits s n p) :
    ∃ A : List Point, Cluster p A ∧ A.length=m+1 ∧
      ∀ q ∈ A, distance p q ≤ m ∧ visits s n p ≤ price m * visits s n q := by
  obtain ⟨A,hA,hl,ha⟩ := cloud_at (k:=scale m) hv
  exact ⟨A,hA,hl,fun q hq => ⟨by have := hA.radius hq;omega,ha q hq⟩⟩

theorem hot (hk : 0<K) (hv : price m * K < visits s n p) :
    ∃ A : List Point, Cluster p A ∧ A.Nodup ∧ A.length=m+1 ∧
      ∀ q ∈ A, distance p q ≤ m ∧ K < visits s n q := by
  obtain ⟨A,hA,hl,ha⟩ := cloud (m:=m)
    (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hk) hv)
  refine ⟨A,hA,hA.nodup,hl,?_⟩
  intro q hq
  obtain ⟨hd,hu⟩ := ha q hq
  exact ⟨hd,Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hv hu)⟩

theorem patch_bound (g : Guard s n A K) (hk : 0<K) (hp : p∈A) :
    visits s n p ≤ price A.length * K :=
  g.pressure hk hp (scale A.length)

end
end LangtonsAnt.RangePower.Patch
