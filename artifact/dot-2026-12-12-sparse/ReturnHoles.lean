import ReturnSparse

/-!
# Finite rectangular holes in the positive-density alternative

The zero-upper-density set satisfies the same bootstrap rule as the
nonrecurrent set. A single positive-upper-density site forces every
component of either complement to be bounded, hence finite. Rates need
not agree at different sites.
-/
namespace LangtonsAnt.Returns
open AxialCurrent

variable {s : State} {p q a b : Point}

private theorem combine (ha : Sparse s a) (hb : Sparse s b)
    (h : ∀ u : State, ∀ n, visits u p n ≤ 2*visits u a n + 2*visits u b n + 9) :
    Sparse s p := by
  intro k
  obtain ⟨C,hC⟩ := ha (4*k)
  obtain ⟨D,hD⟩ := hb (4*k)
  refine ⟨C+D+18*k,fun T n => ?_⟩
  have h1 := hC T n
  have h2 := hD T n
  have h3 := Nat.mul_le_mul_left (2*k) (h (run s T) n)
  rw [Nat.mul_assoc] at h1 h2
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm k 2,Nat.mul_comm k 9] at h3
  omega

theorem sparse_ne (hn : Sparse s (move p .north)) (he : Sparse s (move p .east)) :
    Sparse s p := by
  refine combine hn he (fun u n => ?_)
  have hw := west_le_east u p n
  have hp := (port_axes u p n).1
  have hn' := port_adjacent u p .north n
  have he' := port_adjacent u p .east n
  have hv := (port_axes u (move p .north) n).2
  have hh := (port_axes u (move p .east) n).1
  simp only [opp] at he' hn'
  unfold visits
  omega

theorem sparse_ns (hn : Sparse s (move p .north)) (hs : Sparse s (move p .south)) :
    Sparse s p := by
  refine combine hn hs (fun u n => ?_)
  have hp := (port_axes u p n).2
  have hn' := port_adjacent u p .north n
  have hs' := port_adjacent u p .south n
  have hv := (port_axes u (move p .north) n).2
  have hh := (port_axes u (move p .south) n).2
  simp only [opp] at hs' hn'
  unfold visits
  omega

private theorem north_pair {d : Direction} (h : d ≠ .north)
    (hn : Sparse s (move p .north)) (hd : Sparse s (move p d)) : Sparse s p := by
  cases d with
  | north => contradiction
  | east => exact sparse_ne hn hd
  | south => exact sparse_ns hn hd
  | west =>
    apply (sparse_rotate_iff .east).mp
    have hw := hd.rotate .east
    have hu := hn.rotate .east
    rw [rotatePoint_move] at hw hu
    exact sparse_ne hw hu

theorem sparse_closed (s : State) : Closed (Sparse s) := by
  intro p a b hne ha hb hsa hsb
  obtain ⟨d,rfl⟩ := gap_one ha
  obtain ⟨e,rfl⟩ := gap_one hb
  have hd := hsa.rotate (inverseRotation d)
  have he := hsb.rotate (inverseRotation d)
  rw [rotatePoint_move,show rotateDir (inverseRotation d) d = .north by cases d <;> rfl] at hd
  rw [rotatePoint_move] at he
  have hn : rotateDir (inverseRotation d) e ≠ .north := by
    intro h
    apply hne
    have hh := congrArg (rotateDir d) h
    simp only [inverse_rotateDir,rotateDir_north] at hh
    rw [hh]
  exact (sparse_rotate_iff _).mp (north_pair hn hd he)

theorem frequent_rotate_iff (r : Direction) :
    Frequent (rotateState r s) (rotatePoint r p) ↔ Frequent s p := by
  rw [frequent_iff,frequent_iff,sparse_rotate_iff]

theorem Component.rotate_sparse (h : Component (Sparse s) p q) (r : Direction) :
    Component (Sparse (rotateState r s)) (rotatePoint r p) (rotatePoint r q) := by
  induction h with
  | root hp => exact .root (hp.rotate r)
  | @next a b _ hb hs ih =>
    exact .next ih (hb.rotate r) (by
      cases r <;> simp only [gap,rotatePoint] at hs ⊢ <;> omega)

theorem Frequent.east_barrier (h : Frequent s p) (q : Point) :
    ∃ X : Int, ∀ z, Component (Sparse s) q z → z.1 < X := by
  obtain ⟨x,hx,hf⟩ := h.every_ray .north q.1 q.2
  have hf' : Frequent s (x,q.2) :=
    (frequent_rotate_iff (s := s) (p := (x,q.2)) .north).mp hf
  refine ⟨x,fun z hz => ?_⟩
  apply Int.lt_of_not_ge
  intro he
  have hin : Inside q z (x,q.2) := by simp only [Inside,Between];omega
  exact frequent_iff.mp hf' ((sparse_closed s).enclose hz _ hin).mem

theorem Frequent.bounded_sparse (h : Frequent s p) (q : Point) :
    ∃ R : Nat, ∀ z, Component (Sparse s) q z → z.1.natAbs ≤ R ∧ z.2.natAbs ≤ R := by
  have barrier (r : Direction) : ∃ X : Int, ∀ z, Component (Sparse s) q z →
      (rotatePoint r z).1 < X := by
    obtain ⟨X,hX⟩ := ((frequent_rotate_iff r).mpr h).east_barrier (rotatePoint r q)
    exact ⟨X,fun _ hz => hX _ (hz.rotate_sparse r)⟩
  obtain ⟨a,ha⟩ := barrier .north
  obtain ⟨b,hb⟩ := barrier .east
  obtain ⟨c,hc⟩ := barrier .south
  obtain ⟨d,hd⟩ := barrier .west
  refine ⟨a.natAbs+b.natAbs+c.natAbs+d.natAbs,fun z hz => ?_⟩
  have h1 := ha z hz
  have h2 := hb z hz
  have h3 := hc z hz
  have h4 := hd z hz
  simp only [rotatePoint] at h1 h2 h3 h4
  omega

theorem Component.to_sparse (h : Component (Quiet s) p q) : Component (Sparse s) p q := by
  induction h with
  | root hp => exact .root hp.sparse
  | next _ hq hs ih => exact .next ih hq.sparse hs

theorem Frequent.bounded_quiet (h : Frequent s p) (q : Point) :
    ∃ R : Nat, ∀ z, Component (Quiet s) q z → z.1.natAbs ≤ R ∧ z.2.natAbs ≤ R := by
  obtain ⟨R,hR⟩ := h.bounded_sparse q
  exact ⟨R,fun z hz => hR z hz.to_sparse⟩

theorem sparse_of_unbounded_hole (q : Point)
    (hq : ∀ R : Nat, ∃ z, Component (Quiet s) q z ∧
      (R < z.1.natAbs ∨ R < z.2.natAbs)) : ∀ p, Sparse s p := by
  intro p
  apply Classical.byContradiction
  intro hn
  obtain ⟨R,hR⟩ := (frequent_iff.mpr hn).bounded_quiet q
  obtain ⟨z,hz,hv⟩ := hq R
  have := hR z hz
  omega

end LangtonsAnt.Returns
