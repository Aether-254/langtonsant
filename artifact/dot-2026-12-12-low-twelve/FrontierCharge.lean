import VirginWideFront
import VirginKeys

/-!
# A fresh-half-plane charge converts to a doubled pointwise floor

This interface depends on no properties of the starting board west of
the test half-plane. A bound requiring W white columns can be supplied
with depth W−1: the first column itself is counted as depth zero.
-/
namespace LangtonsAnt.VirginCorner
open LowBlack Hamming TraceHull

def Charge (d m : Nat) : Prop :=
  ∀ (s : State) (n : Nat) (X : Int), s.pos.1 < X → (run s n).pos.1 < X →
    (∀ p : Point, X ≤ p.1 → s.board p = false) →
    (∃ i ≤ n, X + (d : Int) ≤ (run s i).pos.1) →
    ∃ xs : List Point, xs.Nodup ∧ m ≤ xs.length ∧
      ∀ p ∈ xs, X ≤ p.1 ∧ (run s n).board p = true

theorem six_charge : Charge 2 6 := by
  intro s n X hs ht hf he
  obtain ⟨Y,hY,_,xs,hd,hl,hx⟩ := Wide.excursion (s := s) (n := n) (X := X+2)
    (by omega) (by omega) (fun p hp => hf p (by omega)) he
  refine ⟨xs,hd,hl,fun p hp => ?_⟩
  obtain ⟨hy,_,hb⟩ := hx p hp
  exact ⟨by omega,hb⟩

def Arm (u : State) (R m : Nat) (r : Direction) : Prop :=
  ∃ xs : List Point, xs.Nodup ∧ m ≤ xs.length ∧
    ∀ p ∈ xs, (R : Int) < (rotatePoint r p).1 ∧ u.board p = true

def Paid (u : State) (R m : Nat) : Prop :=
  ∃ xs : List Point, xs.Nodup ∧ 2*m ≤ xs.length ∧ ∀ q ∈ xs, ¬ Small R q ∧ u.board q = true

theorem Charge.rotate {d m : Nat} (h : Charge d m) {s : State} {n R : Nat}
    (hs : Small R s.pos) (ht : Small R (run s n).pos) (hf : ∀ p, s.board p = true → Small R p)
    {r : Direction} (he : Reach (run s n) (R+d) r) : Arm (run s n) R m r := by
  obtain ⟨p,hp,hb⟩ := he
  let v := rotateState r s
  have ha : v.pos.1 < (R : Int)+1 := by
    change (rotatePoint r s.pos).1 < _
    have := hs.rotated r;omega
  have hz : (run v n).pos.1 < (R : Int)+1 := by
    unfold v;rw [rotate_run]
    change (rotatePoint r (run s n).pos).1 < _
    have := ht.rotated r;omega
  have fresh (q : Point) (hq : (R : Int)+1 ≤ q.1) : v.board q = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    have hh := (hf (rotatePoint (inverseRotation r) q) hb).rotated r
    rw [inverse_rotatePoint] at hh;omega
  have he : (run v n).board (rotatePoint r p) = true := by
    unfold v;rw [rotate_run]
    simpa only [rotateState,rotatePoint_inverse] using hb
  have hv : ∃ i ≤ n, (R : Int)+1+d ≤ (run v i).pos.1 := by
    apply Classical.byContradiction
    intro hn
    have hh := untouched v n (rotatePoint r p)
      (fun i hi hg => hn ⟨i,by omega,by rw [hg];omega⟩)
    rw [hh,fresh _ (by omega)] at he;contradiction
  obtain ⟨xs,hd,hl,hx⟩ := h v n _ ha hz fresh hv
  let f := rotatePoint (inverseRotation r)
  refine ⟨xs.map f,?_,by rw [List.length_map];exact hl,?_⟩
  · apply List.nodup_iff_pairwise_ne.mpr
    apply (List.nodup_iff_pairwise_ne.mp hd).map f
    intro a b hn heq
    exact hn (by simpa only [f,inverse_rotatePoint] using congrArg (rotatePoint r) heq)
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hg,hh⟩ := hx a ha
    unfold v at hh
    rw [rotate_run] at hh
    exact ⟨by unfold f;rw [inverse_rotatePoint];omega,hh⟩

theorem Arm.opposite {u : State} {R m : Nat} {r t : Direction}
    (ha : Arm u R m r) (hb : Arm u R m t)
    (ho : ∀ p, (rotatePoint r p).1 = -(rotatePoint t p).1) : Paid u R m := by
  obtain ⟨xs,hx,lx,mx⟩ := ha
  obtain ⟨ys,hy,ly,my⟩ := hb
  have hd : (xs ++ ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hx,hy,fun p hp q hq he => ?_⟩
    subst q
    have hx' := (mx _ hp).1
    have hy' := (my _ hq).1
    rw [ho] at hx';omega
  refine ⟨xs++ys,hd,by rw [List.length_append];omega,fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hp | hp
  · exact ⟨fun hs => Int.not_lt.mpr (hs.rotated r) (mx _ hp).1,(mx _ hp).2⟩
  · exact ⟨fun hs => Int.not_lt.mpr (hs.rotated t) (my _ hp).1,(my _ hp).2⟩

theorem Charge.pay {d m : Nat} (h : Charge d m) {s : State} {n R : Nat}
    (hs : Small R s.pos) (ht : Small R (run s n).pos) (hf : ∀ p, s.board p = true → Small R p)
    (hw : Witnesses (run s n) (R+d)) : Paid (run s n) R m := by
  have hu : Small (R+d) (run s n).pos := by unfold Small at ht ⊢;omega
  rcases opposed_reach hw hu with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact (h.rotate hs ht hf ha).opposite (h.rotate hs ht hf hb) (by simp [rotatePoint])
  · exact (h.rotate hs ht hf ha).opposite (h.rotate hs ht hf hb) (by simp [rotatePoint])

theorem Charge.late {d m : Nat} (h : Charge d m) {s : State} {R : Nat}
    (hs : Small R s.pos) (hf : ∀ p, s.board p = true → Small R p) :
    ∃ T, ∀ n ≥ T, Small R (run s n).pos → Paid (run s n) R m := by
  obtain ⟨T,hT⟩ := eventual_avoid
    (vacant_except_count (fun _ => false) (square R) (square (R+d+1)) s)
  refine ⟨T,fun n hn ht => h.pay hs ht hf ?_⟩
  intro r
  apply Classical.byContradiction
  intro hr
  exact hT n hn ⟨_,mem_square ht.1 ht.2,_,mem_dirs _,r,mem_dirs _,rfl,rfl,
    fun q hq hx => Bool.eq_false_iff.mpr (fun he => hr ⟨q,hq,hx,he⟩)⟩

end LangtonsAnt.VirginCorner
