import LowSixteen

/-!
## Sparse exterior: a bound on intervening rows and columns

A reverse run ends in a bounded square.  Along each axis the outer
three lines at the negative end cost six marks, and the outer seven
cost eight.  The far positive half-plane costs another eight.  Each
other occupied negative line outside the square consumes at least two.
-/
namespace LangtonsAnt.LowBlack.WideNotch
open BoardTrace VirginCorner Hamming

/- The frontier argument works at the last changed cell itself:
one need not require a mark *beyond* it. -/
theorem charge_at_edge {d m : Nat} (h : Charge d m) {s : State} {n R : Nat}
    (hs : Small R s.pos) (ht : Small R (run s n).pos) (hf : ∀ p, s.board p = true → Small R p)
    {r : Direction} {p : Point}
    (hp : (R : Int)+d+1 ≤ (rotatePoint r p).1) (hb : (run s n).board p = true) : Arm (run s n) R m r := by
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
    have hh := TraceHull.untouched v n (rotatePoint r p)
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

def Sparse (R : Nat) (v : State) : Prop :=
  ∀ xs : List Point, xs.Nodup → (∀ p ∈ xs, ¬ Small R p ∧ v.board p = true) → xs.length ≤ 17

structure Thin (R : Nat) (v : State) : Prop where
  finite : FiniteSupport v.board
  sparse : Sparse R v
  partner : ∀ b p, R < (coord b p).natAbs → v.board p = true →
    ∃ q, q ≠ p ∧ coord b q = coord b p ∧ v.board q = true
  band : ∀ {d m : Nat}, Charge d m → ∀ (r : Direction) (B : Nat), R ≤ B → ∀ p : Point, (B : Int)+d+1 ≤ (rotatePoint r p).1 →
    v.board p = true → Arm v B m r

private theorem bound {R : Nat} {p : Point} (h : Small R p) (b : Bool) :
    (coord b p).natAbs ≤ R := by
  cases b
  · exact h.1
  · exact h.2

theorem thin_of_reverse {v : State} {R n : Nat}
    (hs : Small R (back (run v n)).pos) (ht : Small R (back v).pos)
    (hf : ∀ p, (run v n).board p = true → Small R p)
    (hm : FiniteSupport v.board) (hc : Sparse R v) : Thin R v := by
  refine ⟨hm,hc,?_,?band⟩
  case band =>
    intro d m h r B hB p hp hb
    let s := back (run v n)
    have he : run s n = back v := back_run v n
    have hs' : Small B s.pos := ⟨Nat.le_trans hs.1 hB,Nat.le_trans hs.2 hB⟩
    have ht' : Small B (run s n).pos := by rw [he];exact ⟨Nat.le_trans ht.1 hB,Nat.le_trans ht.2 hB⟩
    have hf' (z : Point) (hz : s.board z = true) : Small B z :=
      ⟨Nat.le_trans (hf z hz).1 hB,Nat.le_trans (hf z hz).2 hB⟩
    have hx := charge_at_edge h hs' ht' hf' hp (by rw [he];exact hb)
    rw [he] at hx
    exact hx
  intro b p hp hb
  let s := back (run v n)
  have he : run s n = back v := back_run v n
  have hn : Small R (run s n).pos := he.symm ▸ ht
  have ht₀ := bound hs b
  have ht₁ := bound hn b
  have hw (q : Point) (hq : coord b q = coord b p) : s.board q = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have := bound (hf _ hh) b
    omega
  have hp' : (run s n).board p = true := by rw [he];exact hb
  obtain ⟨q,h₀,h₁,h₂⟩ := stripe_partner s n b p (by change coord b (back (run v n)).pos ≠ _;omega)
    (by omega) hw hp'
  rw [he] at h₂
  exact ⟨q,h₀,h₁,h₂⟩

theorem Thin.room {v : State} {R d m : Nat} (h : Thin R v) (b : Bool)
    (fee : Charge d m)
    {p q : Point} (hp : coord b p ≤ -(R : Int)-d-1) (hb : v.board p = true)
    (hq : (R : Int)+7 ≤ coord b q) (hc : v.board q = true)
    {zs : List Point} (hd : zs.Nodup)
    (hd' : ∀ r ∈ zs, coord b p+d < coord b r ∧ coord b r < -(R : Int) ∧ v.board r = true) :
    m+8+zs.length ≤ 17 := by
  let B := (-coord b p-d-1).toNat
  obtain ⟨u,w,hu,hw⟩ : ∃ u w : Direction, (∀ z, (rotatePoint u z).1 = -coord b z) ∧
      (∀ z, (rotatePoint w z).1 = coord b z) := by
    cases b
    · exact ⟨.south,.north,fun _ => rfl,fun _ => rfl⟩
    · exact ⟨.west,.east,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨xs,hx,lx,mx⟩ := h.band fee u B (by unfold B;omega) p (by rw [hu];unfold B;omega) hb
  obtain ⟨ys,hy,ly,my⟩ := h.band eight_charge w R (Nat.le_refl _) q (by rw [hw];omega) hc
  have hx' (z : Point) (hz : z ∈ xs) : coord b z ≤ coord b p+d := by
    have hh := (mx z hz).1
    rw [hu] at hh
    unfold B at hh;omega
  have hy' (z : Point) (hz : z ∈ ys) : (R : Int) < coord b z := by
    have hh := (my z hz).1
    rwa [hw] at hh
  have hxy : (xs++ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hx,hy,fun z hz t ht he => ?_⟩
    subst t
    have := hx' z hz
    have := hy' z ht
    omega
  have hu' : (zs++(xs++ys)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hd,hxy,fun z hz t ht he => ?_⟩
    subst t
    obtain ⟨h₀,h₁,_⟩ := hd' _ hz
    rcases List.mem_append.mp ht with hh | hh
    · have := hx' _ hh;omega
    · have := hy' _ hh;omega
  have hh := h.sparse _ hu' (by
    intro z hz
    rcases List.mem_append.mp hz with hw | hw
    · obtain ⟨_,h₁,h₂⟩ := hd' _ hw
      exact ⟨fun hj => by have := bound hj b;omega,h₂⟩
    rcases List.mem_append.mp hw with hl | hl
    · have := hx' _ hl
      exact ⟨fun hj => by have := bound hj b;omega,(mx _ hl).2⟩
    · have := hy' _ hl
      exact ⟨fun hj => by have := bound hj b;omega,(my _ hl).2⟩)
  simp only [List.length_append] at hh
  omega

end LangtonsAnt.LowBlack.WideNotch
