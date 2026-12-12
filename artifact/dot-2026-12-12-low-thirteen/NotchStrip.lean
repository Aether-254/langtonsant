import NotchBarrier
import LowTwelve

/-!
# Thirteen remote marks leave no room for an extra remote line

Each occupied row or column outside a protected square has a partner.
When there are distant marks on both ends of an axis, the outer three
lines on one end and the far half-plane on the other cost six each.
An additional occupied line between them would cost at least two.
-/
namespace LangtonsAnt.LowBlack.Notch
open BoardTrace VirginCorner

def Sparse (R : Nat) (v : State) : Prop :=
  ∀ xs : List Point, xs.Nodup → (∀ p ∈ xs, ¬ Small R p ∧ v.board p = true) → xs.length ≤ 13

structure Thin (R : Nat) (v : State) : Prop where
  finite : FiniteSupport v.board
  sparse : Sparse R v
  partner : ∀ b p, R < (coord b p).natAbs → v.board p = true →
    ∃ q, q ≠ p ∧ coord b q = coord b p ∧ v.board q = true
  band : ∀ (d : Direction) (B : Nat), R ≤ B → ∀ p : Point, (B : Int)+3 ≤ (rotatePoint d p).1 →
    v.board p = true → Arm v B 6 d

private theorem bound {R : Nat} {p : Point} (h : Small R p) (b : Bool) :
    (coord b p).natAbs ≤ R := by
  cases b
  · exact h.1
  · exact h.2

private theorem band_of_reverse {s v : State} {R n : Nat}
    (he : run s n = back v)
    (hs : Small R s.pos) (ht : Small R (back v).pos)
    (hf : ∀ p, s.board p = true → Small R p) (d : Direction) (B : Nat) (hB : R ≤ B)
    (p : Point) (hp : (B : Int)+3 ≤ (rotatePoint d p).1) (hb : v.board p = true) :
    Arm v B 6 d := by
  let w := rotateState d s
  have ha : w.pos.1 < (B : Int)+3-2 := by
    change (rotatePoint d s.pos).1 < _
    have := hs.rotated d;omega
  have hz : (run w n).pos.1 < (B : Int)+3-2 := by
    unfold w;rw [rotate_run,he]
    change (rotatePoint d (back v).pos).1 < _
    have := ht.rotated d;omega
  have fresh (q : Point) (hq : (B : Int)+3-2 ≤ q.1) : w.board q = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have hl := (hf (rotatePoint (inverseRotation d) q) hh).rotated d
    rw [inverse_rotatePoint] at hl;omega
  have hw : (run w n).board (rotatePoint d p) = true := by
    unfold w;rw [rotate_run,he]
    simpa only [rotateState,rotatePoint_inverse,back] using hb
  obtain ⟨xs,hd,hl,hx⟩ := Wide.black_far ha hz fresh ⟨_,hp,hw⟩
  let f := rotatePoint (inverseRotation d)
  refine ⟨xs.map f,?_,by rw [List.length_map];exact hl,?_⟩
  · apply List.nodup_iff_pairwise_ne.mpr
    apply (List.nodup_iff_pairwise_ne.mp hd).map f
    intro a b hn heq
    exact hn (by simpa only [f,inverse_rotatePoint] using congrArg (rotatePoint d) heq)
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hg,hh⟩ := hx a ha
    unfold w at hh
    rw [rotate_run,he] at hh
    exact ⟨by unfold f;rw [inverse_rotatePoint];omega,hh⟩

theorem thin_of_reverse {v : State} {R n : Nat}
    (hs : Small R (back (run v n)).pos) (ht : Small R (back v).pos)
    (hf : ∀ p, (run v n).board p = true → Small R p)
    (hm : FiniteSupport v.board) (hc : Sparse R v) : Thin R v := by
  refine ⟨hm,hc,?_,band_of_reverse (back_run v n) hs ht hf⟩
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

theorem Thin.strip {v : State} {R : Nat} (h : Thin R v) (b : Bool)
    {p q r : Point} (hp : coord b p ≤ -(R : Int)-3) (hb : v.board p = true)
    (hq : (R : Int)+3 ≤ coord b q) (hc : v.board q = true)
    (hr : coord b r < -(R : Int)) (hd : v.board r = true) :
    coord b r ≤ coord b p+2 := by
  apply Int.le_of_not_gt
  intro ht
  let B := (-coord b p-3).toNat
  obtain ⟨u,w,hu,hw⟩ : ∃ u w : Direction, (∀ z, (rotatePoint u z).1 = -coord b z) ∧
      (∀ z, (rotatePoint w z).1 = coord b z) := by
    cases b
    · exact ⟨.south,.north,fun _ => rfl,fun _ => rfl⟩
    · exact ⟨.west,.east,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨xs,hx,lx,mx⟩ := h.band u B (by unfold B;omega) p (by rw [hu];unfold B;omega) hb
  obtain ⟨ys,hy,ly,my⟩ := h.band w R (Nat.le_refl _) q (by rw [hw];omega) hc
  obtain ⟨a,ha,he,hf⟩ := h.partner b r (by omega) hd
  have hx' (z : Point) (hz : z ∈ xs) : coord b z ≤ coord b p+2 := by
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
  have hout (z : Point) (hz : coord b z = coord b r) : z ∉ xs++ys := by
    intro hm
    rcases List.mem_append.mp hm with h | h
    · have := hx' z h;omega
    · have := hy' z h;omega
  have hu' : (a::r::(xs++ys)).Nodup := by
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
    exact ⟨fun hh => hh.elim ha (hout a he),hout r rfl,hxy⟩
  have hh := h.sparse _ hu' (by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨fun hh => by have := bound hh b;omega,hf⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨fun hh => by have := bound hh b;omega,hd⟩
    rcases List.mem_append.mp hz with hh | hh
    · have := hx' _ hh
      exact ⟨fun hj => by have := bound hj b;omega,(mx _ hh).2⟩
    · have := hy' _ hh
      exact ⟨fun hj => by have := bound hj b;omega,(my _ hh).2⟩)
  simp only [List.length_cons,List.length_append] at hh
  omega


private theorem first_line {v : State} (h : FiniteSupport v.board)
    {p : Point} (hp : v.board p = true) (b : Bool) :
    ∃ q, v.board q = true ∧ ∀ r, v.board r = true → coord b q ≤ coord b r := by
  obtain ⟨xs,hx⟩ := h
  let ys := (xs.filter v.board).map (coord b)
  have hm (r : Point) (hr : v.board r = true) : coord b r ∈ ys :=
    List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hx _ hr,hr⟩,rfl⟩
  obtain ⟨q,hq,he⟩ := List.mem_map.mp (List.min_mem (List.ne_nil_of_mem (hm p hp)))
  refine ⟨q,(List.mem_filter.mp hq).2,fun r hr => ?_⟩
  rw [he]
  exact List.min_le_of_mem (hm _ hr)

theorem Thin.patch {v : State} {R : Nat} (h : Thin R v) {p q : Point}
    (hp : p.1 ≤ -(R : Int)-16 ∧ p.2 ≤ -(R : Int)-16) (hb : v.board p = true)
    (hq : (R : Int)+3 ≤ q.1 ∧ (R : Int)+3 ≤ q.2) (hc : v.board q = true) :
    ∃ z, (∀ r, v.board r = true → NorthEast z r) ∧ Near z p ∧ Clear z v := by
  obtain ⟨a,ha,hx⟩ := first_line h.finite hb false
  obtain ⟨d,hd,hy⟩ := first_line h.finite hb true
  change ∀ r, v.board r = true → a.1 ≤ r.1 at hx
  change ∀ r, v.board r = true → d.2 ≤ r.2 at hy
  have h₁ := hx p hb
  have h₂ := hy p hb
  have hl (r : Point) (hr : r.1 < -(R : Int)) (ht : r.2 < -(R : Int))
      (hs : v.board r = true) : Near (a.1,d.2) r :=
    ⟨h.strip false (p := a) (show a.1 ≤ _ by omega) ha hq.1 hc hr hs,
     h.strip true (p := d) (show d.2 ≤ _ by omega) hd hq.2 hc ht hs⟩
  refine ⟨(a.1,d.2),fun r hr => ⟨hx r hr,hy r hr⟩,hl p (by omega) (by omega) hb,?_⟩
  intro r _ hr _ ht hs
  exact hl r (by dsimp at hr;omega) (by dsimp at ht;omega) hs

theorem Thin.blocked {v : State} {R n i : Nat} (h : Thin R v)
    (hc : BlackContact blank v i) (hi : 12080 ≤ i) (hin : i ≤ n)
    (hp : (run blank i).pos.1 ≤ -(R : Int)-300 ∧ (run blank i).pos.2 ≤ -(R : Int)-300)
    {q : Point} (hq : (R : Int)+3 ≤ q.1 ∧ (R : Int)+3 ≤ q.2) (hb : v.board q = true)
    (he : Small R (run v n).pos) (hf : ∀ p, (run v n).board p = true → Small R p) : False := by
  obtain ⟨z,hs,hm,hv⟩ := h.patch ⟨by omega,by omega⟩ hc.black hq hb
  have hz := hs _ hc.black
  have ha : ∀ p, Small R p → NorthEast z p := by
    simp only [Small,NorthEast] at hz ⊢
    intro p h;omega
  apply obstruction hc hi hin (by unfold NorthEast at hz;omega) hm hv hs _ (by
    unfold NorthEast at hz;unfold Small at he;omega)
  intro j hj
  obtain ⟨a,_,hx,hy,ht⟩ := TraceHull.orthant v n j hj .south
  have hh : NorthEast z (run v a).pos := by
    rcases ht with ht | ht | ht
    · rw [ht,hc.pos]
      exact ha (0,0) (by simp [Small])
    · rw [ht];exact ha _ he
    · by_cases hm : v.board (run v a).pos = true
      · exact hs _ hm
      · apply ha
        apply hf
        cases hu : (run v n).board (run v a).pos <;> cases hw : v.board (run v a).pos <;>
          simp [hu,hw] at ht hm ⊢
  simp only [rotatePoint,NorthEast] at hx hy hh ⊢
  omega

end LangtonsAnt.LowBlack.Notch

