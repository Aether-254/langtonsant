import NotchSquareWing
import NotchFlanks

/-!
# Six marks close to two upper witnesses

At a cap of thirteen remote marks the exposed tips still lie in their
last three columns: two new marks on any further column are impossible.
The 4 × 4 test costs three near the eastern tip, since its alternative
costs eight anywhere in the east, disjoint from six in the west.
-/
namespace LangtonsAnt.LowBlack.Caps
open VirginCorner Notch

structure Spare (v : State) (n R : Nat) : Prop where
  start : Small R (back (run v n)).pos
  stop : Small R (back v).pos
  fresh : ∀ p, (run v n).board p = true → Small R p
  finite : FiniteSupport v.board
  sparse : Sparse R v

namespace Spare
variable {v : State} {n R : Nat} (h : Spare v n R)
private def dir (b : Bool) : Direction := if b then .south else .north

private theorem projected (b : Bool) (p : Point) : (rotatePoint (dir b) p).1 = alongX b p := by
  cases b <;> rfl

private theorem reflected (b : Bool) (p : Point) : alongX (!b) p = -alongX b p := by
  cases b <;> simp [alongX]

private theorem outside {b : Bool} {p : Point} {R : Nat} (h : (R : Int) < alongX b p) :
    ¬ Small R p := by
  cases b <;> simp [alongX,Small] at h ⊢ <;> omega

include h

theorem thin : Thin R v :=
  thin_of_reverse h.start h.stop h.fresh h.finite h.sparse

private theorem rim (hw : Flanks v R) (b : Bool) (p : Point) (hp : v.board p = true)
    (hx : (R : Int)+8 ≤ alongX b p) (r : Point) (hr : v.board r = true)
    (hg : (R : Int) < alongX b r) : alongX b p-2 ≤ alongX b r := by
  apply Int.le_of_not_gt
  intro he
  let B := (alongX b p-3).toNat
  obtain ⟨q,hq,hf,_⟩ := hw (!b)
  obtain ⟨xs,hx',lx,mx⟩ := h.thin.band (dir b) B (by unfold B;omega) p
    (by rw [projected];unfold B;omega) hp
  obtain ⟨ys,hy',ly,my⟩ := h.thin.band (dir (!b)) R (Nat.le_refl _) q
    (by rw [projected];omega) hq
  have ha (z : Point) (hz : z ∈ xs) : alongX b p-2 ≤ alongX b z := by
    have hh := (mx _ hz).1
    rw [projected] at hh;unfold B at hh;omega
  have hb (z : Point) (hz : z ∈ ys) : alongX b z < -(R : Int) := by
    have hh := (my _ hz).1
    rw [projected,reflected] at hh;omega
  have hd : (xs++ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hx',hy',fun z hz q hq he => ?_⟩
    subst q
    have := ha z hz
    have := hb z hq
    omega
  obtain ⟨a,ha',he',hf'⟩ := h.thin.partner false r (by
    change R < r.1.natAbs
    unfold alongX at hg;split at hg <;> omega) hr
  have hg' : alongX b a = alongX b r := by
    change a.1 = r.1 at he'
    simp only [alongX,he']
  have hout (z : Point) (hz : alongX b z = alongX b r) : z ∉ xs++ys := by
    intro hq
    rcases List.mem_append.mp hq with hq | hq
    · have := ha z hq;omega
    · have := hb z hq;omega
  have hnod : (a::r::(xs++ys)).Nodup := by
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
    exact ⟨fun hh => hh.elim ha' (hout a hg'),hout r rfl,hd⟩
  have hv := h.sparse _ hnod (by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨outside (b := b) (by omega),hf'⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨outside hg,hr⟩
    rcases List.mem_append.mp hz with hq | hq
    · have := ha z hq
      exact ⟨outside (b := b) (by omega),(mx _ hq).2⟩
    · exact ⟨outside (b := !b) (by rw [reflected];have := hb z hq;omega),(my _ hq).2⟩)
  simp only [List.length_cons,List.length_append] at hv
  omega

private theorem wing (hw : Flanks v R) (b : Bool) :
    ∃ X Y, Wing (back (run v n)) n R b X Y ∧
      ∃ z : Point, alongX b z = X ∧ (run (back (run v n)) n).board z = true := by
  obtain ⟨p,hp,hx,hy⟩ := hw b
  obtain ⟨a,ha,_,h₁⟩ := side_maximum h.finite (alongX b) (alongX b) R p hp (by omega)
  obtain ⟨c,hc,hg,h₂⟩ := side_maximum h.finite Prod.snd (alongX b) R p hp (by omega)
  have hh := h₁ p hp (by omega)
  have hl := h₂ p hp (by omega)
  refine ⟨alongX b a,c.2,⟨h.start,?_,h.fresh,by omega,by omega,?_,?_⟩,
    a,rfl,by rw [back_run];exact ha⟩
  · rw [back_run];exact h.stop
  · rw [back_run];exact ⟨c,hc,hg,rfl⟩
  · rw [back_run]
    intro r hr hg
    exact ⟨h.rim hw b a ha (by omega) r hr hg,h₁ r hr hg,h₂ r hr hg⟩

private theorem east_tip (hw : Flanks v R) :
    ∃ xs : List Point, xs.Nodup ∧ 3 ≤ xs.length ∧
      ∀ p ∈ xs, (R : Int) < p.1 ∧ -(R : Int)-3 ≤ p.2 ∧ v.board p = true := by
  obtain ⟨_,_,hh,ha⟩ := h.wing hw false
  have he := Square.endpoint hh ha
  rw [back_run] at he
  rcases he with he | ⟨xs,hx,lx,mx⟩
  · exact he
  obtain ⟨p,hp,hh',_⟩ := hw true
  change (R : Int)+8 ≤ -p.1 at hh'
  obtain ⟨ys,hy,ly,my⟩ := h.thin.band .south R (Nat.le_refl _) p
    (by simp only [rotatePoint];omega) hp
  have hm (z : Point) (hz : z ∈ ys) : (R : Int) < -z.1 := (my z hz).1
  have hd : (xs++ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hx,hy,fun z hz q hq he => ?_⟩
    subst q
    have := (mx z hz).1
    have := hm z hq
    omega
  have hh' := h.sparse _ hd (by
    intro z hz
    rcases List.mem_append.mp hz with hq | hq
    · exact ⟨outside (b := false) (mx z hq).1,(mx z hq).2⟩
    · exact ⟨outside (b := true) (hm z hq),(my z hq).2⟩)
  rw [List.length_append] at hh';omega

theorem top_six (hw : Flanks v R) :
    ∃ xs : List Point, xs.Nodup ∧ 6 ≤ xs.length ∧
      ∀ p ∈ xs, ¬ Small R p ∧ -(R : Int)-3 ≤ p.2 ∧ v.board p = true := by
  obtain ⟨xs,hx,lx,mx⟩ := h.east_tip hw
  obtain ⟨_,_,ht,_⟩ := h.wing hw true
  obtain ⟨ys,hy,ly,my⟩ := ht.cost_at_top
  rw [back_run] at my
  refine ⟨xs++ys,?_,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨hx,hy,fun z hz q hq he => ?_⟩
    subst q
    have h₁ := (mx z hz).1
    have h₂ := (my z hq).1
    simp [alongX] at h₂;omega
  · change 3 ≤ ys.length at ly
    rw [List.length_append];omega
  · intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · exact ⟨outside (b := false) (mx z hm).1,(mx z hm).2⟩
    · obtain ⟨h₁,h₂,h₃⟩ := my z hm
      exact ⟨outside h₁,by omega,h₃⟩

theorem floor_line (hu : Upper v R) {p r : Point}
    (hp : p.2 ≤ -(R : Int)-6) (hb : v.board p = true)
    (hr : r.2 < -(R : Int)-3) (hd : v.board r = true) : r.2 ≤ p.2+2 := by
  by_cases hh : ∃ q : Point, (R : Int)+3 ≤ q.2 ∧ v.board q = true
  · obtain ⟨q,hq,hc⟩ := hh
    exact h.thin.strip true (p := p) (show p.2 ≤ _ by omega) hb hq hc
      (show r.2 < _ by omega) hd
  have hw : Flanks v R := by
    intro b
    obtain ⟨q,hq,hx,hy,hs⟩ := hu b
    have hn : q.2 < (R : Int)+3 := Int.lt_of_not_ge fun hg => hh ⟨q,hg,hq⟩
    refine ⟨q,hq,?_,hy⟩
    cases b <;> simp [alongX,Small] at hx hs ⊢ <;> omega
  apply Int.le_of_not_gt
  intro he
  let B := (-p.2-3).toNat
  obtain ⟨xs,hx,lx,mx⟩ := h.thin.band .west B (by unfold B;omega) p
    (by simp only [rotatePoint];unfold B;omega) hb
  obtain ⟨ys,hy,ly,my⟩ := h.top_six hw
  have hs (z : Point) (hz : z ∈ xs) : z.2 ≤ p.2+2 := by
    have := (mx _ hz).1
    simp only [rotatePoint,B] at this
    omega
  obtain ⟨a,ha,hg,hf⟩ := h.thin.partner true r (show R < r.2.natAbs by omega) hd
  change a.2 = r.2 at hg
  have hxy : (xs++ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hx,hy,fun z hz q hq he => ?_⟩
    subst q
    have := hs z hz
    have := (my _ hq).2.1
    omega
  have hout (z : Point) (hz : z.2 = r.2) : z ∉ xs++ys := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · have := hs z hm;omega
    · have := (my _ hm).2.1;omega
  have hnod : (a::r::(xs++ys)).Nodup := by
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
    exact ⟨fun hh => hh.elim ha (hout a hg),hout r rfl,hxy⟩
  have hl := h.sparse _ hnod (by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨by unfold Small;omega,hf⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨by unfold Small;omega,hd⟩
    rcases List.mem_append.mp hz with hm | hm
    · have := hs z hm
      exact ⟨by unfold Small;omega,(mx _ hm).2⟩
    · exact ⟨(my _ hm).1,(my _ hm).2.2⟩)
  simp only [List.length_cons,List.length_append] at hl
  omega

end Spare
end LangtonsAnt.LowBlack.Caps
