import OuterProject
import OuterSound

/-!
## A rejecting window forbids a sparse terminal triple

The trace hull excludes only visits that would cross one of the two
local walls.  No global wall, rectangular trajectory or bound on the
number of intervening moves is assumed.  The mask check is exact even
when some of the three listed terminal cells coincide.
-/
namespace LangtonsAnt.LowBlack.OuterCap
open VirginCorner

structure Triple (s : State) (n : Nat) (b : Bool) (p q r : Point) : Prop where
  start : ¬ scope b s.pos
  stop : ¬ scope b (run s n).pos
  white : ∀ x, scope b x → s.board x = false
  black : ∀ x, scope b x → ((run s n).board x = true ↔ x = p ∨ x = q ∨ x = r)

def Accepted := ∀ box, Verified box (cover box)

variable {s : State} {n : Nat} {b : Bool} {p q r : Point} {w : Window}

private theorem cone {x : Point} (h : compatible b (axisParity s) w)
    (hx : 0 ≤ (point w x).1) (hy : (point w x).2 < (height w.shape : Int)) :
    scope b x := by
  unfold compatible at h
  simp only [point,addPoint] at hx hy
  unfold scope
  omega

private theorem inside {x : Point} (h : compatible b (axisParity s) w)
    (hx : Inside w.shape x) : scope b (subPoint x w.shift) := by
  exact cone h (by simpa only [point,addPoint_subPoint] using hx.1)
    (by simpa only [point,addPoint_subPoint] using hx.2.2.2)

private theorem walls (t : Triple s n b p q r) (h : compatible b (axisParity s) w)
    (hw : Legal w.shape (point w p) ∧ Legal w.shape (point w q) ∧ Legal w.shape (point w r))
    (i : Nat) (hi : i ≤ n) : Legal w.shape (run (translate w.shift s) i).pos := by
  rw [translate_run]
  change Legal w.shape (point w (run s i).pos)
  intro hx hy
  obtain ⟨j,_,hu,hv,ht⟩ := TraceHull.orthant s n i hi .west
  simp only [rotatePoint] at hu hv
  have ha : 0 ≤ (point w (run s j).pos).1 := by
    simp only [point,addPoint] at hx ⊢;omega
  have hb : (point w (run s j).pos).2 < (height w.shape : Int) := by
    simp only [point,addPoint] at hy ⊢;omega
  have hc := cone h ha hb
  have hl : Legal w.shape (point w (run s j).pos) := by
    rcases ht with he | he | he
    · exact False.elim (t.start (he ▸ hc))
    · exact False.elim (t.stop (he ▸ hc))
    · have hs := t.white _ hc
      have hz : (run s n).board (run s j).pos = true := by
        cases hh : (run s n).board (run s j).pos <;> simp [hs,hh] at he ⊢
      rcases (t.black _ hc).mp hz with he | he | he
      · rw [he];exact hw.1
      · rw [he];exact hw.2.1
      · rw [he];exact hw.2.2
  have hh := hl ha hb
  simp only [point,addPoint] at hh ⊢
  omega

private theorem paint_iff (x : Point) (i : Nat) :
    (paint w x).testBit i = true ↔ Inside w.shape (point w x) ∧ idx w.shape (point w x) = i := by
  by_cases hh : Inside w.shape (point w x)
  · simp [paint,hh,Nat.testBit_two_pow]
  · simp [paint,hh]

private theorem identify (t : Triple s n b p q r) (h : compatible b (axisParity s) w)
    {m : Nat} (hm : Matches w.shape (translate w.shift (run s n)) m) :
    m = image w p q r := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [image,Nat.testBit_or,Bool.or_eq_true,paint_iff]
  have hl (z : Point) (hz : Inside w.shape z) :
      m.testBit (idx w.shape z) = true ↔ z = point w p ∨ z = point w q ∨ z = point w r := by
    rw [← hm.exact_bit z hz]
    change (run s n).board (subPoint z w.shift) = true ↔ _
    rw [t.black _ (inside h hz)]
    have hq (x : Point) : subPoint z w.shift = x ↔ z = point w x := by
      constructor
      · intro he
        rw [← he,point,addPoint_subPoint]
      · intro he
        rw [he,point]
        simp
    rw [hq,hq,hq]
  constructor
  · intro hi
    obtain ⟨z,hz,hz'⟩ := hm.finite i hi
    rw [← hz'] at hi
    rcases (hl z hz).mp hi with he | he | he
    · subst z;exact .inl (.inl ⟨hz,hz'⟩)
    · subst z;exact .inl (.inr ⟨hz,hz'⟩)
    · subst z;exact .inr ⟨hz,hz'⟩
  · rintro ((⟨hx,hx'⟩|⟨hx,hx'⟩)|⟨hx,hx'⟩)
    · rw [← hx'];exact (hl _ hx).mpr (.inl rfl)
    · rw [← hx'];exact (hl _ hx).mpr (.inr (.inl rfl))
    · rw [← hx'];exact (hl _ hx).mpr (.inr (.inr rfl))

theorem forbidden (hv : Accepted) (t : Triple s n b p q r)
    (hh : reject b (axisParity s) w p q r = true) : False := by
  simp only [reject,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hh
  obtain ⟨⟨⟨⟨h,hp⟩,hq⟩,hr⟩,hn⟩ := hh
  let u := translate w.shift s
  have ha : axisParity u = 0 := by
    have hx := h.2.2
    simp only [u,axisParity,weight,translate,addPoint] at hx ⊢
    omega
  have hs : ¬ Inside w.shape u.pos := by
    intro hx
    exact t.start (cone h hx.1 hx.2.2.2)
  have ht : ¬ Inside w.shape (run u n).pos := by
    unfold u;rw [translate_run]
    intro hx
    exact t.stop (cone h hx.1 hx.2.2.2)
  have hi (x : Point) (hx : Inside w.shape x) : u.board x = false :=
    t.white _ (inside h hx)
  obtain ⟨m,he,hm⟩ := outcome u n (hv w.shape) ha hs ht hi (walls t h ⟨hp,hq,hr⟩)
  unfold u at hm
  rw [translate_run] at hm
  rw [identify t h hm,hn] at he
  contradiction

end LangtonsAnt.LowBlack.OuterCap
