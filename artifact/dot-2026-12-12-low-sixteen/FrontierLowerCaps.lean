import FrontierSevenFrame
import FrontierGateSound
import FrontierShortACheck
import FrontierShortBCheck
import FrontierSixCheck

/-! ## Height and lower endpoint of an underpaid seven-column excursion -/

namespace LangtonsAnt.VirginCorner.SevenBand
open Gate TraceHull

theorem sub_nodup {xs : List Point} (w : Point) (hd : xs.Nodup) :
    (xs.map (fun p => subPoint p w)).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply (List.nodup_iff_pairwise_ne.mp hd).map (fun p => subPoint p w)
  intro a b hn heq
  exact hn (by simpa only [addPoint_subPoint] using congrArg (addPoint w) heq)

private def shift (b : Box) (X L : Int) : Point := ((width b : Int)-1-X,-L)

variable {s : State} {n : Nat} {X L U : Int} (h : Frame s n X L U)
include h

private theorem project (b : Box) (hb : b = .short → U < L+6)
    {c : Cover} (hv : Verified b (axisParity (translate (shift b X L) s)) c) :
    ∃ m, terminal b m = true ∧ (cells b m).Nodup ∧
      ∀ p, p ∈ cells b m ↔ Gate.Inside b p ∧ (run s n).board (subPoint p (shift b X L)) = true := by
  have hw : 6 ≤ (width b : Int) ∧ (width b : Int) ≤ 7 := by cases b <;> decide
  let w := shift b X L
  let u := translate w s
  have hs : ¬ Gate.Inside b u.pos := by
    have := h.start
    simp only [Gate.Inside,u,w,shift,translate,addPoint];omega
  have ht : ¬ Gate.Inside b (run u n).pos := by
    have := h.stop
    unfold u;rw [translate_run]
    simp only [Gate.Inside,w,shift,translate,addPoint];omega
  have hi (q : Point) (hq : Gate.Inside b q) : u.board q = false := by
    apply h.fresh (subPoint q w)
    simp only [Gate.Inside,subPoint,w,shift] at hq ⊢;omega
  have hl (i : Nat) (he : i ≤ n) : Gate.Legal b (run u i).pos := by
    have hx := h.outer i he
    have hy := h.span i he
    unfold u;rw [translate_run]
    simp only [Gate.Legal,translate,addPoint,w,shift]
    have hh : b = .short → (height b : Int) = 6 := by intro he;subst b;rfl
    refine ⟨fun _ => by omega,fun hx => ⟨by omega,fun hs => ?_⟩⟩
    have := hb hs
    have := hh hs
    omega
  obtain ⟨m,hm,hd,hc⟩ := outcome u n hv hs ht hi hl
  refine ⟨m,hm,hd,fun p => ?_⟩
  rw [hc]
  unfold u;rw [translate_run];rfl

theorem Frame.tall : L+6 ≤ U := by
  apply Int.le_of_not_gt
  intro hu
  have hv : ∃ c, Verified .short (axisParity (translate (shift .short X L) s)) c := by
    have ha : ∀ v : State, axisParity v = 0 ∨ axisParity v = 1 := by intro v;unfold axisParity;omega
    rcases ha (translate (shift .short X L) s) with he | he
    · rw [he];exact ⟨_,ShortA.certified⟩
    · rw [he];exact ⟨_,ShortB.certified⟩
  obtain ⟨c,hc⟩ := hv
  obtain ⟨m,hm,_,hp⟩ := project h .short (fun _ => hu) hc
  obtain ⟨p,hx,hb⟩ := h.tip
  have hy : L ≤ p.2 ∧ p.2 ≤ U := by
    apply Classical.byContradiction
    intro hh
    have hz := untouched s n p (fun i hi he => hh (by
      have ha := h.span i (by omega)
      rw [he] at ha
      exact ha (by omega)))
    rw [hz,h.fresh _ (by omega)] at hb;contradiction
  have he : (cells .short m).any (fun p => decide (p.1 = 6)) = true := by
    let w := shift .short X L
    refine List.any_eq_true.mpr ⟨addPoint w p,(hp _).mpr ⟨?_,?_⟩,?_⟩
    · simp only [Gate.Inside,shift,w,width,height,addPoint];omega
    · simpa only [w,subPoint_addPoint] using hb
    · apply decide_eq_true
      simp only [shift,w,width,addPoint];omega
  simp [terminal,he] at hm

def Bottom (s : State) (n : Nat) (X L : Int) : Prop :=
  ∃ xs : List Point, xs.Nodup ∧ 4 ≤ xs.length ∧
    ∀ p ∈ xs, X-6 ≤ p.1 ∧ p.2 ≤ L+2 ∧ (run s n).board p = true

private theorem lower (b : Box) (hb : b ≠ .short) {c : Cover}
    (hv : Verified b (axisParity (translate (shift b X L) s)) c) : Bottom s n X L := by
  obtain ⟨m,hm,hd,hp⟩ := project h b (fun he => (hb he).elim) hv
  have hw : 6 ≤ (width b : Int) ∧ (width b : Int) ≤ 7 ∧ (height b : Int) = 3 := by
    cases b <;> first | contradiction | decide
  let w := shift b X L
  have hg : (cells b m).any (fun p => decide (p.1 + 3 < (width b : Int))) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨q,hq,hq'⟩ := List.any_eq_true.mp hh
    obtain ⟨hi,he⟩ := (hp q).mp hq
    have := of_decide_eq_true hq'
    have hq : (run s n).board (subPoint q w) = false := by
      apply h.gap <;> simp only [Gate.Inside,subPoint,w,shift] at hi ⊢ <;> omega
    rw [hq] at he;contradiction
  obtain ⟨p,hx,ha,hy,he⟩ := h.low
  have ht : (cells b m).any (fun p => decide (p.2 = 0)) = true := by
    refine List.any_eq_true.mpr ⟨addPoint w p,(hp _).mpr ⟨?_,?_⟩,?_⟩
    · simp only [Gate.Inside,shift,w,addPoint];omega
    · simpa only [w,subPoint_addPoint] using he
    · apply decide_eq_true
      simp only [shift,w,addPoint];omega
  simp only [terminal,hb,ite_false,hg,ht,Bool.not_true,Bool.false_or,decide_eq_true_eq] at hm
  refine ⟨(cells b m).map (fun q => subPoint q w),sub_nodup w hd,by rwa [List.length_map],?_⟩
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hi,he⟩ := (hp _).mp hr
  refine ⟨?_,?_,he⟩ <;> simp only [Gate.Inside,subPoint,w,shift] at hi ⊢ <;> omega

theorem Frame.bottom {c : Cover} (hv : Verified .seven 0 c) : Bottom s n X L := by
  have he : axisParity (translate (shift .seven X L) s) = 0 ∨
      axisParity (translate (shift .six X L) s) = 0 := by
    let q : Int := if s.dir.horizontal = true then 1 else 0
    change (7-1-X+s.pos.1+(-L+s.pos.2)+q) % 2 = 0 ∨
      (6-1-X+s.pos.1+(-L+s.pos.2)+q) % 2 = 0
    have pair (z : Int) : (1+z) % 2 = 0 ∨ z % 2 = 0 := by
      have hm : 0 ≤ z % 2 := Int.emod_nonneg _ (by decide)
      have hx : z % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
      rw [Int.add_emod]
      omega
    rw [show 7-1-X+s.pos.1+(-L+s.pos.2)+q =
      1+(6-1-X+s.pos.1+(-L+s.pos.2)+q) by omega]
    exact pair _
  rcases he with he | he
  · exact lower h .seven (by decide) (c := c) (by rw [he];exact hv)
  · exact lower h .six (by decide) (c := Six.masks) (by rw [he];exact Six.certified)

end LangtonsAnt.VirginCorner.SevenBand
