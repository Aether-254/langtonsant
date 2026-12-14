import FrontierSevenFrame
import NotchSquareSound

/-!
## The upper endpoint

The 4×4 test gives three marks unless two of the same checker sign
are present on the third-last column.  That alternative costs four
on its own column and four on the two outer ones, already too many.
-/

namespace LangtonsAnt.VirginCorner.SevenBand
open BoardTrace LowBlack.Square

def Top (s : State) (n : Nat) (X U : Int) : Prop :=
  ∃ xs : List Point, xs.Nodup ∧ 3 ≤ xs.length ∧
    ∀ p ∈ xs, X-6 ≤ p.1 ∧ U-3 ≤ p.2 ∧ (run s n).board p = true

variable {s : State} {n : Nat} {X L U : Int} (h : Frame s n X L U)
include h

private theorem no_pair (hp : (run s n).board (X-2,U) = true)
    (hq : (run s n).board (X-2,U-2) = true) : False := by
  have hs := h.start
  have ht := h.stop
  obtain ⟨xs,hd,hc,hsum⟩ := Wide.column (s := s) (n := n) (X := X-2)
    (by omega) (by omega) (fun p hh => h.fresh p (by omega))
  have hl : 4 ≤ xs.length := by
    refine paired_cost ((hc _).mpr ⟨rfl,hp⟩) ((hc _).mpr ⟨rfl,hq⟩) ?_ ?_ hsum
    · intro he
      have := congrArg Prod.snd he
      simp only [] at this;omega
    · unfold checkerSign
      simp only []
      split <;> split <;> omega
  obtain ⟨ys,he,hy,hg⟩ := edge_four (s := s) (n := n) (Y := X)
    (by omega) (by omega) (fun p hh => h.fresh p (by omega)) h.toRim.bound h.tip
  have hd' : (xs++ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hd,he,fun a ha b hb hab => ?_⟩
    subst b
    have := ((hc _).mp ha).1
    have := (hg _ hb).1
    omega
  have hm : ∀ p ∈ xs++ys, X-6 ≤ p.1 ∧ (run s n).board p = true := by
    intro p hmem
    rcases List.mem_append.mp hmem with hh | hh
    · obtain ⟨ha,hb⟩ := (hc p).mp hh
      exact ⟨by omega,hb⟩
    · obtain ⟨ha,_,hb⟩ := hg p hh
      exact ⟨by omega,hb⟩
  have hh := h.few _ hd' hm
  rw [List.length_append] at hh;omega

theorem Frame.top : Top s n X U := by
  let w : Point := (3-X,3-U)
  let u := translate w s
  have hb (q : Point) : (run u n).board q = (run s n).board (subPoint q w) := by
    unfold u;rw [translate_run];rfl
  have hs : ¬ LowBlack.Square.Inside u.pos := by
    have := h.start
    simp only [LowBlack.Square.Inside,u,w,translate,addPoint];omega
  have ht : ¬ LowBlack.Square.Inside (run u n).pos := by
    have := h.stop
    unfold u;rw [translate_run]
    simp only [LowBlack.Square.Inside,w,translate,addPoint];omega
  have hi (q : Point) (hq : LowBlack.Square.Inside q) : u.board q = false := by
    apply h.fresh (subPoint q w)
    simp only [LowBlack.Square.Inside,subPoint,w] at hq ⊢;omega
  have hl (i : Nat) (he : i ≤ n) : LowBlack.Square.Legal (run u i).pos := by
    have := h.outer i he
    have := h.span i he
    unfold u;rw [translate_run]
    simp only [LowBlack.Square.Legal,translate,addPoint,w];omega
  have hg (q : Point) (_ : LowBlack.Square.Inside q) (he : q.1 = 0) : (run u n).board q = false := by
    rw [hb]
    apply h.gap <;> simp only [subPoint,w] <;> omega
  obtain ⟨p,hpx,hpy,heq,hp⟩ := h.high
  have he : ∃ z, LowBlack.Square.Inside z ∧ z.2 = 3 ∧ (run u n).board z = true := by
    refine ⟨addPoint w p,?_,?_,by rw [hb,subPoint_addPoint];exact hp⟩ <;>
      simp only [LowBlack.Square.Inside,w,addPoint] <;> omega
  rcases cap_three u n hs ht hi hl hg he with ⟨xs,hd,lx,mx⟩ | ⟨ha,hb'⟩
  · let f := fun p => subPoint p w
    refine ⟨xs.map f,?_,by rwa [List.length_map],?_⟩
    · apply List.nodup_iff_pairwise_ne.mpr
      apply (List.nodup_iff_pairwise_ne.mp hd).map f
      intro a b hn heq
      exact hn (by simpa only [f,addPoint_subPoint] using congrArg (addPoint w) heq)
    · intro a ha
      obtain ⟨b,hb',rfl⟩ := List.mem_map.mp ha
      obtain ⟨hi',ht'⟩ := mx _ hb'
      rw [hb] at ht'
      unfold LowBlack.Square.Inside at hi'
      refine ⟨?_,?_,ht'⟩ <;> simp only [subPoint,f,w] <;> omega
  · exfalso
    apply no_pair h
    · rw [hb,show subPoint (1,3) w = (X-2,U) by
        apply Prod.ext <;> simp only [subPoint,w] <;> omega] at ha
      exact ha
    · rw [hb,show subPoint (1,1) w = (X-2,U-2) by
        apply Prod.ext <;> simp only [subPoint,w] <;> omega] at hb'
      exact hb'

end LangtonsAnt.VirginCorner.SevenBand
