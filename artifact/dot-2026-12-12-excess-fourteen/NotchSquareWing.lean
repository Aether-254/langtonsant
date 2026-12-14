import NotchSquareSound
import NotchCapRoof

/-!
# Charging the exceptional same-sign pair

Use the 4 × 4 test at the top of the east wing. Its sole exception
forces four marks on column X−2 by the signed stripe law. The two
outer columns already contain four others by the fresh-front theorem.
-/
namespace LangtonsAnt.LowBlack.Square
open BoardTrace VirginCorner TraceHull
open Caps (Wing)

variable {s : State} {n R : Nat} {X Y : Int} (h : Wing s n R false X Y)
include h

private theorem rim (p : Point) (hb : (run s n).board p = true)
    (hx : (R : Int) < p.1) : X-2 ≤ p.1 ∧ p.1 ≤ X ∧ p.2 ≤ Y :=
  h.rim p hb hx

private theorem roof (i : Nat) (hi : i ≤ n) (hd : (R : Int) < (run s i).pos.1) :
    (run s i).pos.1 ≤ X ∧ (run s i).pos.2 ≤ Y := by
  obtain ⟨j,_,hx,hy,hm⟩ := orthant s n i hi .north
  simp only [rotatePoint] at hx hy
  rcases hm with he | he | he
  · rw [he] at hx
    have := h.start.1
    omega
  · rw [he] at hx
    have := h.stop.1
    omega
  · have ht : (run s n).board (run s j).pos = true := by
      cases hn : (run s n).board (run s j).pos
      case true => rfl
      have hg : s.board (run s j).pos = true := by
        cases hh : s.board (run s j).pos <;> simp [hn,hh] at he ⊢
      have := (h.fresh _ hg).1
      omega
    have := rim h _ ht (by omega)
    omega

private theorem eight
    (hx : ∃ z : Point, z.1 = X ∧ (run s n).board z = true)
    (hp : (run s n).board (X-2,Y) = true) (hq : (run s n).board (X-2,Y-2) = true) :
    ∃ xs : List Point, xs.Nodup ∧ 8 ≤ xs.length ∧
      ∀ p ∈ xs, (R : Int) < p.1 ∧ (run s n).board p = true := by
  have hf := h.far
  have hs := h.start.1
  have ht := h.stop.1
  have hw (p : Point) (hz : X-2 ≤ p.1) : s.board p = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    have := (h.fresh p hb).1;omega
  obtain ⟨xs,hd,hc,hsum⟩ := Wide.column (s := s) (n := n) (X := X-2)
    (by omega) (by omega) (fun p hh => hw p (by omega))
  have hl : 4 ≤ xs.length := by
    refine paired_cost ((hc _).mpr ⟨rfl,hp⟩) ((hc _).mpr ⟨rfl,hq⟩) ?_ ?_ hsum
    · intro he
      have := congrArg Prod.snd he
      simp only [] at this;omega
    · unfold checkerSign
      simp only []
      split <;> split <;> omega
  have hm (p : Point) (hb : (run s n).board p = true) : p.1 ≤ X := by
    by_cases hh : (R : Int) < p.1
    · exact (rim h p hb hh).2.1
    · omega
  obtain ⟨ys,he,hy,hg⟩ := edge_four (s := s) (n := n) (Y := X)
    (by omega) (by omega) (fun p hh => hw p (by omega)) hm hx
  refine ⟨xs++ys,?_,by rw [List.length_append];omega,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨hd,he,fun a ha b hb hab => ?_⟩
    subst b
    have := ((hc _).mp ha).1
    have := (hg _ hb).1
    omega
  · intro p hmem
    rcases List.mem_append.mp hmem with hh | hh
    · obtain ⟨ha,hb⟩ := (hc p).mp hh
      exact ⟨by omega,hb⟩
    · obtain ⟨ha,_,hb⟩ := hg p hh
      exact ⟨by omega,hb⟩

theorem endpoint (hx : ∃ z : Point, z.1 = X ∧ (run s n).board z = true) :
    (∃ xs : List Point, xs.Nodup ∧ 3 ≤ xs.length ∧
      ∀ p ∈ xs, (R : Int) < p.1 ∧ -(R : Int)-3 ≤ p.2 ∧ (run s n).board p = true) ∨
    (∃ xs : List Point, xs.Nodup ∧ 8 ≤ xs.length ∧
      ∀ p ∈ xs, (R : Int) < p.1 ∧ (run s n).board p = true) := by
  let w : Point := (3-X,3-Y)
  let u := translate w s
  have hf := h.far
  have hh := h.high
  have hb (q : Point) : (run u n).board q = (run s n).board (subPoint q w) := by
    unfold u;rw [translate_run];rfl
  have hs : ¬ Inside u.pos := by
    have := h.start.1
    simp only [Inside,u,w,translate,addPoint];omega
  have ht : ¬ Inside (run u n).pos := by
    have := h.stop.1
    unfold u;rw [translate_run]
    simp only [Inside,w,translate,addPoint];omega
  have hi (q : Point) (hq : Inside q) : u.board q = false := by
    apply Bool.eq_false_iff.mpr
    intro hm
    have := (h.fresh (subPoint q w) hm).1
    simp only [subPoint,w] at this
    unfold Inside at hq;omega
  have hl (i : Nat) (he : i ≤ n) : Legal (run u i).pos := by
    have := roof h i he
    unfold u;rw [translate_run]
    simp only [Legal,translate,addPoint,w];omega
  have hg (q : Point) (hq : Inside q) (he : q.1 = 0) : (run u n).board q = false := by
    rw [hb]
    apply Bool.eq_false_iff.mpr
    intro hm
    have := rim h _ hm (by simp only [subPoint,w];omega)
    simp only [subPoint,w] at this;omega
  obtain ⟨p,hp,hpx,hpy⟩ := h.witness
  have hm := rim h p hp hpx
  have he : ∃ z, Inside z ∧ z.2 = 3 ∧ (run u n).board z = true := by
    refine ⟨addPoint w p,?_,?_,by rw [hb,subPoint_addPoint];exact hp⟩ <;>
      simp only [Inside,w,addPoint] <;> omega
  rcases cap_three u n hs ht hi hl hg he with ⟨xs,hd,lx,mx⟩ | ⟨ha,hb'⟩
  · left
    let f := fun p => subPoint p w
    refine ⟨xs.map f,?_,by rwa [List.length_map],?_⟩
    · apply List.nodup_iff_pairwise_ne.mpr
      apply (List.nodup_iff_pairwise_ne.mp hd).map f
      intro a b hn heq
      exact hn (by simpa only [f,addPoint_subPoint] using congrArg (addPoint w) heq)
    · intro a ha
      obtain ⟨b,hb',rfl⟩ := List.mem_map.mp ha
      obtain ⟨hi',ht'⟩ := mx _ hb'
      rw [hb] at ht'
      unfold Inside at hi'
      refine ⟨?_,?_,ht'⟩ <;> simp only [subPoint,f,w] <;> omega
  · right
    apply eight h hx
    · rw [hb,show subPoint (1,3) w = (X-2,Y) by
        apply Prod.ext <;> simp only [subPoint,w] <;> omega] at ha
      exact ha
    · rw [hb,show subPoint (1,1) w = (X-2,Y-2) by
        apply Prod.ext <;> simp only [subPoint,w] <;> omega] at hb'
      exact hb'

end LangtonsAnt.LowBlack.Square
