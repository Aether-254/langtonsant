import VirginWideWall

/-!
# Six marks on the last three columns of a fresh excursion

The innermost of the three columns is either marked, contributing a
pair in addition to the last two columns' four, or unmarked, forcing
six marks on just the last two columns via the 3 × 4 patch.
-/
namespace LangtonsAnt.VirginCorner.Wide
open TraceHull LowBlack

def Frontier (s : State) (n : Nat) (Y : Int) : Prop :=
  ∃ xs : List Point, xs.Nodup ∧ 6 ≤ xs.length ∧
    ∀ q ∈ xs, Y-2 ≤ q.1 ∧ q.1 ≤ Y ∧ (run s n).board q = true

theorem edge_six {s : State} {n : Nat} {Y : Int}
    (hs : s.pos.1 < Y-2) (ht : (run s n).pos.1 < Y-2)
    (hf : ∀ q : Point, Y-2 ≤ q.1 → s.board q = false)
    (hm : ∀ q : Point, (run s n).board q = true → q.1 ≤ Y)
    (he : ∃ p : Point, p.1 = Y ∧ (run s n).board p = true) : Frontier s n Y := by
  by_cases hg : ∀ q : Point, q.1 = Y-2 → (run s n).board q = false
  · have hw : Wall s n Y := ⟨hs,ht,hf,hm,hg⟩
    obtain ⟨xs,hd,hl,hx⟩ := hw.six he
    refine ⟨xs,hd,hl,fun q hq => ?_⟩
    obtain ⟨hy,hb⟩ := hx _ hq
    exact ⟨by omega,hb⟩
  simp only [Classical.not_forall] at hg
  obtain ⟨q,hq,hb⟩ := hg
  have hq' : (run s n).board q = true := by cases h : (run s n).board q <;> simp [h] at hb ⊢
  obtain ⟨a,ha,hx,ha'⟩ := stripe_partner s n false q
    (show s.pos.1 ≠ q.1 by omega) (show (run s n).pos.1 ≠ q.1 by omega)
    (fun r h => hf _ (by change r.1 = q.1 at h;omega)) hq'
  change a.1 = q.1 at hx
  obtain ⟨xs,hd,hl,hx'⟩ := edge_four (by omega) (by omega)
    (fun p h => hf p (by omega)) hm he
  have hu : a ∉ xs := fun h => by have := (hx' _ h).1;omega
  have hv : q ∉ xs := fun h => by have := (hx' _ h).1;omega
  refine ⟨a::q::xs,by simp [ha,hu,hv,hd],by simp only [List.length_cons];omega,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨by omega,by omega,ha'⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨by omega,by omega,hq'⟩
  have := hx' p hp
  exact ⟨by omega,this.2⟩

theorem excursion {s : State} {n : Nat} {X : Int}
    (hs : s.pos.1 < X-2) (ht : (run s n).pos.1 < X-2)
    (hf : ∀ q : Point, X-2 ≤ q.1 → s.board q = false)
    (he : ∃ i ≤ n, X ≤ (run s i).pos.1) :
    ∃ Y ≥ X, (∀ i ≤ n, (run s i).pos.1 ≤ Y) ∧ Frontier s n Y := by
  obtain ⟨p,hp,hd,hu⟩ := record_mark s n X (by omega) (by omega) he
  have hb : (run s n).board p = true := by
    rw [hf _ (by omega)] at hd
    cases h : (run s n).board p <;> simp [h] at hd ⊢
  refine ⟨p.1,hp,hu,edge_six (by omega) (by omega)
    (fun q hq => hf q (by omega)) ?_ ⟨p,rfl,hb⟩⟩
  intro q hq
  apply Int.le_of_not_gt
  intro h
  have ht' := untouched s n q (by
    intro i hi he
    have := hu i (by omega)
    rw [he] at this;omega)
  rw [ht',hf _ (by omega)] at hq;contradiction

theorem black_far {s : State} {n : Nat} {X : Int}
    (hs : s.pos.1 < X-2) (ht : (run s n).pos.1 < X-2)
    (hf : ∀ q : Point, X-2 ≤ q.1 → s.board q = false)
    (he : ∃ p : Point, X ≤ p.1 ∧ (run s n).board p = true) :
    ∃ xs : List Point, xs.Nodup ∧ 6 ≤ xs.length ∧
      ∀ q ∈ xs, X-2 ≤ q.1 ∧ (run s n).board q = true := by
  obtain ⟨p,hp,hb⟩ := he
  have hv : ∃ i ≤ n, X ≤ (run s i).pos.1 := by
    apply Classical.byContradiction
    intro h
    have he := untouched s n p (fun i hi hi' => h ⟨i,by omega,hi' ▸ hp⟩)
    rw [he,hf _ (by omega)] at hb;contradiction
  obtain ⟨Y,hY,_,xs,hd,hl,hx⟩ := excursion hs ht hf hv
  refine ⟨xs,hd,hl,fun q hq => ?_⟩
  obtain ⟨hy,_,hb⟩ := hx _ hq
  exact ⟨by omega,hb⟩

end LangtonsAnt.VirginCorner.Wide
