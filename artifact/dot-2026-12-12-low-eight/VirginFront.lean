import VirginWall
import LowPartners

/-!
# Every fresh eastward excursion leaves four frontier marks

The ant starts west of a white half-plane, reaches at least its
second column, and ends west of the half-plane. The last two visited
columns retain at least four black marks. If both have marks, simple
stripe pairing suffices; otherwise apply the corner obstruction.
-/
namespace LangtonsAnt.VirginCorner
open TraceHull LowBlack

def Frontier (s : State) (n : Nat) (Y : Int) : Prop :=
  ∃ xs : List Point, xs.Nodup ∧ 4 ≤ xs.length ∧
    ∀ q ∈ xs, Y-1 ≤ q.1 ∧ q.1 ≤ Y ∧ (run s n).board q = true

theorem edge_four {s : State} {n : Nat} {Y : Int}
    (hs : s.pos.1 < Y-1) (ht : (run s n).pos.1 < Y-1)
    (hf : ∀ q : Point, Y-1 ≤ q.1 → s.board q = false)
    (hm : ∀ q : Point, (run s n).board q = true → q.1 ≤ Y)
    (he : ∃ p : Point, p.1 = Y ∧ (run s n).board p = true) : Frontier s n Y := by
  by_cases hg : ∀ q : Point, q.1 = Y-1 → (run s n).board q = false
  · have hw : Wall s n Y := ⟨hs,ht,hf,hm,hg⟩
    obtain ⟨xs,hd,hl,hx⟩ := hw.four he
    refine ⟨xs,hd,hl,fun q hq => ?_⟩
    obtain ⟨hy,hb⟩ := hx _ hq
    exact ⟨by omega,by omega,hb⟩
  simp only [Classical.not_forall] at hg
  obtain ⟨q,hq,hb⟩ := hg
  have hq' : (run s n).board q = true := by cases h : (run s n).board q <;> simp [h] at hb ⊢
  obtain ⟨p,hp,hp'⟩ := he
  obtain ⟨a,ha,hx,ha'⟩ := stripe_partner s n false p
    (show s.pos.1 ≠ p.1 by omega) (show (run s n).pos.1 ≠ p.1 by omega)
    (fun r h => hf _ (by change r.1 = p.1 at h;omega)) hp'
  obtain ⟨b,hh,hy,hb'⟩ := stripe_partner s n false q
    (show s.pos.1 ≠ q.1 by omega) (show (run s n).pos.1 ≠ q.1 by omega)
    (fun r h => hf _ (by change r.1 = q.1 at h;omega)) hq'
  change a.1 = p.1 at hx
  change b.1 = q.1 at hy
  have h₁ : a ≠ b := fun h => by have := congrArg Prod.fst h;omega
  have h₂ : a ≠ q := fun h => by have := congrArg Prod.fst h;omega
  have h₃ : p ≠ b := fun h => by have := congrArg Prod.fst h;omega
  have h₄ : p ≠ q := fun h => by have := congrArg Prod.fst h;omega
  refine ⟨[a,p,b,q],by simp [ha,hh,h₁,h₂,h₃,h₄],Nat.le_refl _,?_⟩
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> exact ⟨by omega,by omega,by assumption⟩

theorem excursion {s : State} {n : Nat} {X : Int}
    (hs : s.pos.1 < X-1) (ht : (run s n).pos.1 < X-1)
    (hf : ∀ q : Point, X-1 ≤ q.1 → s.board q = false)
    (he : ∃ i ≤ n, X ≤ (run s i).pos.1) :
    ∃ Y ≥ X, (∀ i ≤ n, (run s i).pos.1 ≤ Y) ∧ Frontier s n Y := by
  obtain ⟨p,hp,hd,hu⟩ := record_mark s n X (by omega) (by omega) he
  have hb : (run s n).board p = true := by
    rw [hf _ (by omega)] at hd
    cases h : (run s n).board p <;> simp [h] at hd ⊢
  refine ⟨p.1,hp,hu,edge_four (by omega) (by omega)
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
    (hs : s.pos.1 < X-1) (ht : (run s n).pos.1 < X-1)
    (hf : ∀ q : Point, X-1 ≤ q.1 → s.board q = false)
    (he : ∃ p : Point, X ≤ p.1 ∧ (run s n).board p = true) :
    ∃ xs : List Point, xs.Nodup ∧ 4 ≤ xs.length ∧
      ∀ q ∈ xs, X-1 ≤ q.1 ∧ (run s n).board q = true := by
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

end LangtonsAnt.VirginCorner
