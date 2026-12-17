import SnowSpill

/-!
# The even rail, stopped before the next mark

At every ready pose the two old queries and the first three
fresh queries of the next block are forced by the previous
cue and two off-line white cells. The color of the third
fresh site changes the outgoing heading but not this count.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Cape
open Ink Survey Rail

variable {s : State} {n j : Nat} {x : Int} {p q : Point} {d e : Direction} {c b : Bool}

private theorem stepAt (h : Rail.At s n p d) (hc : readColor s n=c)
    (ht : turn c d=e) (hm : move p e=q) : Rail.At s (n+1) q e := by
  change move (run s n).pos (turn (readColor s n) (run s n).dir)=q ∧
    turn (readColor s n) (run s n).dir=e
  rw [h.1,h.2,hc,ht,hm]
  exact ⟨rfl,rfl⟩

private theorem new_site (h : Rail.Ready s n x) (hq : Rail.At s (n+j) p d)
    (ha : ¬Cleared x p) (he : ∀ i, i<j → (run s (n+i)).pos≠p) :
    Survey.fresh s (n+j)=true := by
  apply fresh_iff.mpr
  intro i hi eq
  rw [hq.1] at eq
  by_cases hl : i<n
  · exact ha (eq ▸ h.band i hl)
  obtain ⟨r,rfl⟩ := Nat.le.dest (by omega : n≤i)
  exact he r (by omega) eq

private theorem pay (h : Survey.fresh s n=b) :
    reach s (n+1)=reach s n+(if b then 1 else 0) := by
  unfold reach
  rw [advance,h,Bool.and_true]

set_option maxHeartbeats 1200000 in
theorem five (h : Rail.Ready s n x)
    (b2 : s.board (x-1,-1)=false)
    (b3 : s.board (x-2,-1)=false) :
    reach s (n+2)=reach s n ∧ reach s (n+5)=reach s n+3 ∧
    Rail.At s (n+4) (x-2,0) .north ∧ Survey.fresh s (n+4)=true := by
  have q0 : Rail.At s n (x,0) .south := h.pose
  obtain ⟨f0,r0⟩ := h.cue.forced (by decide)
  change readColor s n=false at r0
  have q1 : Rail.At s (n+1) (x-1,0) .west := stepAt q0 r0 rfl rfl
  have hx := h.cue.extend
  rw [r0] at hx
  have h1 : Tail s (n+1) [false,false,false,false] := hx.keep (by decide)
  obtain ⟨f1,r1⟩ := h1.forced (by decide)
  change readColor s (n+1)=true at r1
  have q2 : Rail.At s (n+2) (x-1,-1) .south :=
    stepAt q1 r1 rfl rfl
  have f2 : Survey.fresh s (n+2)=true := by
    refine new_site h q2 (by unfold Cleared;omega) ?_
    intro t ht
    have : t=0 ∨ t=1 := by omega
    rcases this with rfl|rfl
    · rw [Nat.add_zero,q0.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q1.1];intro hp;have := Prod.mk.inj hp;omega
  have r2 : readColor s (n+2)=false := by rw [(fresh_iff.mp f2).ink,q2.1,b2]
  have q3 : Rail.At s (n+3) (x-2,-1) .west :=
    stepAt q2 r2 rfl (by apply Prod.ext <;> simp only [move] <;> omega)
  have f3 : Survey.fresh s (n+3)=true := by
    refine new_site h q3 (by unfold Cleared;omega) ?_
    intro t ht
    have : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases this with rfl|rfl|rfl
    · rw [Nat.add_zero,q0.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q1.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q2.1];intro hp;have := Prod.mk.inj hp;omega
  have r3 : readColor s (n+3)=false := by rw [(fresh_iff.mp f3).ink,q3.1,b3]
  have q4 : Rail.At s (n+4) (x-2,0) .north :=
    stepAt q3 r3 rfl rfl
  have f4 : Survey.fresh s (n+4)=true := by
    refine new_site h q4 (by unfold Cleared;omega) ?_
    intro t ht
    have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · rw [Nat.add_zero,q0.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q1.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q2.1];intro hp;have := Prod.mk.inj hp;omega
    · rw [q3.1];intro hp;have := Prod.mk.inj hp;omega
  refine ⟨?_,?_,q4,f4⟩
  · rw [pay f1,pay f0] <;> rfl
  · rw [pay f4,pay f3,pay f2,pay f1,pay f0] <;> rfl

variable {B : Nat}

theorem ready (hj : j≤B) :
    Rail.Ready (evenLine B).toState (8*j+8) (-2*(j:Int)) ∧
    reach (evenLine B).toState (8*j+8)=6*j+7 := by
  obtain ⟨_,_,hr,hv,_⟩ := even j
  rw [show -2*(j:Int)=0-2*(j:Int) by omega] at hr ⊢
  obtain ⟨hh,he⟩ := extend_line (a:=0) (d:=.north) hr hj
  exact ⟨hh,he.trans hv⟩

set_option maxHeartbeats 800000 in
theorem block (hj : j≤B) :
    reach (evenLine B).toState (8*j+10)=6*j+7 ∧
    reach (evenLine B).toState (8*j+13)=6*j+10 ∧
    (run (evenLine B).toState (8*j+12)).pos=(-2*(j:Int)-2,0) ∧
    Survey.fresh (evenLine B).toState (8*j+12)=true ∧
    (readColor (evenLine B).toState (8*j+12)=true ↔ j<B) := by
  obtain ⟨h,hv⟩ := ready hj
  obtain ⟨h₂,h₅,h₄,hf⟩ := five h
    (off_line (a:=0) (d:=.north) (k:=B) (by omega))
    (off_line (a:=0) (d:=.north) (k:=B) (by omega))
  refine ⟨h₂.trans hv,h₅.trans (congrArg (·+3) hv),h₄.1,hf,?_⟩
  rw [(fresh_iff.mp hf).ink,h₄.1,evenLine,on_line]
  constructor
  · rintro ⟨l,hl,he⟩
    have := (Prod.mk.inj he).1
    omega
  · exact fun hj' => ⟨j,hj',by apply Prod.ext <;> omega⟩

theorem contact (B : Nat) :
    (evenLine B).black.Nodup ∧ (evenLine B).black.length=B ∧
    reach (evenLine B).toState (8*B+13)=6*B+10 ∧
    readColor (evenLine B).toState (8*B+12)=false := by
  obtain ⟨hd,hb,_⟩ := even B
  obtain ⟨_,hv,_,_,hr⟩ := block (Nat.le_refl B)
  exact ⟨hd,hb,hv,Bool.eq_false_iff.mpr (fun h => Nat.lt_irrefl B (hr.mp h))⟩

#print axioms five
#print axioms ready
#print axioms block
#print axioms contact
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Cape

/-!
# Two exact plateaux and the intervening binary choice
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Cape
open Beacon Surf Survey Ladder.Price

variable {B R H V q p r : Nat}

theorem peak (B : Nat) : Last B (2*B+3) (8*B+13) := by
  obtain ⟨hd,hb,hv,_⟩ := contact B
  obtain ⟨H,hh⟩ := exists_last B (2*B+3)
  have := hh.2 (8*B+13) ⟨Rail.evenLine B,hd,hb,by omega⟩
  have := Spill.reserve hh
  rw [←show H=8*B+13 by omega]
  exact hh

theorem plateau (B : Nat) :
    Wins B (8*B+13) (6*B+10) ∧ Wins B (8*B+14) (6*B+10) ∧
    Survey.fresh (Rail.evenLine B).toState (8*B+13)=false ∧
    reach (Rail.evenLine B).toState (8*B+14)=6*B+10 := by
  obtain ⟨hd,hb,hv,_⟩ := contact B
  obtain ⟨_,he,hf⟩ := (peak B).forced _ hd hb (by omega)
  have hu := (peak B).plateau.2
  rw [show 8*B+13-(2*B+3)=6*B+10 by omega] at hu
  exact ⟨hu.1,hu.2,hf,he.trans hv⟩

theorem chart (hv : Wins B (8*B+8+r) V) (hr : r≤7) :
    V≤6*B+7+3*r/5 ∧
      (V=6*B+7+3*r/5 ∨ ((r=2 ∨ r=7) ∧ V+1=6*B+7+3*r/5)) := by
  obtain ⟨f,_,hb,he⟩ := hv.1
  have hu := Hail.finite (s:=f.toState) (ps:=f.black)
    (fun _ h => of_decide_eq_true h) (8*B+8+r)
  obtain ⟨hd,hl,hp,_⟩ := contact B
  have h₀ := (ready (Nat.le_refl B)).2
  have he₀ := Harbor.truncate (Rail.evenLine B).toState (8*B+8+r) (8*B+8)
  have he₅ := Harbor.truncate (Rail.evenLine B).toState (8*B+8+r) (8*B+13)
  have ht := hv.2 _ hd hl
  omega

theorem exact_win (B : Nat) (hr : r≤6) (he : r≠2) :
    Wins B (8*B+8+r) (6*B+7+3*r/5) := by
  obtain ⟨V,h⟩ := best B (8*B+8+r)
  have := chart h (by omega)
  rw [←show V=6*B+7+3*r/5 by omega]
  exact h

theorem binary (hh : Last B R H) (hv : Wins B (8*B+8+r) V)
    (he : (r=2 ∧ R=2*B+2) ∨ (r=7 ∧ R=2*B+4)) :
    (H=8*B+8+r ∨ H+1=8*B+8+r) ∧ V+R=H := by
  have ht := chart hv (by omega)
  have hu := Spill.reserve hh
  have hl : 8*B+8+r≤H+1 := by
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Nat.add_le_add_right ((Spill.edge B).step (N:=1) hh) 1
    · exact Nat.add_le_add_right ((peak B).step (N:=1) hh) 1
  have hc : 8*B+8+r≤H ↔ 8*B+8+r≤V+R := by
    rw [←hh.classify]
    constructor
    · rintro ⟨f,hd,hb,h⟩
      exact Nat.le_trans h (Nat.add_le_add_right (hv.2 f hd hb) R)
    intro h
    obtain ⟨f,hd,hb,hh'⟩ := hv.1
    exact ⟨f,hd,hb,by omega⟩
  omega

theorem tie (B : Nat) (hp : 5*q≤2*p) :
    q*(8*B+13)+p*(2*B+1)=q*(8*B+8)+p*(2*B+3) ↔ 5*q=2*p := by
  rw [Spill.ties hp (by omega) (peak B)]
  omega

#print axioms peak
#print axioms plateau
#print axioms chart
#print axioms exact_win
#print axioms binary
#print axioms tie
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Cape
