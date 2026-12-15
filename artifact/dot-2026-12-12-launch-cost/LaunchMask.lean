import OnsetTable

/-!
# Active black masks along the standard guide

An active site is any site that will be read, including the current
one. The only base datum is a sixteen-site list checked against the
release seed and the previously certified coordinates. The next
canonical block is its translate on all active sites. Unrolling
one turn backwards recovers each earlier active mask.
-/
namespace LangtonsAnt.Onset.Cost

def Active (k : Nat) (p : Point) := ∃ j, (run guide (k+j)).pos=p

def Injects (f : Point → Point) := ∀ {p q}, f p=f q → p=q

theorem reflect_bit {s r : State} {f : Point → Point} (hi : Injects f)
    (hp : ∀ j, (run s j).pos=f (run r j).pos)
    (p : Point) (k : Nat)
    (h : (run s k).board (f p)=(run r k).board p) :
    s.board (f p)=r.board p := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih
    change flip (run s k).board (run s k).pos (f p) =
      flip (run r k).board (run r k).pos p at h
    rw [hp] at h
    by_cases e : p=(run r k).pos
    · subst p
      simpa only [flip_same,Bool.not_inj_iff] using h
    · rwa [flip_other _ (fun he => e (hi he)),flip_other _ e] at h

def dial (i : Nat) : Point := ((rowX i:Int)-4,(rowY i:Int)-8)

def place (i m : Nat) : Point := ((rowX i:Int)-4-2*m,(rowY i:Int)-8-2*m)

theorem dial_eq {i : Nat} (hi : i<104) : (run guide i).pos=dial i :=
  (phase_digits ⟨i,hi⟩).1

def pegs : List Point :=
  [(0,0),(-1,0),(-2,-1),(-1,-3),(0,-3),(0,-2),(-1,-4),(0,-5),
   (1,-6),(1,-5),(1,-4),(1,-3),(2,-3),(2,-2),(1,-1),(0,-1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem check_pegs :
    pegs.Nodup ∧
    (∀ p ∈ pegs, guide.board p=true ∧ ∃ i : Fin 104, dial i.val=p) ∧
    (∀ p ∈ highwaySeed.black, -2≤p.1) ∧
    (∀ i : Fin 104, ∀ m : Fin 3,
      guide.board (place i.val m.val)=true → place i.val m.val ∈ pegs) := by
  decide +kernel

theorem pegs_exact (p : Point) :
    p ∈ pegs ↔ Active 0 p ∧ guide.board p=true := by
  constructor
  · intro h
    obtain ⟨hb,i,he⟩ := check_pegs.2.1 p h
    exact ⟨⟨i.val,by rw [Nat.zero_add,dial_eq i.isLt,he]⟩,hb⟩
  · rintro ⟨⟨k,hk⟩,hb⟩
    let i := k%104
    let m := k/104
    have hi : i<104 := by unfold i;omega
    have hq : 0+k=i+m*104 := by unfold i m;omega
    rw [hq,coordinate hi m] at hk
    have hh := check_pegs.2.2.1 p (of_decide_eq_true hb)
    have hx : rowX i≤6 := (phase_digits ⟨i,hi⟩).2
    have hm : m<3 := by rw [← hk] at hh;simp only at hh;omega
    change place i m=p at hk
    rw [← hk] at hb ⊢
    exact check_pegs.2.2.2 ⟨i,hi⟩ ⟨m,hm⟩ hb

def west (p : Point) := addPoint p (-2,-2)

theorem west_inj : Injects west := by
  intro p q h
  apply Prod.ext <;> simp only [west,addPoint,Prod.mk.injEq] at h ⊢ <;> omega

theorem west_pos (j : Nat) :
    (run (run guide 104) j).pos=west (run guide j).pos := by
  rw [← run_add,Nat.add_comm]
  exact (guide_highway j (Nat.zero_le _)).1

theorem next_bit {p : Point} (ha : Active 0 p) :
    (run guide 104).board (west p)=guide.board p := by
  obtain ⟨k,hk⟩ := ha
  rw [Nat.zero_add] at hk
  apply reflect_bit west_inj west_pos p k
  rw [← hk,← west_pos]
  change readColor (run guide 104) k=readColor guide k
  rw [read_after,Nat.add_comm]
  exact guide_highway.reads_periodic (Nat.zero_le _)

theorem next_exact (p : Point) :
    p ∈ pegs.map west ↔ Active 104 p ∧ (run guide 104).board p=true := by
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨ha,hb⟩ := (pegs_exact q).mp hq
    refine ⟨?_,(next_bit ha).trans hb⟩
    obtain ⟨k,hk⟩ := ha
    rw [Nat.zero_add] at hk
    exact ⟨k,by rw [run_add,west_pos,hk]⟩
  · rintro ⟨⟨k,hk⟩,hb⟩
    rw [run_add,west_pos] at hk
    have ha : Active 0 (run guide k).pos := ⟨k,by rw [Nat.zero_add]⟩
    rw [← hk,next_bit ha] at hb
    exact List.mem_map.mpr ⟨_,(pegs_exact _).mpr ⟨ha,hb⟩,hk⟩

def paint (l : List Point) (p : Point) (b : Bool) :=
  let rest := l.filter (fun q => q != p)
  if b then p :: rest else rest

theorem paint_mem (l : List Point) (p q : Point) (b : Bool) :
    q ∈ paint l p b ↔ if q=p then b=true else q ∈ l := by
  by_cases h : q=p <;> cases b <;> simp [paint,h]

theorem paint_nodup {l : List Point} (h : l.Nodup) (p : Point) (b : Bool) :
    (paint l p b).Nodup := by
  unfold paint
  dsimp only
  split
  · exact List.nodup_cons.mpr ⟨by simp,h.filter _⟩
  exact h.filter _

def unroll : Nat → List Point
  | 0 => pegs.map west
  | k+1 => paint (unroll k) (dial (103-k)) (certifiedColor (103-k))

theorem unroll_clean (k : Nat) : (unroll k).Nodup := by
  induction k with
  | zero =>
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ check_pegs.1
    exact fun ne he => ne (west_inj he)
  | succ k ih => exact paint_nodup ih _ _

theorem active_next {i : Nat} {p : Point} (he : p ≠ (run guide i).pos) :
    Active i p ↔ Active (i+1) p := by
  constructor
  · rintro ⟨k,hk⟩
    cases k with
    | zero => exact (he hk.symm).elim
    | succ k => exact ⟨k,by rw [show i+1+k=i+(k+1) by omega,hk]⟩
  · rintro ⟨k,hk⟩
    exact ⟨k+1,by rw [show i+(k+1)=i+1+k by omega,hk]⟩

theorem unroll_exact (k : Nat) (hk : k≤104) (p : Point) :
    p ∈ unroll k ↔ Active (104-k) p ∧ (run guide (104-k)).board p=true := by
  induction k with
  | zero => exact next_exact p
  | succ k ih =>
    let i := 103-k
    have hi : i<104 := by unfold i;omega
    rw [unroll,paint_mem,show 104-(k+1)=i by unfold i;omega,
      ← dial_eq hi,← highwaySeed_exact_reads]
    by_cases he : p=(run guide i).pos
    · rw [ite_eq_left he,he]
      exact ⟨fun h => ⟨⟨0,rfl⟩,h⟩,And.right⟩
    · rw [ite_eq_right he,ih (by omega),show 104-k=i+1 by unfold i;omega,
        active_next he,run_succ,step]
      simp only [flip_other _ he]

def mask (i : Nat) := unroll (104-i)

theorem mask_exact {i : Nat} (hi : i<104) (p : Point) :
    p ∈ mask i ↔ Active i p ∧ (run guide i).board p=true := by
  rw [mask,unroll_exact _ (by omega),show 104-(104-i)=i by omega]

end LangtonsAnt.Onset.Cost
