import FrontierCharge

/-!
# Exact fresh-half-plane charges at depths zero through three

A first obstruction to iterating the two-column and three-column
certificates: a genuine finite seed reaches the fourth column and
returns with only six black cells in the entire initially white
half-plane. The bound two marks per column cannot continue.
-/
namespace LangtonsAnt.VirginCorner
open LowBlack TraceHull

theorem Charge.weaken {d d' m m' : Nat} (h : Charge d m) (hd : d ≤ d') (hm : m' ≤ m) :
    Charge d' m' := by
  rintro s n X hs ht hf ⟨i,hi,hx⟩
  obtain ⟨xs,hu,hl,hb⟩ := h s n X hs ht hf ⟨i,hi,by omega⟩
  exact ⟨xs,hu,Nat.le_trans hm hl,hb⟩

theorem two_charge : Charge 0 2 := by
  intro s n X hs ht hf he
  obtain ⟨p,hp,hd,_⟩ := record_mark s n X hs ht (by simpa using he)
  have hb : (run s n).board p = true := by
    rw [hf _ hp] at hd
    cases h : (run s n).board p <;> simp [h] at hd ⊢
  obtain ⟨q,hq,hx,hy⟩ := stripe_partner s n false p
    (show s.pos.1 ≠ p.1 by omega) (show (run s n).pos.1 ≠ p.1 by omega)
    (fun r h => hf _ (by change r.1 = p.1 at h;omega)) hb
  change q.1 = p.1 at hx
  refine ⟨[q,p],by simp [hq],Nat.le_refl _,?_⟩
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl <;> exact ⟨by omega,by assumption⟩

theorem four_charge : Charge 1 4 := by
  intro s n X hs ht hf he
  obtain ⟨Y,hY,_,xs,hd,hl,hx⟩ := excursion (s := s) (n := n) (X := X+1)
    (by omega) (by omega) (fun p hp => hf p (by omega)) he
  refine ⟨xs,hd,hl,fun p hp => ?_⟩
  obtain ⟨hy,_,hb⟩ := hx p hp
  exact ⟨by omega,hb⟩

def eastMarks (u : FiniteState) := u.black.filter (fun p => decide (0 ≤ p.1))

theorem Charge.upper {d m : Nat} (h : Charge d m) (u : FiniteState) {i n : Nat}
    (hs : u.pos.1 < 0) (hf : eastMarks u = []) (hi : i ≤ n)
    (hx : (d : Int) ≤ (u.run i).pos.1) (ht : (u.run n).pos.1 < 0) :
    m ≤ (eastMarks (u.run n)).length := by
  have hw (p : Point) (hp : 0 ≤ p.1) : u.toState.board p = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    have hh : p ∈ eastMarks u := List.mem_filter.mpr ⟨of_decide_eq_true hb,decide_eq_true hp⟩
    rw [hf] at hh;contradiction
  obtain ⟨xs,hd,hl,hm⟩ := h u.toState n 0 hs (by rw [← u.toState_run];exact ht) hw
    ⟨i,hi,by rw [Int.zero_add,← u.toState_run];exact hx⟩
  refine Nat.le_trans hl (hd.length_le_of_subset ?_)
  intro p hp
  obtain ⟨ha,hb⟩ := hm p hp
  rw [← u.toState_run] at hb
  exact List.mem_filter.mpr ⟨of_decide_eq_true hb,decide_eq_true ha⟩

def singleSeed : FiniteState := ⟨[(-1,2)],(-1,2),.south⟩

def notchSeed : FiniteState :=
  ⟨[(-5,2),(-5,3),(-4,1),(-4,4),(-3,0),(-3,2),(-3,3),(-3,5),(-2,1),(-1,2),(-1,3)],(-1,4),.north⟩

theorem notch_check :
    (notchSeed.run 55).pos = (3,3) ∧ (notchSeed.run 123).pos = (-1,1) ∧
    (eastMarks (notchSeed.run 123)).length = 6 ∧ eastMarks notchSeed = [] := by
  decide +kernel

theorem depth_zero (m : Nat) : Charge 0 m ↔ m ≤ 2 := by
  refine ⟨fun h => ?_,fun hm => two_charge.weaken (Nat.le_refl _) hm⟩
  have hh := h.upper singleSeed (i := 1) (n := 3) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
  rwa [show (eastMarks (singleSeed.run 3)).length = 2 by decide +kernel] at hh

theorem depth_one (m : Nat) : Charge 1 m ↔ m ≤ 4 := by
  refine ⟨fun h => ?_,fun hm => four_charge.weaken (Nat.le_refl _) hm⟩
  have hh := h.upper singleSeed (i := 7) (n := 11) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
  rwa [show (eastMarks (singleSeed.run 11)).length = 4 by decide +kernel] at hh

theorem depth_three (m : Nat) : Charge 3 m ↔ m ≤ 6 := by
  refine ⟨fun h => ?_,fun hm => six_charge.weaken (by decide) hm⟩
  obtain ⟨hi,ht,hl,hf⟩ := notch_check
  have hh := h.upper notchSeed (i := 55) (n := 123) (by decide) hf (by decide)
    (by rw [hi];decide) (by rw [ht];decide)
  rwa [hl] at hh

theorem depth_two (m : Nat) : Charge 2 m ↔ m ≤ 6 :=
  ⟨fun h => (depth_three m).mp (h.weaken (by decide) (Nat.le_refl _)),
    fun hm => six_charge.weaken (Nat.le_refl _) hm⟩

theorem not_two_per_column : ¬ (∀ d, Charge d (2*(d+1))) := by
  intro h
  have := (depth_three _).mp (h 3)
  omega

end LangtonsAnt.VirginCorner
