import RampTracks

/-! A seed is sufficient for permanent bounded height, with no assumption
on the tape to its west. Recheck a full 104-step translating period and
the entire eastern suffix; none of the five cases needs a simulation axiom. -/
namespace LangtonsAnt.Oblique.Ramp
open Mirror (shift)

def repeats (o : Bool) : Nat → Nat → Nat → Nat → Bool → Bool
  | 0,b,x,h,e => x == 3 && e && signature o h (b >>> 26)
  | k+1,b,x,h,e =>
    let m := mid o b x h e
    let r := out o b x h e
    decide (0 < x) && !offTape h && !offTape m &&
      repeats o k (bits o b x h e) (shift x r) (shift m r) r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem period {o : Bool} {h z : Nat} (hs : signature o h z = true) :
    repeats o 52 z 1 h true = true := by
  cases o <;> simp only [signature,ite_true,Bool.false_eq_true,ite_false,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq] at hs
  · rcases hs with ⟨rfl,rfl | rfl⟩ <;> decide +kernel
  · rcases hs with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

def Seed (o : Bool) (X B : Int) (s : State) :=
  ∃ b h, signature o h b = true ∧ Tracks o X B s b 1 h true

def Bounded (B : Int) (s : State) : Prop := B ≤ weight s.pos ∧ weight s.pos ≤ B+12

def Stable (B : Int) (s : State) : Prop := ∃ t, ∀ j, Bounded B (run (run s t) j)

theorem Stable.earlier {B : Int} {s : State} (n : Nat) (h : Stable B (run s n)) :
    Stable B s := by
  obtain ⟨t,ht⟩ := h
  exact ⟨n+t,by rw [run_add]; exact ht⟩

variable {X B : Int} {o e : Bool} {s : State} {k b x h : Nat}

theorem repeats_sound (ht : Tracks o X B s b x h e) (hc : repeats o k b x h e = true) :
    Seed o (X+2) B (run s (2*k)) ∧ ∀ j < 2*k, Bounded B (run s j) := by
  induction k generalizing s b x h e with
  | zero =>
    simp only [repeats,Bool.and_eq_true,beq_iff_eq] at hc
    rcases hc with ⟨⟨rfl,rfl⟩,hs⟩
    refine ⟨⟨_,_,hs,?_,?_,ht.height,ht.facing⟩,fun j hj => by omega⟩
    · have he := ht.tape.move (show X+1 ≤ X+2+1 by omega)
      rw [show 13*(X+2+1-(X+1)).toNat = 26 by omega] at he
      exact he
    · change s.pos.1 = X+2+(1:Nat)
      have := ht.xpos
      omega
  | succ k ih =>
    simp only [repeats,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hx,hh⟩,hm⟩,hc⟩ := hc
    have hn : ¬offTape h = true := by simp [hh]
    have hn' : ¬offTape (mid o b x h e) = true := by simp [hm]
    obtain ⟨_,hv,hnext⟩ := ht.pair hx hn
    obtain ⟨hseed,hbounds⟩ := ih (hnext hn') hc
    rw [show 2*(k+1) = 2+2*k by omega,run_add]
    refine ⟨hseed,?_⟩
    intro j hj
    rw [offTape_iff] at hn hn'
    match j with
    | 0 =>
      change B ≤ weight s.pos ∧ weight s.pos ≤ B+12
      have := ht.height
      omega
    | 1 =>
      change B ≤ weight (step s).pos ∧ weight (step s).pos ≤ B+12
      omega
    | n+2 =>
      rw [Nat.add_comm,run_add]
      exact hbounds n (by omega)

theorem Seed.permanent (hs : Seed o X B s) (j : Nat) : Bounded B (run s j) := by
  induction j using Nat.strongRecOn generalizing s X with
  | ind j ih =>
    obtain ⟨_,_,hz,ht⟩ := hs
    obtain ⟨hr,hb⟩ := repeats_sound ht (period hz)
    by_cases hj : j < 2*52
    · exact hb _ hj
    · rw [show j = 2*52+(j-2*52) by omega,run_add]
      exact ih _ (by omega) hr

theorem Tracks.seed (ht : Tracks o X B s b x h e) (hx : 0 < x)
    (hs : hit o b x h e = true) : Seed o (X+x-1) B s := by
  simp only [hit,Bool.and_eq_true] at hs
  rcases hs with ⟨rfl,hz⟩
  refine ⟨_,_,hz,?_,?_,ht.height,ht.facing⟩
  · have he := ht.tape.move (show X+1 ≤ X+x-1+1 by omega)
    rw [show (X+x-1+1-(X+1)).toNat = x-1 by omega] at he
    exact he
  · have := ht.xpos
    omega

#print axioms period
#print axioms Seed.permanent
end LangtonsAnt.Oblique.Ramp
