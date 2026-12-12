import MirrorTracks

namespace LangtonsAnt.Oblique.Mirror
open WidthTen

/-- Follow exactly k pairs. At the end, compare the whole shifted
half-strip, not just the sites touched in this period. -/
def repeats : Nat → Nat → Nat → Nat → Bool → Bool
  | 0, b, x, h, e => x == 3 && h == 8 && e && (b >>> 22) == pattern
  | k+1, b, x, h, e =>
    let m := middle b x h e
    let r := leaves b x h e
    decide (0 < x) && !outside h && !outside m &&
      repeats k (writes b x h e) (shift x r) (shift m r) r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seed_checked : repeats 52 pattern 1 8 true = true := by decide +kernel

def Bounded (B : Int) (s : State) : Prop := B ≤ weight s.pos ∧ weight s.pos ≤ B+10

def Seed (X B : Int) (s : State) := Tracks X B s pattern 1 8 true

theorem repeats_sound {X B : Int} {s : State} {k b x h : Nat} {e : Bool}
    (ht : Tracks X B s b x h e) (hc : repeats k b x h e = true) :
    Seed (X+2) B (run s (2*k)) ∧ ∀ j < 2*k, Bounded B (run s j) := by
  induction k generalizing s b x h e with
  | zero =>
    simp only [repeats, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨rfl,rfl⟩,rfl⟩,hz⟩
    refine ⟨⟨?_,?_,ht.height,ht.facing⟩,fun j hj => by omega⟩
    · have he := ht.tape.move (show X+1 ≤ X+2+1 by omega)
      rw [show 11*(X+2+1-(X+1)).toNat = 22 by omega,hz] at he
      exact he
    · change s.pos.1 = X+2+(1:Nat)
      have := ht.xpos
      omega
  | succ k ih =>
    simp only [repeats, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hx,hh⟩,hm⟩,hc⟩ := hc
    have hn : ¬outside h = true := by simp [hh]
    have hn' : ¬outside (middle b x h e) = true := by simp [hm]
    obtain ⟨_,hv,hnext⟩ := ht.pair hx hn
    obtain ⟨hseed,hbounds⟩ := ih (hnext hn') hc
    rw [show 2*(k+1) = 2+2*k by omega,run_add]
    refine ⟨hseed,?_⟩
    intro j hj
    rw [outside_iff] at hn hn'
    match j with
    | 0 =>
      change B ≤ weight s.pos ∧ weight s.pos ≤ B+10
      have := ht.height
      omega
    | 1 =>
      change B ≤ weight (step s).pos ∧ weight (step s).pos ≤ B+10
      omega
    | n+2 =>
      rw [Nat.add_comm,run_add]
      exact hbounds n (by omega)

theorem Seed.permanent {X B : Int} {s : State} (hs : Seed X B s) (j : Nat) :
    Bounded B (run s j) := by
  induction j using Nat.strongRecOn generalizing s X with
  | ind j ih =>
    obtain ⟨hr,hb⟩ := repeats_sound hs seed_checked
    by_cases hj : j < 2*52
    · exact hb _ hj
    · rw [show j = 2*52+(j-2*52) by omega,run_add]
      exact ih _ (by omega) hr

theorem Tracks.seed {X B : Int} {s : State} {b x h : Nat} {e : Bool}
    (ht : Tracks X B s b x h e) (hx : 0 < x) (hs : hit b x h e = true) :
    Seed (X+x-1) B s := by
  simp only [hit,Bool.and_eq_true,beq_iff_eq] at hs
  rcases hs with ⟨⟨rfl,rfl⟩,hz⟩
  refine ⟨?_,?_,ht.height,ht.facing⟩
  · have he := ht.tape.move (show X+1 ≤ X+x-1+1 by omega)
    rw [show (X+x-1+1-(X+1)).toNat = x-1 by omega,hz] at he
    exact he
  · have := ht.xpos
    omega

#print axioms Seed.permanent
end LangtonsAnt.Oblique.Mirror
