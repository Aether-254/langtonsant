import HaloMotion

/-!
# Pairing consecutive turns in a full-cost flight

When all launch costs have become active, there is no unread passive
ink left. The fast lane executes one horizontal arrival and the next
vertical arrival as a pair. `direct` is the one-step reference model.
The two read indices differ by 16, so the first flip cannot affect
the second read. A vertical heading cannot be a period endpoint.
-/

namespace LangtonsAnt.FreshPieces.Halo

def direct : Nat → Nat → Nat → Nat → Nat → Direction → Bool
  | 0,b,a,_,j,d => permit true 0 b 0 a (indexPoint j) d
  | f+1,b,a,z,j,d =>
    permit true (f+1) b 0 a (indexPoint j) d &&
    if over z || j%16==0 then true
    else (Nat.ble (j%16) 13 && Nat.ble 16 j) &&
      let e := turn (b.testBit (j-1)) d
      direct f (b ^^^ 2^(j-1)) a (renew z j e) (Eight.jump j e) e

private def ns (v : Nat) : Direction := if v=0 then .north else .south
private def down (b j e : Nat) := 1 &&& ((b >>> (j-1)) ^^^ e)
private def heading (b r v : Nat) := 1 &&& ((b >>> (r-1)) ^^^ (1-v))

private theorem go_down (b j e : Nat) (he : e≤1) :
    turn (b.testBit (j-1)) (ew e) = ns (down b j e) := by
  rw [down,Nat.and_xor_distrib_left,read_bit]
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;>
    cases b.testBit (j-1) <;> decide

private theorem go_across (b r v : Nat) (hv : v≤1) :
    turn (b.testBit (r-1)) (ns v) = ew (heading b r v) := by
  rw [heading,Nat.and_xor_distrib_left,read_bit]
  rcases (show v=0 ∨ v=1 by omega) with rfl|rfl <;>
    cases b.testBit (r-1) <;> decide

private theorem step_ns (j v : Nat) (hv : v≤1) (hj : 32≤j) :
    Eight.jump j (ns v) = j+16-32*v ∧
    (j+16-32*v)%16=j%16 ∧ 16≤j+16-32*v ∧ j-1≠j+16-32*v-1 := by
  rcases (show v=0 ∨ v=1 by omega) with rfl|rfl <;>
    simp [ns,Eight.jump] <;> omega

private theorem step_ew (r e : Nat) (he : e≤1) :
    Eight.jump r (ew e) = r+2*e-1 := by
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;>
    simp [ew,Eight.jump] <;> omega

private theorem renew_ns (z j v : Nat) : renew z j (ns v)=z := by
  unfold ns
  split <;> rfl

private theorem renew_same (z r j : Nat) (d : Direction) (h : r%16=j%16) :
    renew z r d=renew z j d := by cases d <;> simp [renew,h]

private theorem permit_vertical (f b a j : Nat) {d : Direction} (h : d≠.east) :
    permit true f b 0 a (indexPoint j) d = true := by
  simp [permit,h]

private theorem permit_pair {f b a j e : Nat}
    (h : (Nat.ble 4 f || permit true (2*(f+1)) b 0 a (indexPoint j) (ew e))=true) :
    permit true (2*f+2) b 0 a (indexPoint j) (ew e)=true := by
  rcases Bool.or_eq_true_iff.mp h with hh|hh
  · rw [Nat.ble_eq] at hh
    rw [permit,ite_eq_right (by omega : ¬(2*f+2=8 ∨ 2*f+2=4 ∨ 2*f+2=0))]
  · rwa [Nat.mul_succ] at hh

theorem lane_refines {f b a z j e : Nat}
    (he : e≤1) (h : lane f b a z j e=true) :
    direct (2*f) b a z j (ew e)=true := by
  induction f generalizing b j z e with
  | zero => exact h
  | succ f ih =>
    rw [lane,Bool.and_eq_true] at h
    rw [Nat.mul_succ,direct,Bool.and_eq_true]
    refine ⟨permit_pair h.1,?_⟩
    by_cases hs : (over z || j%16==0)=true
    · rw [ite_eq_left hs]
    rw [ite_eq_right hs]
    have hskip : ¬(Nat.beq (Nat.mod j 16) 0 ||
        !(Nat.beq (Nat.land z 17315143744) 0))=true := by
      change ¬ ((j%16==0) || over z)=true
      rwa [Bool.or_comm]
    have ht := h.2
    rw [ite_eq_right hskip,Bool.and_eq_true,Bool.and_eq_true] at ht
    obtain ⟨⟨hcol,hmin⟩,hnext⟩ := ht
    rw [Nat.ble_eq] at hmin
    rw [Bool.and_eq_true]
    refine ⟨Bool.and_eq_true_iff.mpr ⟨hcol,Nat.ble_eq.mpr (by omega)⟩,?_⟩
    let v := down b j e
    let r := j+16-32*v
    let t := heading b r v
    have hv : v≤1 := Nat.and_le_left
    have ht' : t≤1 := Nat.and_le_left
    obtain ⟨hr,hrx,hrmin,hneq⟩ := step_ns j v hv hmin
    have hflip : (b ^^^ 2^(j-1)).testBit (r-1)=b.testBit (r-1) := by
      rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by exact hneq)]
      simp
    have he₁ : turn (b.testBit (j-1)) (ew e) = ns v := go_down b j e he
    have he₂ : turn (b.testBit (r-1)) (ns v) = ew t := go_across b r v hv
    have hs' : ¬ (over z || r%16==0)=true := by rw [show r%16=j%16 from hrx];exact hs
    have hvr : ns v≠.east := by unfold ns;split <;> decide
    dsimp only
    rw [he₁,hr,renew_ns,direct,Bool.and_eq_true]
    refine ⟨permit_vertical _ _ _ _ hvr,?_⟩
    rw [ite_eq_right hs',Bool.and_eq_true]
    refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,Nat.ble_eq.mpr hrmin⟩,?_⟩
    · rw [hrx];exact hcol
    dsimp only
    rw [hflip,he₂,renew_same z r j (ew t) hrx,step_ew r t ht']
    change lane f ((b ^^^ (1 <<< (j-1))) ^^^ (1 <<< (r-1))) a
      (Nat.add z (Nat.mul t (Nat.land 4294967295
        (Nat.shiftRight 1298074253321695479970900652064768 (Nat.mul 32 (Nat.mod j 16))))))
      (r+2*t-1) t = true at hnext
    rw [Nat.one_shiftLeft,Nat.one_shiftLeft,lane_charge j z t (Nat.ble_eq.mp hcol) ht'] at hnext
    exact ih ht' hnext

private theorem vertical_start {f b a z j : Nat} {d : Direction}
    (hd : d=.north ∨ d=.south) (hf : f%2=1) (h : solid f b a z j d=true) :
    direct f b a z j d=true := by
  have hv : d≠.east := by rcases hd with rfl|rfl <;> decide
  have hs : (if over z || j%16==0 then true
      else (Nat.ble (j%16) 13 && Nat.ble 16 j) &&
        let e := turn (b.testBit (j-1)) d
        lane (f/2) (b ^^^ 2^(j-1)) a (renew z j e) (Eight.jump j e) (if e=.east then 1 else 0)) = true :=
    by rcases hd with rfl|rfl <;> exact h
  rw [show f=2*(f/2)+1 by omega,direct,Bool.and_eq_true]
  refine ⟨permit_vertical _ _ _ _ hv,?_⟩
  split at hs
  · rename_i h₁
    rw [ite_eq_left h₁]
  rename_i h₁
  rw [ite_eq_right h₁,Bool.and_eq_true]
  have h₂ := Bool.and_eq_true_iff.mp hs
  refine ⟨h₂.1,?_⟩
  have h₃ := lane_refines (e:=if turn (b.testBit (j-1)) d=.east then 1 else 0)
    (by split <;> decide) h₂.2
  have he : ew (if turn (b.testBit (j-1)) d=.east then 1 else 0)=turn (b.testBit (j-1)) d := by
    rcases hd with rfl|rfl <;> cases b.testBit (j-1) <;> decide
  rw [he] at h₃
  exact h₃

theorem solid_refines {f b a z j : Nat} {d : Direction}
    (hc : Clock f d) (h : solid f b a z j d=true) : direct f b a z j d=true := by
  cases d
  · exact vertical_start (.inl rfl) hc h
  · rw [Clock] at hc
    rw [show f=2*(f/2) by omega]
    exact lane_refines (e:=1) (by decide) h
  · exact vertical_start (.inr rfl) hc h
  · rw [Clock] at hc
    rw [show f=2*(f/2) by omega]
    exact lane_refines (e:=0) (by decide) h

#print axioms lane_refines
#print axioms solid_refines

end LangtonsAnt.FreshPieces.Halo
