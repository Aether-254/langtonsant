import BandView

/-!
# Two simultaneous charges for each layer

Concentration near an extreme row is cheaper than the global tariff.
Use the smaller of the layer rate and the global rate.
-/

namespace LangtonsAnt.RangePower.Root.Cone.Bands
open Patch (Guard)
noncomputable section

def width (m h : Nat) := m-4*h

def ticket (m K h : Nat) :=
  min (threshold m K) (1+4*(width m h * cap K h))

variable {A : List Point} {s : State} {p : Point} {h n K m d a : Nat}

private theorem grow (e b : Nat) (hb : 2≤b) : 2*e+b ≤ b*2^e := by
  induction e with
  | zero => simp
  | succ e ih => rw [Nat.pow_succ,←Nat.mul_assoc];omega

private theorem thin (hw : 3 ≤ width m h) (hd : d≤h) (ha : 2*h+(2*d+a)+1 ≤ m) :
    a*cap K d + cap K h ≤ width m h * cap K h := by
  let b := width m h - 1
  let e := h-d
  have hb : 2≤b := by unfold b;omega
  have hg : a≤b*2^e := by
    apply Nat.le_trans _ (grow e b hb)
    unfold b e width
    omega
  have hx := Nat.mul_le_mul_right (cap K d) hg
  have he : 2^e*cap K d = cap K h := by
    unfold cap
    rw [Nat.mul_left_comm,←Nat.pow_add,show e+d=h by unfold e;omega]
  rw [Nat.mul_assoc,he] at hx
  rw [show width m h = b+1 by unfold b;omega,Nat.succ_mul]
  omega

theorem local_cap (g : Guard s n A K) (hm : 3≤width A.length h) (hp : layer A h p) :
    visits s n p ≤ ticket A.length K h := by
  unfold ticket
  refine Nat.le_min.mpr ⟨bound g hp.1.1,?_⟩
  obtain ⟨t,B,q,gt,hq,hv,hc,hs⟩ := view g hp
  have he := quadrant gt hq (Nat.le_refl _)
  have hg := thin (K:=K) (a:=rays B q) hm hc hs
  have hx := cap_le K h
  omega

theorem ticket_upper (m K h : Nat) : ticket m K h ≤ threshold m K :=
  Nat.min_le_left _ _

theorem tariff_upper (m K : Nat) : threshold m K ≤ 1+6*cap K ((m-1)/4) := by
  have hh := Nat.mul_le_mul_left (2*K+1) (factor_upper m)
  rw [Nat.mul_left_comm (2*K+1) 3] at hh
  unfold threshold cap
  omega

theorem advance (hw : 8≤width m h) (K : Nat) : ticket m K h ≤ ticket m K (h+1) := by
  have hd : width m h ≤ width m (h+1)*2 := by unfold width at *;omega
  have hu := Nat.mul_le_mul_right (cap K h) hd
  rw [Nat.mul_right_comm,Nat.mul_assoc,←cap_double] at hu
  unfold ticket
  omega

end
end LangtonsAnt.RangePower.Root.Cone.Bands
