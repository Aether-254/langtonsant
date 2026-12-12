import LowHalo
import LowCorners

/-!
# With at most five extra marks, every distant occupied line is extremal

Two different distant lines on the same side would cost four extra
marks there, as well as two more in the opposite closed half-plane.
Consequently a mark distant in both coordinates is a corner of a box
containing all current marks and any prescribed bounded region.
-/
namespace LangtonsAnt.LowBlack
open BoardTrace

def Extreme (B : Nat) (x y : Int) : Prop :=
  ((B : Int) < x → y ≤ x) ∧ (x < -(B : Int) → x ≤ y)

def Inward (B : Nat) (p q : Point) : Prop :=
  Extreme B p.1 q.1 ∧ Extreme B p.2 q.2

theorem inward_small {B : Nat} {p q : Point} (hx : q.1.natAbs ≤ B) (hy : q.2.natAbs ≤ B) :
    Inward B p q := by
  unfold Inward Extreme
  omega

def farEnd (x : Int) (D : Nat) : Int := if 0 < x then -(D : Int) else D

def oppositeEnd (p : Point) (D : Nat) : Point := (farEnd p.1 D,farEnd p.2 D)

theorem Inward.box {B D : Nat} {p q : Point} (h : Inward B p q) (ho : Cluster.Outside B p)
    (hx : q.1.natAbs ≤ D) (hy : q.2.natAbs ≤ D) : Box p (oppositeEnd p D) q := by
  simp only [Inward,Extreme,Cluster.Outside,Box,AxisBox,oppositeEnd,farEnd] at h ho ⊢
  split <;> split <;> omega

namespace Cluster
variable {s : State} {k n R B : Nat} {c : Cluster s k} {p q : Point}

theorem Halo.cost (h : c.Halo n B) (hf : c.Fence R) (hr : R ≤ B)
    (hc : ∀ b, (coord b c.pos).natAbs ≤ B) (hn : c.sel n) (b positive : Bool)
    (hp : (run s n).board p = true) (hq : (run s n).board q = true)
    (hx : B < (coord b p).natAbs) (hy : B < (coord b q).natAbs)
    (hg : coord b p ≠ coord b q)
    (hp' : ¬ Side positive (coord b c.pos) (coord b p))
    (hq' : ¬ Side positive (coord b c.pos) (coord b q)) : c.marks.length + 6 ≤ k := by
  obtain ⟨a,ha,hap,ha'⟩ := hf.partner_extra hn b (by omega : R < (coord b p).natAbs) hp
  obtain ⟨d,hd,hdq,hd'⟩ := hf.partner_extra hn b (by omega : R < (coord b q).natAbs) hq
  obtain ⟨u,v,huv,hu,hv,hu',hv'⟩ := h.pair hf hr hc hn b positive
  have h₁ : a ≠ d := fun he => hg (hap.symm.trans ((congrArg (coord b) he).trans hdq))
  have h₂ : a ≠ q := fun he => hg (hap.symm.trans (congrArg (coord b) he))
  have h₃ : p ≠ d := fun he => hg ((congrArg (coord b) he).trans hdq)
  have h₄ : p ≠ q := fun he => hg (congrArg (coord b) he)
  have h₅ : c.Extra n p := ⟨hp,hf.off b (by omega)⟩
  have h₆ : c.Extra n q := ⟨hq,hf.off b (by omega)⟩
  have hd₁ : [a,p,d,q].Nodup := by simp [ha,hd,h₁,h₂,h₃,h₄]
  have hd₂ : [u,v].Nodup := by simp [huv]
  have hn' : ([a,p,d,q] ++ [u,v]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hd₁,hd₂,?_⟩
    intro z hz t ht he
    subst t
    have hs : Side positive (coord b c.pos) (coord b z) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl <;> assumption
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [hap] at hs;exact hp' hs
    · exact hp' hs
    · rw [hdq] at hs;exact hq' hs
    · exact hq' hs
  exact extra_size hn hn' (by
    intro z hz
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | rfl | rfl <;> assumption)

theorem Halo.extreme (h : c.Halo n B) (hf : c.Fence R) (hr : R ≤ B)
    (hc : ∀ b, (coord b c.pos).natAbs ≤ B) (hn : c.sel n)
    (hk : k ≤ c.marks.length + 5) (b : Bool)
    (hp : (run s n).board p = true) (hq : (run s n).board q = true) :
    Extreme B (coord b p) (coord b q) := by
  have hm := hc b
  constructor
  · intro hx
    apply Int.le_of_not_gt
    intro hy
    have := h.cost hf hr hc hn b false hp hq (by omega) (by omega) (by omega)
      (by simp [Side];omega) (by simp [Side];omega)
    omega
  · intro hx
    apply Int.le_of_not_gt
    intro hy
    have := h.cost hf hr hc hn b true hp hq (by omega) (by omega) (by omega)
      (by simp [Side];omega) (by simp [Side];omega)
    omega

theorem Halo.inward (h : c.Halo n B) (hf : c.Fence R) (hr : R ≤ B)
    (hc : ∀ b, (coord b c.pos).natAbs ≤ B) (hn : c.sel n)
    (hk : k ≤ c.marks.length + 5)
    (hp : (run s n).board p = true) (hq : (run s n).board q = true) :
    Inward B p q :=
  ⟨h.extreme hf hr hc hn hk false hp hq,h.extreme hf hr hc hn hk true hp hq⟩

end Cluster
end LangtonsAnt.LowBlack
