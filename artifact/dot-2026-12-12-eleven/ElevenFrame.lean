import ElevenMachine

/-!
Embedding of the physical board in the paired checker. The 44-bit
spacing separates all allowed ranks, including both extreme guards.
-/
namespace LangtonsAnt.Oblique.Eleven

def rank (q : Bool) (p : Point) : Int := (if q then p.1 else -p.1) + 3*p.2

structure Frame where
  q : Bool
  wide : Bool
  X : Int
  B : Int

namespace Frame
variable {F : Frame} {p r : Point} {b : Nat} {a : Board}

def z (F : Frame) (p : Point) := rank F.q p - F.B + 4

def fits (F : Frame) (p : Point) := (low F.wide : Int) ≤ F.z p ∧ F.z p ≤ high F.wide

def lane (F : Frame) (p : Point) := idx (p.1-F.X).toNat (F.z p).toNat

def Tracks (F : Frame) (a : Board) (b : Nat) :=
  ∀ p, F.X ≤ p.1 → F.fits p → a p = b.testBit (F.lane p)

theorem limits (h : F.fits p) : 4 ≤ F.z p ∧ F.z p ≤ 41 := by
  unfold fits low high at h
  split at h <;> omega

theorem legal (h : F.fits p) : bad F.wide (F.z p).toNat = false := by
  unfold bad
  have := limits h
  unfold fits at h
  simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
  omega

theorem inj (hx : F.X ≤ p.1) (hy : F.X ≤ r.1) (hp : F.fits p) (hr : F.fits r)
    (he : F.lane p = F.lane r) : p = r := by
  have ht := limits hp
  have hu := limits hr
  unfold lane idx at he
  have hv : p.1 = r.1 := by omega
  have hw : F.z p = F.z r := by omega
  unfold z rank at hw
  rw [hv] at hw
  exact Prod.ext hv (by omega)

theorem Tracks.flip_at (ha : F.Tracks a b) (hx : F.X ≤ p.1) (hp : F.fits p) :
    F.Tracks (flip a p) (bump b (p.1-F.X).toNat (F.z p).toNat) := by
  intro r hy hr
  have he : F.lane p = F.lane r ↔ r = p :=
    ⟨fun h => (inj hx hy hp hr h).symm,fun h => by rw [h]⟩
  change flip a p r = (b ^^^ 2^(F.lane p)).testBit (F.lane r)
  rw [Nat.testBit_xor,Nat.testBit_two_pow,←ha r hy hr]
  by_cases h : r = p
  · subst r; simp
  · simp [flip_other _ h,mt he.mp h]

theorem Tracks.left (ha : F.Tracks a b) (hp : p.1 < F.X) :
    F.Tracks (flip a p) b := by
  intro r hy hr
  have hne : r ≠ p := by intro h; subst r; omega
  rw [flip_other _ hne,ha r hy hr]

def Aligned (F : Frame) (s : State) :=
  (3*(1-axisParity s) - (if F.q then 2 else 4)*F.X - F.B) % 6 =
    if F.q then 0 else 5

theorem port {p r : Point} {s : State} (ha : F.Aligned s) (hc : axisParity s = (weight p+1)%2)
    (hx : p.1 = F.X) (hm : move r .east = p) (hp : F.fits p) (hr : F.fits r) :
    (F.z p).toNat ∈ ports F.q F.wide := by
  have hh : F.z p % 6 = if F.q then 4 else 3 := by
    unfold Aligned at ha
    unfold z rank
    unfold weight at hc
    cases hq : F.q <;> simp only [hq,↓reduceIte,Bool.false_eq_true] at ha ⊢ <;> omega
  have hv : F.z r = F.z p + (if F.q then -1 else 1) := by
    rw [←hm]
    unfold z rank
    cases F.q <;> simp [move] <;> omega
  unfold fits at hp hr
  rw [hv] at hr
  cases hq : F.q <;> cases hw : F.wide <;>
    simp only [hq,hw,low,high,ports,↓reduceIte,Bool.false_eq_true,
      List.mem_cons,List.not_mem_nil,or_false] at hp hr hh ⊢ <;> omega

theorem place (q : Bool) (s : State) (X L : Int)
    (h : ∀ t, L ≤ rank q (run s t).pos ∧ rank q (run s t).pos ≤ L+32) :
    ∃ F : Frame, F.X = X ∧ F.q = q ∧ F.Aligned s ∧ ∀ t, F.fits (run s t).pos := by
  let v := 3*(1-axisParity s) - (if q then 2 else 4)*X
  let d := (L-v+(if q then 0 else 5))%6
  refine ⟨⟨q,decide (4 ≤ d),X,L-d⟩,rfl,rfl,?_,?_⟩
  · change (v-(L-d))%6 = if q then 0 else 5
    unfold d
    split <;> omega
  · intro t
    have hh := h t
    have hd : 0 ≤ d ∧ d ≤ 5 := by unfold d; omega
    simp only [fits,z,low,high,decide_eq_true_eq]
    split <;> omega

end Frame
end LangtonsAnt.Oblique.Eleven
