import TwelveTriangle

/-!
# Local necessary test at every eastern launch in an aligned span-12 strip

Four signed row residues determine an 8-bit fingerprint of the packed
eastern board.  Only 48 fingerprints admit a launch at height 2, 57 at
height 4 and 62 at any higher even height.  Both the exterior closure
and these fingerprint lists are checked in the Lean kernel.
-/
namespace LangtonsAnt.Twelve

def fingerprint (f : Nat → Int) : Nat :=
  (f 1 % 4).toNat + 4 * (f 2 % 4).toNat + 16 * (f 3 % 4).toNat + 64 * (f 4 % 4).toNat

def legal (e : Nat) : Nat :=
  if e=2 then 0x8008908890889000808890889088900080889088908880008088908890880
  else if e=4 then 0x9089908980009089908990890000800090899089800090089089908980009089
  else 0x9089908980009089908990898000908990899089800090089089908980009089

def gate (b e : Nat) : Bool :=
  (legal e).testBit (fingerprint (eastSum b))

def verifies (e masks : Nat) : Bool :=
  (List.range 1024).all fun m =>
    !masks.testBit m ||
      (legal e).testBit (fingerprint (fun j => target e j - rear m j))

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem verifiedTwo : verifies 2 exitTwo = true := by decide +kernel
theorem verifiedFour : verifies 4 exitFour = true := by decide +kernel
theorem verifiedHigh : verifies 6 extMasks = true := by decide +kernel

theorem verification {e masks m : Nat} (h : verifies e masks = true)
    (hm : m < 1024) (hl : masks.testBit m = true) :
    (legal e).testBit (fingerprint (fun j => target e j - rear m j)) = true := by
  simpa [hl] using List.all_eq_true.mp h m (List.mem_range.mpr hm)

theorem gate_sound {s : State} {X B : Int} {t b h : Nat}
    (hx : s.pos.1 < X-4) (hw : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (ha : (B+1)%2 = axisParity s) (hs : ∀ i, i ≤ t →
      B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+12)
    (he : (run s t).dir = .east) (hp : (run s t).pos.1 = X)
    (hh : weight (run s t).pos = B+h) (hl : 2 ≤ h)
    (hm : Subband.Mask 13 X B (run s t).board b) : gate b h = true := by
  obtain ⟨m,hbound,ht,hpermit⟩ := admissible_run hx hw ha
    (fun i (hi : i ≤ t) => (hs i hi).1)
  have hp' : localPt X B (run s t).pos = (0,(h:Int)) := by
    unfold weight at hh
    simp only [localPt,Prod.mk.injEq]
    omega
  rw [he,hp'] at hpermit
  have hsig : fingerprint (eastSum b) = fingerprint (fun j => target h j - rear m j) := by
    have e := fun {j : Nat} (hj : j≤4) => eastSum_mod hx hw ha hs he hp hh hm ht hj
    simp only [fingerprint,e (by decide : 1≤4),e (by decide : 2≤4),
      e (by decide : 3≤4),e (by decide : 4≤4)]
  unfold gate
  rw [hsig]
  by_cases h₂ : h=2
  · subst h; exact verification verifiedTwo hbound hpermit
  by_cases h₄ : h=4
  · subst h; exact verification verifiedFour hbound hpermit
  have hg : 4 < h := by
    rw [←axisParity_run s t] at ha
    unfold axisParity at ha
    simp only [he,Direction.horizontal,↓reduceIte,hh] at ha
    omega
  have hExt : extMasks.testBit m = true :=
    outer_permits (p:=(0,(h:Int))) (d:=.east) (by simp [inside]) hpermit
  have h₆ := verification verifiedHigh hbound hExt
  have te : ∀ j, j≤4 → target h j = target 6 j := by
    intro j hj
    simp [target,show ¬h<j by omega,show h≠j by omega,show ¬6<j by omega,show 6≠j by omega]
  rw [show legal h = legal 6 by simp [legal,h₂,h₄]]
  simpa only [fingerprint,te 1 (by decide),te 2 (by decide),te 3 (by decide),
    te 4 (by decide)] using h₆

#print axioms gate_sound

end LangtonsAnt.Twelve
