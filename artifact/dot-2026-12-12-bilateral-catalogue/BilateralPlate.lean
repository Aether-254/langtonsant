import BilateralPairs

/-!
# A finite suffix plate for all simultaneous phase tests

In guide coordinates all live queries in the radius-seven test square
occur in the first seven blocks. Pack these suffixes in each of four
orientations, using a larger 41 by 41 lattice to avoid wraparound.
Translation into the head frame is then a single right shift. Only
the bits queried by the two mandatory masks need to be correct.
-/
namespace LangtonsAnt.Bilateral.Plate
open Onset Onset.Cost

def Box (r : Nat) (p : Point) := Near (0,0) p r

theorem rotate_box (d : Direction) {r : Nat} {p : Point} (h : Box r p) :
    Box r (rotatePoint d p) := by
  cases d <;> simp only [Box,Near,rotatePoint] at h ⊢ <;> omega

def key (r : Nat) (p : Point) : Nat :=
  (p.1+r).toNat+41*(p.2+r).toNat

theorem inject {p q : Point} {r : Nat} (hr : r≤20) (hp : Box r p)
    (hq : Box r q) (he : key r p=key r q) : p=q := by
  simp only [Box,Near,key] at hp hq he
  apply Prod.ext <;> omega

theorem together {p q : Point} (hp : Box 8 p) (hq : Box 7 q) :
    Box 20 (addPoint p q) ∧ key 13 p+key 7 q=key 20 (addPoint p q) := by
  simp only [Box,Near,key,addPoint] at hp hq ⊢
  omega

theorem dial_box {i : Nat} (hi : i<104) : Box 8 (dial i) := by
  have hx : rowX i≤6 := (phase_digits ⟨i,hi⟩).2
  have hy : rowY i<16 := by unfold rowY;exact Nat.mod_lt _ (by decide)
  simp only [Box,Near,dial]
  omega

def point (t : Nat) := place (t%104) (t/104)

theorem point_eq (t : Nat) : (run guide t).pos=point t := by
  have he := coordinate (j:=t%104) (by omega) (t/104)
  rw [show t%104+t/104*104=t by omega] at he
  exact he

theorem point_box {t : Nat} (ht : t<728) : Box 20 (point t) := by
  have hx : rowX (t%104)≤6 := (phase_digits ⟨t%104,by omega⟩).2
  have hy : rowY (t%104)<16 := by unfold rowY;exact Nat.mod_lt _ (by decide)
  simp only [Box,Near,point,place]
  omega

def history (o : Direction) : Nat → Nat
  | 0 => 0
  | n+1 => history o n ||| 2^key 20 (rotatePoint o (point (727-n)))

theorem history_bit (o : Direction) (n : Nat) (hn : n≤728) (k : Nat) :
    (history o n).testBit k=true ↔
      ∃ t, 728-n≤t ∧ t<728 ∧ key 20 (rotatePoint o (point t))=k := by
  induction n with
  | zero =>
    simp only [history,Nat.zero_testBit,Bool.false_eq_true]
    constructor
    · exact False.elim
    · rintro ⟨t,ht,ht',_⟩
      omega
  | succ n ih =>
    rw [history,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_iff,ih (by omega)]
    constructor
    · rintro (⟨t,a,b,e⟩|e)
      · exact ⟨t,by omega,b,e⟩
      · exact ⟨727-n,by omega,by omega,e⟩
    · rintro ⟨t,a,b,e⟩
      by_cases h : t=727-n
      · exact Or.inr (h ▸ e)
      · exact Or.inl ⟨t,by omega,b,e⟩

/-- Specialize the rotation before exposing the recursion, so the
kernel can share suffixes between all phases facing the same way. -/
def sheet (n : Nat) : Direction → Nat
  | .north => history .north n
  | .east => history .east n
  | .south => history .south n
  | .west => history .west n

theorem sheet_eq (n : Nat) (o : Direction) : sheet n o=history o n := by
  cases o <;> rfl

def canvas (i : Nat) (d : Direction) :=
  sheet (728-i) (orient i d) >>> key 13 (rotatePoint (orient i d) (dial i))

theorem in_time (i t : Nat) (d : Direction) (p : Point) (hp : Box 7 p)
    (he : point t=original i d p) : t<728 := by
  have h := rotate_box (inverseRotation (orient i d)) hp
  have hx : rowX (t%104)≤6 := (phase_digits ⟨t%104,by omega⟩).2
  have ha := congrArg Prod.fst he
  simp only [Box,Near,point,place,original,addPoint,dial] at ha h
  omega

theorem canvas_bit {i : Nat} (hi : i<104) (d : Direction) {p : Point} (hp : Box 7 p) :
    (canvas i d).testBit (key 7 p)=true ↔ live i d p := by
  let o := orient i d
  have hm : rotatePoint o (original i d p)=addPoint (rotatePoint o (dial i)) p := by
    rw [original,rotatePoint_add]
    exact congrArg (addPoint (rotatePoint o (dial i))) (inverse_rotatePoint o p)
  have h := together (rotate_box o (dial_box hi)) hp
  rw [canvas,sheet_eq,Nat.testBit_shiftRight,history_bit _ _ (by omega),
    show 728-(728-i)=i by omega]
  change (∃ t, i≤t ∧ t<728 ∧
    key 20 (rotatePoint o (point t))=key 13 (rotatePoint o (dial i))+key 7 p) ↔ _
  rw [h.2,← hm]
  constructor
  · rintro ⟨t,a,b,e⟩
    have hb : Box 20 (rotatePoint o (original i d p)) := by rw [hm];exact h.1
    have he := inject (by decide) (rotate_box o (point_box b)) hb e
    have hq : point t=original i d p := by
      simpa only [rotatePoint_inverse] using congrArg (rotatePoint (inverseRotation o)) he
    exact ⟨t-i,by rw [point_eq,show i+(t-i)=t by omega,hq]⟩
  · rintro ⟨k,hk⟩
    rw [point_eq] at hk
    exact ⟨i+k,by omega,in_time i _ d p hp hk,by rw [hk]⟩

end LangtonsAnt.Bilateral.Plate
