import FourteenBook

/-!
# The required successor lanes

A pair of observer output masks and the return-mode rule determine the
set of child obligations. Each nonempty lane must have a corresponding
bit. Extra bits may create checks but cannot remove an actual obligation.
The reference stream is read in descending set-bit order.
-/
namespace LangtonsAnt.Fourteen.Table
set_option maxHeartbeats 0

def markCheck (A : Book) (marks : Nat → Nat) (i : Nat) : Bool :=
  span (fun f => (marks i).testBit f || (bits A.sets (A.panel i) f == 0)) 1 14

theorem marked {A : Book} {marks : Nat → Nat} {i f z : Nat}
    (h : Range (markCheck A marks) 0 A.np) (hi : i<A.np)
    (hf : frontier A.sets (A.panel i) f z) : (marks i).testBit f=true := by
  obtain ⟨h1,h14,hz⟩ := hf
  have hc := Range.of_span (h i (by omega) hi) f h1 (by omega)
  rcases Bool.or_eq_true_iff.mp hc with ha|hb
  · exact ha
  · have he : bits A.sets (A.panel i) f=0 := eq_of_beq hb
    simp [he] at hz

def regular : Nat := 0x5554

theorem regular_bit {f : Nat} (h1 : 1≤f) (h14 : f≤14) (he : f%2=0) :
    regular.testBit f=true := by
  have hv : f=2 ∨ f=4 ∨ f=6 ∨ f=8 ∨ f=10 ∨ f=12 ∨ f=14 := by omega
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def allowed (a h d : Nat) : Nat :=
  if d>0 then regular
  else if a=h+1 then 2^h
  else if a=h then regular else regular ||| 2^h

theorem allowed_bit {a h d f : Nat} (h1 : 1≤f) (h14 : f≤14)
    (hp : permit a h d f=true) : (allowed a h d).testBit f=true := by
  by_cases hd : d>0
  · simp only [permit,ite_eq_left hd,beq_iff_eq] at hp
    simpa [allowed,hd] using regular_bit h1 h14 hp
  by_cases he : a=h+1
  · simp only [permit,ite_eq_right hd,he,beq_self_eq_true,↓reduceIte,beq_iff_eq] at hp
    subst f
    simp [allowed,hd,he]
  by_cases ha : a=h
  · simp [permit,hd,ha] at hp
    simpa [allowed,hd,ha] using regular_bit h1 h14 hp
  simp [permit,hd,he,ha] at hp
  rw [allowed,ite_eq_right hd,ite_eq_right he,ite_eq_right ha,Nat.testBit_or]
  rcases hp with e|e
  · simp [regular_bit h1 h14 e]
  · subst f;simp

/-- A fast untrusted leading-bit selector for the fourteen input lanes. -/
def lead (lanes : Nat) : Nat :=
  let shift := if lanes<256 then 0 else 8
  shift + ((0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6b6db6db6db6db6db6db6db6d9249249249246db6db492240 >>> (3*(lanes >>> shift))) &&& 7)

def eachRef (test : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lanes, _ => lanes==0
  | k+1, lanes, refs =>
    if lanes=0 then true else
    let f := lead lanes
    test f (refs &&& 0x3ffffff) &&
    eachRef test k (lanes ^^^ (1<<<f)) (refs >>> 26)

theorem eachRef_sound {k lanes refs : Nat} {test : Nat → Nat → Bool}
    (h : eachRef test k lanes refs=true) :
    ∀ f, lanes.testBit f=true → ∃ tag, test f tag=true := by
  induction k generalizing lanes refs with
  | zero =>
    intro f hf
    have hz : lanes=0 := eq_of_beq h
    simp [hz] at hf
  | succ k ih =>
    intro f hf
    have hn : lanes≠0 := by intro he;simp [he] at hf
    rw [eachRef,ite_eq_right hn] at h
    obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : f=lead lanes
    · rw [e];exact ⟨_,hp⟩
    · exact ih ht f (by simp [Nat.shiftLeft_eq,hf,Ne.symm e])

end LangtonsAnt.Fourteen.Table
