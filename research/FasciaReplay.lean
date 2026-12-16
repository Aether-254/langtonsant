import FasciaCheck
import WallSound

namespace LangtonsAnt.Oblique.Fascia
open WidthTen Mirror

variable {s : State} {p : Point} {X B : Int} {a : Board} {b f x h k : Nat} {e : Bool}

/-- Two reserve rows across the nine-column patch. No assertion is made
about the whole upper half-plane after the first contact. -/
def Clear (X B : Int) (a : Board) :=
  ∀ p : Point, X+1 ≤ p.1 → p.1 ≤ X+9 → B+11 ≤ weight p → weight p ≤ B+12 → a p = false

theorem Clear.keep (ht : Clear X B a) (hp : p.1 ≤ X ∨ weight p ≤ B+10) :
    Clear X B (flip a p) := by
  intro r h1 h2 h3 h4
  rw [flip_other _ (by intro he; subst r; omega : r ≠ p),ht r h1 h2 h3 h4]

structure Guard (X B : Int) (s : State) (dark : Bool := false) : Prop where
  inner : Wall.Guarded X B (radius dark) s
  outer : ∀ i, X+1 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+9 →
    weight (run s i).pos ≤ B+12
  lip : dark = true → ∀ i, (run s i).pos.1 = X+6 → weight (run s i).pos ≤ B+11

variable {dark : Bool}

theorem Guard.after (hg : Guard X B s dark) (n : Nat) : Guard X B (run s n) dark := by
  refine ⟨hg.inner.after n,?_,?_⟩
  · intro i; rw [←run_add]; exact hg.outer _
  · intro h i; rw [←run_add]; exact hg.lip h _

def Patch (X B : Int) (a : Board) (b : Nat) :=
  ∀ p : Point, X+1 ≤ p.1 → p.1 ≤ X+9 → B ≤ weight p → weight p ≤ B+12 →
    a p = b.testBit (address (p.1-X) (weight p-B+1))

theorem patch (ht : CellMask (X+1) B a b) (hc : Clear X B a) :
    Patch X B a (b % 2^99) := by
  intro r h1 h2 h3 h4
  rw [Nat.testBit_mod_two_pow]
  unfold address
  split
  · have hi : 11*(r.1-X-1).toNat + (weight r-B+1-1).toNat < 99 := by omega
    rw [decide_eq_true hi,Bool.true_and,ht r h1 h3 (by omega)]
    congr 1
    omega
  · rw [decide_eq_false (by omega),Bool.false_and,hc r h1 h2 (by omega) h4]

theorem Patch.bump (ht : Patch X B a b) (hx : X+1 ≤ p.1) (hu : p.1 ≤ X+9)
    (hl : B ≤ weight p) (hh : weight p ≤ B+12) :
    Patch X B (flip a p) (b ^^^ 2^address (p.1-X) (weight p-B+1)) := by
  intro r h1 h2 h3 h4
  rw [Nat.testBit_xor,Nat.testBit_two_pow,←ht r h1 h2 h3 h4]
  by_cases he : r = p
  · subst r; simp
  have hn : address (p.1-X) (weight p-B+1) ≠ address (r.1-X) (weight r-B+1) := by
    intro hm
    apply he
    unfold address weight at *
    split at hm <;> split at hm <;> apply Prod.ext <;> omega
  simp [flip_other _ he,hn]

theorem impossible (hg : Guard X B s dark) (hp : Patch X B s.board b)
    (hs : follow dark f b (s.pos.1-X) (weight s.pos-B+1) s.dir = true) : False := by
  induction f generalizing s b with
  | zero => contradiction
  | succ f ih =>
    rw [follow] at hs
    split at hs
    · contradiction
    next hr =>
      have h2 : s.pos.1 ≤ X+9 := by omega
      have h4 : weight s.pos ≤ B+12 := by
        by_cases h : X+1 ≤ s.pos.1
        · exact hg.outer 0 h h2
        have hi : Bounded B s := hg.inner 0 (by rw [run_zero];omega)
          (by rw [run_zero];omega)
        unfold Bounded at hi
        omega
      split at hs
      next hf =>
        rcases hf with ⟨hx,hy⟩ | ⟨hd,hx,hy⟩ | hy
        · have hi : Bounded B s := hg.inner 0 (by rw [run_zero];omega)
            (by rw [run_zero];omega)
          unfold Bounded at hi; omega
        · have hi : weight s.pos ≤ B+11 := hg.lip hd 0 (by rw [run_zero];omega)
          omega
        · omega
      next =>
        split at hs
        · contradiction
        have h1 : X+1 ≤ s.pos.1 := by omega
        have h3 : B ≤ weight s.pos := by omega
        refine ih (s:=step s) (hg.after 1) (hp.bump h1 h2 h3 h4) ?_
        simp only [step,move_x,move_weight,hp s.pos h1 h2 h3 h4]
        rw [show ∀ a c d : Int, a+c-d=a-d+c by intros; omega]
        rw [show ∀ a c d : Int, a+c-d+1=a-d+1+c by intros; omega]
        exact hs

theorem contact_impossible (hg : Guard X B s) (hc : Clear X B s.board)
    (ht : Wall.Scene false X B s b x h e) (hx : 0 < x) (hh : ¬outside h = true)
    (ho : outside (Wall.mid false b x h e) = true)
    (htest : contact b x h (Wall.mid false b x h e) = true) : False := by
  obtain ⟨hx',hh',_⟩ := ht.pair hx hh
  have h₀ := ht.xpos
  have h₁ := ht.height
  rw [outside_iff] at hh ho
  simp only [contact,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at htest
  rcases htest with h6 | ⟨hm,hf⟩
  · have hi : Bounded B (step s) := hg.inner 1
      (show X-1 ≤ (step s).pos.1 by omega) (show (step s).pos.1 ≤ X+6 by omega)
    unfold Bounded at hi
    omega
  · have hi : 11*(s.pos.1-(X+1)).toNat + (weight s.pos-B).toNat = cell x h := by
      unfold cell;omega
    have htape : CellMask (X+1) B s.board b := ht.tape
    have hp := htape.flip_at (p:=s.pos) (by omega) (by omega) (by omega)
    rw [hi,←Nat.one_mul (2^cell x h),←Nat.shiftLeft_eq] at hp
    have hd : (step s).dir = .north := by
      have hv : (step s).pos = move s.pos (step s).dir := rfl
      rw [hv] at hx' hh'
      cases he : (step s).dir <;> rw [he] at hx' hh' <;>
        simp [move,weight] at hx' hh' h₁ ⊢ <;> omega
    apply impossible (s:=step s) (hg.after 1) (patch hp (hc.keep (.inr (by omega))))
    rw [hd,show (step s).pos.1-X = x by omega,show weight (step s).pos-B+1 = 12 by omega]
    exact hf

theorem test_eq (k b x h : Nat) (e : Bool) :
    test k b x h e =
      if outside h then false
      else if x == 0 then true
      else match k with
      | 0 => true
      | j+1 =>
        let m := Wall.mid false b x h e
        let r := Wall.out false b x h e
        if outside m then contact b x h m
        else test j (Wall.bits false b x h e) (shift x r) (shift m r) r := by
  cases k <;> rfl

theorem no_wall (hg : Guard X B s) (hc : Clear X B s.board)
    (ht : Wall.Scene false X B s b x h e) (hs : test k b x h e = true) :
    Wall.fly false k b x h e ≠ .wall := by
  intro hw
  induction k using Nat.strongRecOn generalizing s b x h e with
  | ind k ih =>
    rw [Wall.fly_eq] at hw
    rw [test_eq] at hs
    by_cases hh : outside h = true
    · rw [ite_eq_left hh] at hs; contradiction
    simp only [Bool.false_and,Bool.false_eq_true,hh,↓reduceIte] at hw hs
    by_cases hx : (x == 0) = true
    · rw [ite_eq_left hx] at hw; contradiction
    rw [ite_eq_right hx] at hw hs
    split at hw
    · contradiction
    cases k with
    | zero => contradiction
    | succ k =>
      have hp : 0 < x := by simp only [beq_iff_eq] at hx; omega
      obtain ⟨_,hh',hn⟩ := ht.pair hp hh
      dsimp only at hs hw
      by_cases hm : outside (Wall.mid false b x h e) = true
      · rw [ite_eq_left hm] at hs
        exact contact_impossible hg hc ht hp hh hm hs
      rw [ite_eq_right hm] at hs hw
      have hc' : Clear X B (step (step s)).board := by
        have := ht.height
        rw [outside_iff] at hh hm
        exact (hc.keep (p:=s.pos) (.inr (by omega))).keep (p:=(step s).pos) (.inr (by omega))
      exact ih k (by omega) (hg.after 2) hc' (hn hm) hs hw

end LangtonsAnt.Oblique.Fascia
