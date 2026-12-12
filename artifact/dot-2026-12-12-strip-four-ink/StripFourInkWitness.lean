import StripFourWitness
import StripFourInkBound

/-!
# The coefficient 30 cannot be improved

A central stack of single-black rows contributes three twenty-step
passes per pair of rows. The construction has 8+2k black cells and
stays in four columns for 196+60k positions.
-/

namespace LangtonsAnt.StripFour.Tape.Sparse

def rise (l u : List Nat) : Cursor := ⟨2::l,u,2,.north⟩
def fall (l u : List Nat) : Cursor := ⟨8::l,2::1::u,2,.south⟩

def roof : List Nat := [1,1,0,4,0,0,6,0]
def turned : List Nat := [9,13,9,9,9,6]
def stone : List Nat := [14,0,0,6,0]
def spent : List Nat := [14,9,9,9,6]

def seed (k : Nat) : Cursor := ⟨[8,0,0,6,0],0::layer 1 1 k roof,2,.east⟩

theorem launch (k : Nat) :
    play 5 (seed k) = some (rise stone (layer 1 1 k roof)) := by rfl

theorem climb (l u : List Nat) :
    play 20 (rise l (1::1::u)) = some (rise (8::8::l) u) := by rfl

theorem descend (l u : List Nat) :
    play 20 (fall (8::8::l) u) = some (fall l (1::1::u)) := by rfl

set_option maxRecDepth 8192 in
theorem pivot (l : List Nat) : play 92 (rise l roof) = some (fall l turned) := by rfl

theorem base (u : List Nat) :
    play 68 (fall stone u) = some (rise spent (1::1::u)) := by rfl

def endAt (l : List Nat) : Cursor := ⟨5::14::8::8::l,[9,9,9,9,6],4,.east⟩

theorem finish (l : List Nat) :
    play 31 (rise l (1::1::turned)) = some (endAt l) := by rfl

theorem climb_many (l u : List Nat) (k : Nat) :
    play (20*k) (rise l (layer 1 1 k u)) = some (rise (layer 8 8 k l) u) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have h := play_join (climb l (layer 1 1 k u)) (ih (8::8::l))
    rw [layer_end,show 20+20*k=20*(k+1) by omega] at h
    exact h

theorem descend_many (l u : List Nat) (k : Nat) :
    play (20*k) (fall (layer 8 8 k l) u) = some (fall l (layer 1 1 k u)) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have h := play_join (descend (layer 8 8 k l) u) (ih (1::1::u))
    rw [layer_end,show 20+20*k=20*(k+1) by omega] at h
    exact h

theorem replay (k : Nat) :
    play (196+60*k) (seed k) = some (endAt (layer 8 8 k spent)) := by
  have h₀ := play_join (launch k) (climb_many stone roof k)
  have h₁ := play_join h₀ (pivot _)
  have h₂ := play_join h₁ (descend_many _ _ k)
  have h₃ := play_join h₂ (base _)
  have h₄ := climb_many spent (1::1::turned) k
  rw [layer_end] at h₄
  have h₅ := play_join (play_join h₃ h₄) (finish _)
  rw [show 5+20*k+92+20*k+68+20*k+31=196+60*k by omega] at h₅
  exact h₅

def painted (m : Nat) (y : Int) : List Point :=
  [(0,y),(1,y),(2,y),(3,y)].filter (fun q : Point => m.testBit q.1.toNat)

def support : List Nat → Int → List Point
  | [],_ => []
  | m::l,y => painted m y ++ support l (y+1)

theorem marked {x : Int} (hx : 0≤x ∧ x≤3) (j : Nat) (v : List Nat) (y : Int)
    (hh : (v[j]?.getD 0).testBit x.toNat=true) : (x,y+(j:Int)) ∈ support v y := by
  induction v generalizing j y with
  | nil => simp at hh
  | cons m v ih =>
    rw [support,List.mem_append]
    cases j with
    | zero =>
      left
      simp only [painted,List.mem_filter,List.mem_cons,List.not_mem_nil,or_false,
        Prod.mk.injEq,Int.cast_ofNat_Int,Int.add_zero,and_true]
      exact ⟨by omega,hh⟩
    | succ j =>
      right
      rw [show y+((j+1:Nat):Int)=y+1+(j:Int) by omega]
      exact ih j _ hh

theorem cover (t : Cursor) (p : Point) (h : (embed t).board p=true) :
    p ∈ support (t.lo.reverse ++ t.hi) 0 := by
  obtain ⟨x,y⟩ := p
  simp only [embed,paint,Bool.and_eq_true,decide_eq_true_eq] at h
  have he := marked (x:=x) ⟨h.1.1,h.1.2.1⟩ y.toNat _ 0 h.2
  rw [Int.zero_add,Int.toNat_of_nonneg h.1.2.2] at he
  exact he

def mass (m : Nat) := (painted m 0).length

theorem painted_length (m : Nat) (y : Int) : (painted m y).length = mass m := by
  unfold mass
  simp only [painted,List.filter_cons,List.filter_nil]
  cases m.testBit (0:Int).toNat <;> cases m.testBit (1:Int).toNat <;>
    cases m.testBit (2:Int).toNat <;> cases m.testBit (3:Int).toNat <;> rfl

theorem paid (k : Nat) (y : Int) :
    (support (layer 1 1 k roof) y).length = 5+2*k := by
  induction k generalizing y with
  | zero =>
    change (support roof y).length = 5
    simp only [roof,support,List.length_append,painted_length]
    rfl
  | succ k ih =>
    rw [layer,support,support,List.length_append,List.length_append,ih]
    simp only [painted_length]
    change 1+(1+(5+2*k))=5+2*(k+1)
    omega

theorem size (k : Nat) :
    (support ((seed k).lo.reverse ++ (seed k).hi) 0).length = 8+2*k := by
  change (support (0::6::0::0::8::0::layer 1 1 k roof) 0).length=_
  simp only [support,List.length_append,paid]
  change 0+(2+(0+(0+(1+(0+(5+2*k))))))=8+2*k
  omega

theorem marked_inv {v : List Nat} {x y z : Int} (h : (x,y)∈support v z) :
    0≤x ∧ x≤3 ∧ z≤y ∧ (v[(y-z).toNat]?.getD 0).testBit x.toNat=true := by
  induction v generalizing z with
  | nil => contradiction
  | cons m v ih =>
    rw [support,List.mem_append] at h
    rcases h with h|h
    · rw [painted,List.mem_filter] at h
      have he := h.1
      simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at he
      rw [show (y-z).toNat=0 by omega]
      exact ⟨by omega,by omega,by omega,h.2⟩
    · obtain ⟨h₀,h₁,h₂,h₃⟩ := ih h
      rw [show (y-z).toNat=(y-(z+1)).toNat+1 by omega,List.getElem?_cons_succ]
      exact ⟨h₀,h₁,by omega,h₃⟩

theorem clean (v : List Nat) (z : Int) : (support v z).Nodup := by
  induction v generalizing z with
  | nil => simp [support]
  | cons m v ih =>
    rw [support,List.nodup_append]
    refine ⟨List.Nodup.sublist List.filter_sublist (by simp),ih _,?_⟩
    rintro ⟨x,y⟩ h b hb he
    subst b
    have := (marked_inv hb).2.2.1
    have hh := (List.mem_filter.mp h).1
    simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at hh
    omega

theorem exact_support (t : Cursor) (p : Point) :
    (embed t).board p=true ↔ p∈support (t.lo.reverse ++ t.hi) 0 := by
  refine ⟨cover t p,?_⟩
  obtain ⟨x,y⟩ := p
  intro h
  obtain ⟨h₀,h₁,h₂,h₃⟩ := marked_inv h
  rw [Int.sub_zero] at h₃
  simp only [embed,paint,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨h₀,h₁,h₂⟩,h₃⟩

end LangtonsAnt.StripFour.Tape.Sparse

namespace LangtonsAnt.StripFour
open Tape Tape.Sparse

theorem sparse_witness (k : Nat) :
    ∃ s : State, ∃ cells : List Point,
      cells.Nodup ∧ cells.length=8+2*k ∧ (∀ p, s.board p=true ↔ p∈cells) ∧
      (∀ i, i<196+60*k → 0≤(run s i).pos.1 ∧ (run s i).pos.1≤3) ∧
      (run s (196+60*k)).pos.1=4 := by
  obtain ⟨hb,he⟩ := play_sound (Sparse.replay k)
  refine ⟨embed (seed k),support ((seed k).lo.reverse ++ (seed k).hi) 0,
    clean _ _,size k,exact_support _,fun i hi => ⟨(hb i hi).1,(hb i hi).2.1⟩,?_⟩
  rw [he]
  rfl

/-- Any uniform affine estimate b*n ≤ a*M+C on four-column residence
requires slope a/b at least 30. Even the all-finite case suffices. -/
theorem black_slope {a b C : Nat}
    (h : ∀ (s : State) (cells : List Point) (n : Nat),
      cells.Nodup → (∀ p, s.board p=true ↔ p∈cells) →
      (∀ i, i<n → 0≤(run s i).pos.1 ∧ (run s i).pos.1≤3) →
      b*n≤a*cells.length+C) : 30*b≤a := by
  by_cases ha : 30*b≤a
  · exact ha
  let k := C+44*b
  obtain ⟨s,l,hl,hsize,hc,hb,_⟩ := sparse_witness k
  have he := h s l (196+60*k) hl hc hb
  rw [hsize] at he
  have hm := Nat.mul_le_mul_right (8+2*k) (show a+1≤30*b by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←Nat.mul_left_comm] at hm
  have hi : 30*(8+2*k)=196+60*k+44 := by omega
  rw [hi,Nat.mul_add b (196+60*k) 44,Nat.mul_comm b 44] at hm
  unfold k at *
  omega

end LangtonsAnt.StripFour
