import LangtonsAnt

/-!
# Four-column strip: a zipper for bounded traces

The current row is the head of the upper stack. A successful replay
checks each departure position, not the final landing; in particular the
last step may leave through a side. Every row mask uses column zero as
its least significant bit. This model is used only to exhibit witnesses.
-/

namespace LangtonsAnt.StripFour.Tape

structure Cursor where
  lo : List Nat
  hi : List Nat
  x : Int
  d : Direction

def tick : Cursor → Option Cursor
  | ⟨_,[],_,_⟩ => none
  | ⟨l,m::u,x,d⟩ =>
    if 0≤x ∧ x≤3 then
      let h := m ^^^ (2^x.toNat)
      match turn (m.testBit x.toNat) d with
      | .north => some ⟨h::l,u,x,.north⟩
      | .east => some ⟨l,h::u,x+1,.east⟩
      | .south =>
        match l with
        | [] => none
        | v::l' => some ⟨l',v::h::u,x,.south⟩
      | .west => some ⟨l,h::u,x-1,.west⟩
    else none

def play : Nat → Cursor → Option Cursor
  | 0,t => some t
  | n+1,t => (tick t).bind (play n)

def height (t : Cursor) := t.lo.length + t.hi.length

def paint (v : List Nat) : Board :=
  fun p => decide (0≤p.1 ∧ p.1≤3 ∧ 0≤p.2) && (v[p.2.toNat]?.getD 0).testBit p.1.toNat

def embed (t : Cursor) : State :=
  ⟨paint (t.lo.reverse ++ t.hi), (t.x,(t.lo.length:Int)), t.d⟩

theorem finite (t : Cursor) : FiniteSupport (embed t).board := by
  refine ⟨(List.range (height t)).flatMap
    (fun j : Nat => [(0,(j:Int)),(1,(j:Int)),(2,(j:Int)),(3,(j:Int))]),?_⟩
  rintro ⟨x,y⟩ h
  simp only [embed,paint,Bool.and_eq_true,decide_eq_true_eq] at h
  have he : y.toNat < height t := by
    apply Classical.byContradiction
    intro hn
    have hm : (t.lo.reverse ++ t.hi).length ≤ y.toNat := by
      simpa [height] using Nat.le_of_not_gt hn
    rw [List.getElem?_eq_none hm,Option.getD_none,Nat.zero_testBit] at h
    exact Bool.false_ne_true h.2
  apply List.mem_flatMap.mpr
  refine ⟨y.toNat,List.mem_range.mpr he,?_⟩
  simp [Int.toNat_of_nonneg (show 0≤y by omega)]
  omega

private theorem paint_cell (l u : List Nat) (x : Int) (m : Nat) (hx : 0≤x ∧ x≤3) :
    paint (l ++ m::u) (x,(l.length:Int)) = m.testBit x.toNat := by
  simp [paint,hx]

private theorem paint_flip (l u : List Nat) (x : Int) (m : Nat) (hx : 0≤x ∧ x≤3) :
    paint (l ++ (m ^^^ 2^x.toNat)::u) =
      LangtonsAnt.flip (paint (l ++ m::u)) (x,(l.length:Int)) := by
  funext p
  by_cases hp : p=(x,(l.length:Int))
  · rw [hp,flip_same,paint_cell l u x _ hx,paint_cell l u x _ hx,Nat.testBit_xor,
      Nat.testBit_two_pow,decide_eq_true rfl,Bool.xor_true]
  rw [flip_other _ hp]
  obtain ⟨a,b⟩ := p
  simp only [paint]
  by_cases hgood : 0≤a ∧ a≤3 ∧ 0≤b
  · by_cases h₁ : b.toNat<l.length
    · rw [List.getElem?_append_left h₁,List.getElem?_append_left h₁]
    have h₂ : l.length≤b.toNat := by omega
    rw [List.getElem?_append_right h₂,List.getElem?_append_right h₂]
    cases hk : b.toNat-l.length with
    | zero =>
      have hn : x.toNat≠a.toNat := by
        intro h
        apply hp
        exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      simp only [List.getElem?_cons_zero,Option.getD_some,Nat.testBit_xor,
        Nat.testBit_two_pow,decide_eq_false hn,Bool.xor_false]
    | succ k => rfl
  simp [hgood]

variable {t u v : Cursor} {n m : Nat}

theorem tick_sound (h : tick t=some u) :
    0≤(embed t).pos.1 ∧ (embed t).pos.1≤3 ∧
    0≤(embed t).pos.2 ∧ (embed t).pos.2<(height t:Int) ∧
    height u=height t ∧ embed u=step (embed t) := by
  obtain ⟨l,q,x,d⟩ := t
  cases q with
  | nil => contradiction
  | cons m w =>
    rw [tick] at h
    by_cases hx : 0≤x ∧ x≤3
    · rw [ite_eq_left hx] at h
      refine ⟨hx.1,hx.2,by simp [embed],by simp [embed,height]; omega,?_⟩
      have he := paint_flip l.reverse w x m hx
      have hc := paint_cell l.reverse w x m hx
      rw [List.length_reverse] at he hc
      cases hd : turn (m.testBit x.toNat) d with
      | north =>
        rw [hd] at h
        cases h
        simp [height,embed,step,move,hc,hd,List.reverse_cons,he]
        omega
      | east =>
        rw [hd] at h
        cases h
        simp [height,embed,step,move,hc,hd,he]
      | south =>
        rw [hd] at h
        cases l with
        | nil => contradiction
        | cons b l =>
          cases h
          simp [List.reverse_cons] at he hc
          simp [height,embed,step,move,hc,hd,List.reverse_cons,he]
          omega
      | west =>
        rw [hd] at h
        cases h
        simp [height,embed,step,move,hc,hd,he]
    rw [ite_eq_right hx] at h
    contradiction

theorem play_join (h : play n t=some u) (g : play m u=some v) :
    play (n+m) t=some v := by
  induction n generalizing t with
  | zero =>
    change some t=some u at h
    cases h
    simpa using g
  | succ n ih =>
    rw [play] at h
    rw [Nat.succ_add,play]
    cases ht : tick t with
    | none => rw [ht] at h; contradiction
    | some q =>
      rw [ht] at h
      exact ih (t:=q) h

theorem play_sound (h : play n t=some u) :
    (∀ i, i<n → 0≤(run (embed t) i).pos.1 ∧ (run (embed t) i).pos.1≤3 ∧
        0≤(run (embed t) i).pos.2 ∧ (run (embed t) i).pos.2<(height t:Int)) ∧
    run (embed t) n=embed u := by
  induction n generalizing t with
  | zero =>
    change some t=some u at h
    cases h
    exact ⟨fun _ hi => by omega,rfl⟩
  | succ n ih =>
    rw [play] at h
    cases ht : tick t with
    | none => rw [ht] at h; contradiction
    | some q =>
      rw [ht] at h
      obtain ⟨h₀,h₁,h₂,h₃,he,hq⟩ := tick_sound ht
      obtain ⟨hw,hf⟩ := ih (t:=q) h
      rw [he,hq] at hw
      rw [hq] at hf
      constructor
      · intro i hi
        cases i with
        | zero => exact ⟨h₀,h₁,h₂,h₃⟩
        | succ i =>
          rw [Nat.add_comm i 1,run_add]
          exact hw i (by omega)
      · rw [Nat.add_comm n 1,run_add]
        exact hf

end LangtonsAnt.StripFour.Tape
