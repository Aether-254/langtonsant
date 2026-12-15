import StandardHighway
import ChordDecision

/-! The moving-normal compactness statement and explicit determinant bound. -/
namespace LangtonsAnt.Oblique

theorem Footprint.check_any {f : FiniteState} {t P : Nat} {v : Point} :
    Footprint.check f t P v=true ↔ HighwayFrom f.toState t P v := by
  by_cases hp : 0<P
  · exact Footprint.check_iff hp
  obtain rfl : P=0 := by omega
  simp only [Footprint.check,Footprint.same_iff,FiniteState.toState_translate,
    FiniteState.toState_run,run_zero]
  have eq : ∀ (r : State), Footprint.Match (translate v r) r ↔ v=(0,0) := by
    intro r
    constructor
    · intro h
      have hx := congrArg Prod.fst h.1
      have hy := congrArg Prod.snd h.1
      simp only [translate,addPoint] at hx hy
      exact Prod.ext (by omega) (by omega)
    · rintro rfl;rw [translate_zero];exact ⟨rfl,rfl⟩
  rw [eq]
  constructor
  · rintro ⟨rfl,_⟩
    simp [HighwayFrom]
  · intro h
    obtain ⟨he,_⟩ := h t (Nat.le_refl _)
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp only [Nat.add_zero] at hx hy
    refine ⟨Prod.ext (by omega) (by omega),?_⟩
    rintro p ⟨j,_,hj,_⟩
    omega

namespace Chord
variable {s : State} {T N t P k p q a b α β : Nat} {m n : Int}

theorem zero_impossible (hβ : 0<β) (hf : FiniteSupport s.board) : ¬Strip s T 0 β := by
  intro h
  have hc := ((free_iff hβ hf).mpr h).chords hβ
  rw [Nat.zero_div] at hc
  generalize run s T=z at hc
  have he : (run z 1).pos=z.pos := by
    rcases hc.grid.axis 0 with hx|hy
    · have h₁ := hc.1 0 1 hx
      have h₂ := hc.1 1 0 hx.symm
      simp only [x,y,run_zero,Int.natCast_zero] at hx h₁ h₂
      exact Prod.ext hx.symm (by omega)
    · have h₁ := hc.2 0 1 hy
      have h₂ := hc.2 1 0 hy.symm
      simp only [x,y,run_zero,Int.natCast_zero] at hy h₁ h₂
      exact Prod.ext (by omega) hy.symm
  have hm : move z.pos (turn (z.board z.pos) z.dir)=z.pos := he
  have hx := congrArg Prod.fst hm
  have hy := congrArg Prod.snd hm
  cases hd : turn (z.board z.pos) z.dir <;> simp only [hd,move] at hx hy <;> omega

def Prefix (s : State) (T N α β a b : Nat) : Prop :=
  0<a ∧ 0<b ∧ ∃ W : Nat, ∃ B : Int, β*W≤α*min a b ∧
    ∀ i, T≤i → i≤N → Inside a b W B (run s i).pos

def Moving (s : State) (T α β : Nat) : Prop :=
  ∀ N, ∃ a b, Prefix s T N α β a b ∨ Prefix (rotateState .east s) T N α β a b

theorem moving_iff (hβ : 0<β) (hf : FiniteSupport s.board) :
    Moving s T α β ↔ Strip s T α β := by
  constructor
  · intro h
    apply (free_iff hβ hf).mp
    intro i j k hi hj hk
    obtain ⟨a,b,⟨ha,hb,W,B,hw,hp⟩|⟨ha,hb,W,B,hw,hp⟩⟩ := h (i+j+k)
    · exact .inl ⟨a,b,W,B,ha,hb,hw,hp i hi (by omega),hp j hj (by omega),hp k hk (by omega)⟩
    · have hr : Fit α β (run (rotateState .east s) i).pos (run (rotateState .east s) j).pos
          (run (rotateState .east s) k).pos :=
        ⟨a,b,W,B,ha,hb,hw,hp i hi (by omega),hp j hj (by omega),hp k hk (by omega)⟩
      rw [rotate_run,rotate_run,rotate_run] at hr
      exact .inr hr
  · intro h N
    rcases h with h|h
    · obtain ⟨a,b,W,B,ha,hb,hw,hp⟩ := h.prefixes N
      exact ⟨a,b,.inl ⟨ha,hb,W,B,hw,hp⟩⟩
    · obtain ⟨a,b,W,B,ha,hb,hw,hp⟩ := h.prefixes N
      exact ⟨a,b,.inr ⟨ha,hb,W,B,hw,hp⟩⟩

def determinant (a b p q : Nat) : Nat := ((a:Int)*q-(b:Int)*p).natAbs

theorem Prefix.price (h : Prefix s T N α β a b) (hh : HighwayFrom s t P (m,n))
    (ht : T≤t) (hk : t+P*k≤N) :
    β*k*(linear a b (m,n)).natAbs ≤ α*min a b := by
  obtain ⟨_,_,W,B,hw,hp⟩ := h
  have hs := diff_bound (hp t ht (by omega)) (hp (t+P*k) (by omega) hk) hw
  rw [linear_blocks hh,show ∀ x y : Int,x+y-x=y from fun x y => by omega,
    mag_mul_right (Int.natCast_nonneg k),←Int.mul_assoc] at hs
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,
    show ((min a b:Nat):Int)=min (a:Int) (b:Int) by omega]
  exact hs

theorem Prefix.angle (h : Prefix s T N α β a b) (hh : HighwayFrom s t P (m,n))
    (ho : Opposite m n) (ht : T≤t) (hk : t+P*k≤N) :
    β*k*determinant a b n.natAbs m.natAbs ≤ α*min a b := by
  have hq : (linear a b (m,n)).natAbs=determinant a b n.natAbs m.natAbs :=
    Int.ofNat_inj.mp (transverse ho a b)
  rw [←hq]
  exact h.price hh ht hk

theorem Prefix.rotate_price (h : Prefix (rotateState .east s) T N α β a b)
    (hh : HighwayFrom s t P (m,n)) (ho : Opposite m n) (ht : T≤t) (hk : t+P*k≤N) :
    β*k≤α := by
  have hp : HighwayFrom (rotateState .east s) t P (n,-m) := hh.rotate .east
  have h₁ := h.price hp ht hk
  have h₂ : min a b ≤ (linear a b (n,-m)).natAbs := by
    change min a b ≤ ((a:Int)*n+(b:Int)*(-m)).natAbs
    rcases ho with ⟨hm,hn⟩|⟨hm,hn⟩
    · have hx := Int.mul_le_mul_of_nonneg_left (show n≤-1 by omega) (Int.natCast_nonneg a)
      have hy := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg b) (show -m≤0 by omega)
      rw [Int.mul_neg,Int.mul_one] at hx
      omega
    · have hx := Int.mul_le_mul_of_nonneg_left (show 1≤n by omega) (Int.natCast_nonneg a)
      have hy := Int.mul_nonneg (Int.natCast_nonneg b) (show 0≤-m by omega)
      rw [Int.mul_one] at hx
      omega
  have hw := Nat.le_trans (Nat.mul_le_mul_left (β*k) h₂) h₁
  exact Nat.le_of_mul_le_mul_right hw (by have := h.1;have := h.2.1;omega)

/-- Beyond a common horizon *every* feasible normal is in the
same orientation and is arbitrarily close to the same rational ray. -/
def Locks (s : State) (T α β p q : Nat) : Prop :=
  ∀ K : Nat, ∃ N : Nat, ∀ n, N≤n → ∀ a b,
    (Prefix s T n α β a b → K*determinant a b p q<min a b) ∧
    ¬Prefix (rotateState .east s) T n α β a b

theorem Exact.locks (h : Exact s T α β) (hβ : 0<β) (hf : FiniteSupport s.board) :
    ∃ p q : Nat, 0<p ∧ 0<q ∧
      (∃ B, Tube s T p q B (α*min p q/β)) ∧ Locks s T α β p q := by
  have hs := h.prefixes.samples
  obtain ⟨t,P,m,n,_,ho,_,_,hh,_⟩ := effective_tail (hs.cone hβ) hf
  refine ⟨n.natAbs,m.natAbs,by unfold Opposite at ho;omega,by unfold Opposite at ho;omega,
    hs.normal hβ ho hh,?_⟩
  have ht : HighwayFrom s (T+t) P (m,n) := fun j hj => hh j (by omega)
  intro K
  let k := α*K+α+1
  have hk : k≤β*k := Nat.le_mul_of_pos_left _ hβ
  refine ⟨T+t+P*k,fun l hl a b => ⟨?_,?_⟩⟩
  · intro hb
    have ha := hb.angle ht ho (by omega) hl
    let d := determinant a b n.natAbs m.natAbs
    by_cases hc : min a b≤K*d
    · have h₁ := Nat.mul_le_mul_left α hc
      rw [←Nat.mul_assoc] at h₁
      have h₂ : 0<d := by
        by_cases h₀ : d=0
        · rw [h₀,Nat.mul_zero] at hc
          have := hb.1
          have := hb.2.1
          omega
        · omega
      have h₃ := Nat.mul_lt_mul_of_pos_right (show α*K<β*k by unfold k at *;omega) h₂
      change β*k*d≤α*min a b at ha
      omega
    · exact Nat.lt_of_not_ge hc
  · intro h'
    have := h'.rotate_price ht ho (by omega) hl
    unfold k at *
    omega

theorem moving_locks (h : Moving s T α β) (hβ : 0<β) (hf : FiniteSupport s.board) :
    ∃ p q : Nat, 0<p ∧ 0<q ∧ (Locks s T α β p q ∨ Locks (rotateState .east s) T α β p q) := by
  rcases (moving_iff hβ hf).mp h with hp|hp
  · obtain ⟨p,q,ha,hb,_,hl⟩ := hp.locks hβ hf
    exact ⟨p,q,ha,hb,.inl hl⟩
  · obtain ⟨p,q,ha,hb,_,hl⟩ := hp.locks hβ (finiteSupport_rotate hf .east)
    exact ⟨p,q,ha,hb,.inr hl⟩

#print axioms Footprint.check_any
#print axioms zero_impossible
#print axioms moving_iff
#print axioms Prefix.angle
#print axioms Exact.locks
#print axioms moving_locks
end Chord
end LangtonsAnt.Oblique

namespace LangtonsAnt.Oblique.Chord

theorem witness104 : Footprint.check highwaySeed 0 104 (-2,-2)=true :=
  (Footprint.check_iff (by decide : 0<104)).mpr highwaySeed_highway

example : test 0 1 (0,0) (2,-1) (6,-3) = true := by decide +kernel
example : test 0 1 (0,0) (2,-1) (6,-4) = false := by decide +kernel
example : anyTest 0 1 (0,0) (2,1) (6,3) = true := by decide +kernel

#eval solve finiteBlank 0 0 1 (by decide)
#eval solve finiteBlank 0 1 1 (by decide)
#eval Footprint.check highwaySeed 0 104 (-2,-2)
#eval Footprint.check highwaySeed 0 104 (2,-2)
#eval verify highwaySeed 0 10 1 (.accepts 0 104)
#eval verify highwaySeed 0 9 1 (.accepts 0 104)

#print axioms witness104
end LangtonsAnt.Oblique.Chord
