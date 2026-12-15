import ChordReady

/-!
# A single triangle for every width threshold

Take a low phase, a translated high phase, and a second copy of
the low phase twice as far along the orbit. Projecting the high
phase against each of the other two points penalises a normal
error with either sign. The same three sites suffice at every
rational threshold, with no integrality-gap limit.
-/
namespace LangtonsAnt.Oblique.Chord.Tripod

variable {a b p q α β x y k : Int}

private theorem narrow (ha : 0<a) (hp : 0<p) (hβ : 0≤β) (hy : mag y≤k)
    (h : β*(a*x+b*y + k*mag (a*q-b*p)) ≤ α*a) :
    β*(p*x+q*y) ≤ α*p := by
  let d := a*q-b*p
  have hk : 0≤k := Int.le_trans (mag_nonneg _) hy
  have he : a*(p*x+q*y) = p*(a*x+b*y)+d*y := by
    unfold d
    rw [Int.mul_add,Int.mul_add,Int.sub_mul,Int.mul_left_comm a p x,
      Int.mul_assoc a q y,Int.mul_assoc b p y,Int.mul_left_comm p b y]
    omega
  have hb : d*y ≤ p*(k*mag d) := by
    have hw := Int.mul_le_mul_of_nonneg_right hy (mag_nonneg d)
    have hi := Int.mul_le_mul_of_nonneg_right (show 1≤p by omega)
      (Int.mul_nonneg hk (mag_nonneg d))
    rw [Int.one_mul] at hi
    have hm := mag_ge (d*y)
    rw [mag_mul,Int.mul_comm (mag d)] at hm
    omega
  have hx : a*(p*x+q*y) ≤ p*(a*x+b*y+k*mag d) := by
    rw [he,Int.mul_add p (a*x+b*y)]
    omega
  have h₁ := Int.mul_le_mul_of_nonneg_left hx hβ
  have h₂ := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hp)
  rw [Int.mul_left_comm β a,Int.mul_left_comm β p] at h₁
  rw [Int.mul_left_comm p α,Int.mul_comm p a,Int.mul_left_comm α a] at h₂
  exact Int.le_of_mul_le_mul_left (Int.le_trans h₁ h₂) ha

private theorem centered (ha : 0<a) (hb : 0<b) (hp : 0<p) (hq : 0<q)
    (hα : 0≤α) (hβ : 0≤β) (hx : mag x≤k) (hy : mag y≤k)
    (h : β*(a*x+b*y+k*mag (a*q-b*p)) ≤ α*min a b) :
    β*(p*x+q*y) ≤ α*min p q := by
  have h₁ := Int.le_trans h (Int.mul_le_mul_of_nonneg_left (Int.min_le_left a b) hα)
  have h₂ := Int.le_trans h (Int.mul_le_mul_of_nonneg_left (Int.min_le_right a b) hα)
  have hw₁ := narrow ha hp hβ hy h₁
  rw [Int.add_comm (a*x),←mag_neg,Int.neg_sub] at h₂
  have hw₂ := narrow hb hq hβ hx h₂
  rw [Int.add_comm (q*y)] at hw₂
  rcases Int.le_total p q with he|he
  · rw [Int.min_eq_left he];exact hw₁
  · rw [Int.min_eq_right he];exact hw₂

private theorem cross {m n : Int} {k α β : Nat} {u v : Point}
    (ho : Opposite m n) (hx : mag (v.1-u.1)≤k) (hy : mag (v.2-u.2)≤k)
    (h : Fit α β u (Footprint.ray (m,n) v k) (Footprint.ray (m,n) u (k+k))) :
    (β:Int)*(linear n.natAbs m.natAbs v-linear n.natAbs m.natAbs u)
      ≤ ((α*min n.natAbs m.natAbs : Nat):Int) := by
  obtain ⟨a,b,W,B,ha,hb,hw,hu,hv,hz⟩ := h
  have h₁ := diff_bound hu hv hw
  have h₂ := diff_bound hz hv hw
  have ray (x : Point) (i : Nat) :
      linear a b (Footprint.ray (m,n) x i)=linear a b x+i*linear a b (m,n) := by
    simp only [linear,Footprint.ray,Int.mul_add,Int.mul_left_comm (a:Int) (i:Int),
      Int.mul_left_comm (b:Int) (i:Int)]
    omega
  rw [ray] at h₁
  rw [ray,ray,Int.natCast_add,Int.add_mul] at h₂
  let r := linear a b v - linear a b u
  let d := linear a b (m,n)
  have hc : (β:Int)*(r+k*mag d) ≤ α*min (a:Int) (b:Int) := by
    by_cases hd : 0≤d
    · have e := mag_ge (linear a b v + k*d - linear a b u)
      apply Int.le_trans _ h₁
      apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg β)
      rw [mag_of_nonneg hd]
      unfold r d at *
      omega
    · have e := mag_ge (linear a b v+k*d - (linear a b u+(k*d+k*d)))
      apply Int.le_trans _ h₂
      apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg β)
      rw [←mag_neg d,mag_of_nonneg (show 0≤-d by omega),Int.mul_neg]
      unfold r d at *
      omega
  unfold r d at hc
  rw [diff_linear,transverse ho] at hc
  rw [diff_linear,Int.natCast_mul,
    show ((min n.natAbs m.natAbs:Nat):Int)=min (n.natAbs:Int) (m.natAbs:Int) by omega]
  exact centered (by omega) (by omega) (by unfold Opposite at ho;omega)
    (by unfold Opposite at ho;omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _) hx hy hc

private theorem aligned {m n : Int} {k α β : Nat} {u v : Point}
    (hβ : 0<β) (ho : Opposite m n)
    (h : Fit α β (rotatePoint .east u) (rotatePoint .east (Footprint.ray (m,n) v k))
      (rotatePoint .east (Footprint.ray (m,n) u (k+k)))) :
    (k:Int)*((n.natAbs:Int)+m.natAbs) ≤ (α/β:Nat) := by
  have hw := h.both hβ
  simp only [Footprint.ray,rotatePoint,Int.natCast_add,Int.add_mul] at hw
  have hk := Int.natCast_nonneg k
  rcases ho with ⟨hm,hn⟩|⟨hm,hn⟩
  · have hm' := Int.mul_nonneg hk (Int.le_of_lt hm)
    have hn' := Int.mul_nonpos_of_nonneg_of_nonpos hk (Int.le_of_lt hn)
    rw [show (n.natAbs:Int) = -n by omega,show (m.natAbs:Int) = m by omega,Int.mul_add,Int.mul_neg]
    have hi := hw.2 (by omega) (by omega)
    omega
  · have hm' := Int.mul_nonpos_of_nonneg_of_nonpos hk (Int.le_of_lt hm)
    have hn' := Int.mul_nonneg hk (Int.le_of_lt hn)
    rw [show (n.natAbs:Int) = n by omega,show (m.natAbs:Int) = -m by omega,Int.mul_add,Int.mul_neg]
    have hi := hw.1 (by omega) (by omega)
    omega

theorem lower {m n : Int} {k α β : Nat} {u v : Point}
    (hβ : 0<β) (ho : Opposite m n) (hx : mag (v.1-u.1)≤k) (hy : mag (v.2-u.2)≤k)
    (h : Either α β u (Footprint.ray (m,n) v k) (Footprint.ray (m,n) u (k+k))) :
    (β:Int)*(linear n.natAbs m.natAbs v-linear n.natAbs m.natAbs u)
      ≤ ((α*min n.natAbs m.natAbs : Nat):Int) := by
  rcases h with h|h
  · exact cross ho hx hy h
  have hc := aligned hβ ho h
  have hw := (diff_iff hβ).mpr hc
  have hx' := Int.mul_le_mul_of_nonneg_right (Int.le_trans (mag_ge _) hx)
    (Int.natCast_nonneg n.natAbs)
  have hy' := Int.mul_le_mul_of_nonneg_right (Int.le_trans (mag_ge _) hy)
    (Int.natCast_nonneg m.natAbs)
  have hd : linear n.natAbs m.natAbs v-linear n.natAbs m.natAbs u
      ≤ (k:Int)*((n.natAbs:Int)+m.natAbs) := by
    rw [diff_linear,Int.mul_comm (n.natAbs:Int),Int.mul_comm (m.natAbs:Int),Int.mul_add]
    omega
  have hs := Nat.le_mul_of_pos_right α
    (show 0<min n.natAbs m.natAbs by unfold Opposite at ho;omega)
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg _))
    (Int.le_trans hw (Int.ofNat_le.mpr hs))

def Near (u v : Point) (r : Nat) : Prop :=
  mag (v.1-u.1)≤r ∧ mag (v.2-u.2)≤r

private theorem short (p : Point) (d : Direction) : Near p (move p d) 1 := by
  cases d <;> simp only [Near,move,mag] <;> omega

private theorem pair (p : Point) (d : Direction) (c : Bool) :
    Near p (move (move p d) (turn c d)) 1 := by
  cases d <;> cases c <;> simp [Near,move,turn,Direction.right,Direction.left,mag] <;> omega

private theorem two (s : State) (i : Nat) :
    Near (run s i).pos (run s (i+2)).pos 1 :=
  pair _ (turn ((run s i).board (run s i).pos) (run s i).dir)
    ((run s (i+1)).board (run s (i+1)).pos)

private theorem stroll (s : State) (i : Nat) :
    ∀ k : Nat, Near (run s i).pos (run s (i+k)).pos ((k+1)/2)
  | 0 => by simp [Near,mag]
  | 1 => short _ (turn ((run s i).board (run s i).pos) (run s i).dir)
  | k+2 => by
    have h₁ := stroll s i k
    have h₂ := two s (i+k)
    rw [←Nat.add_assoc]
    unfold Near mag at *
    omega

theorem close {T P i j : Nat} (s : State) (hi : T≤i) (hj : T≤j) (hi' : i<T+P)
    (hj' : j<T+P) : Near (run s i).pos (run s j).pos (P/2) := by
  by_cases h : i≤j
  · have h₁ := stroll s i (j-i)
    rw [show i+(j-i)=j by omega] at h₁
    unfold Near at *;omega
  · have h₁ := stroll s j (i-j)
    rw [show j+(i-j)=i by omega] at h₁
    unfold Near mag at *;omega

variable {s : State} {t T P i j : Nat} {m n : Int}

private theorem extremes (hp : 0<P) (hh : HighwayFrom s T P (m,n)) (ho : Opposite m n) :
    ∃ i j, T≤i ∧ i<T+P ∧ T≤j ∧ j<T+P ∧ ∀ k, T≤k →
      linear n.natAbs m.natAbs (run s i).pos ≤ linear n.natAbs m.natAbs (run s k).pos ∧
      linear n.natAbs m.natAbs (run s k).pos ≤ linear n.natAbs m.natAbs (run s j).pos := by
  let f := fun l => linear n.natAbs m.natAbs (run s l).pos
  let ys := (List.range P).map (fun j => f (T+j))
  have hm (x : Int) : x∈ys ↔ ∃ j, j<P ∧ f (T+j)=x := by
    simp only [ys,List.mem_map,List.mem_range]
  have hn : ys≠[] := by
    intro h
    have he := (hm _).mpr ⟨0,hp,rfl⟩
    rw [h] at he
    contradiction
  obtain ⟨i,hi,he⟩ := (hm _).mp (List.min_mem hn)
  obtain ⟨j,hj,hz⟩ := (hm _).mp (List.max_mem hn)
  refine ⟨T+i,T+j,by omega,by omega,by omega,by omega,?_⟩
  intro k hk
  obtain ⟨l,rfl⟩ := Nat.le.dest hk
  have hh' : HighwayFrom s (T+l%P) P (m,n) := fun r hr => hh r (by omega)
  have hv := linear_blocks hh' n.natAbs m.natAbs (l/P)
  rw [ho.normal,Int.mul_zero,Int.add_zero,Nat.add_assoc,Nat.mod_add_div] at hv
  have ha := (hm _).mpr ⟨l%P,Nat.mod_lt l hp,rfl⟩
  change f (T+i) ≤ f (T+l) ∧ f (T+l) ≤ f (T+j)
  rw [he,hz,show f (T+l)=f (T+l%P) from hv]
  exact ⟨List.min_le_of_mem ha,List.le_max_of_mem ha⟩

def middle (P j : Nat) := j+P*(P/2)
def last (P i : Nat) := i+P*(P/2+P/2)

def Pass (s : State) (P i j α β : Nat) : Prop :=
  Either α β (run s i).pos (run s (middle P j)).pos (run s (last P i)).pos

private theorem directed (hp : 0<P) (hh : HighwayFrom s T P (m,n)) (ho : Opposite m n) :
    ∃ i j, T≤i ∧ i<T+P ∧ T≤j ∧ j<T+P ∧ ∀ (α β : Nat), 0<β →
      Pass s P i j α β → Exact s T α β := by
  obtain ⟨i,j,hi,hi',hj,hj',hr⟩ := extremes hp hh ho
  have ha : HighwayFrom s i P (m,n) := fun l hl => hh l (by omega)
  have hb : HighwayFrom s j P (m,n) := fun l hl => hh l (by omega)
  have hw := close s hi hj hi' hj'
  refine ⟨i,j,hi,hi',hj,hj',?_⟩
  intro α β hβ h
  unfold Pass middle last at h
  rw [blocks_pos ha,blocks_pos hb] at h
  have hc := lower (m:=m) (n:=n) hβ ho hw.1 hw.2 h
  have he := (diff_iff hβ).mp hc
  refine ⟨n.natAbs,m.natAbs,_,linear n.natAbs m.natAbs (run s i).pos,
    by unfold Opposite at ho;omega,by unfold Opposite at ho;omega,Nat.mul_div_le _ _,?_⟩
  intro k hk
  obtain ⟨h₁,h₂⟩ := hr k hk
  omega

theorem Pass.rotate {α β : Nat} (h : Pass s P i j α β) :
    Pass (rotateState .east s) P i j α β := by
  unfold Pass
  rw [rotate_run,rotate_run,rotate_run]
  rcases h with h|h
  · exact .inr h.flip
  · exact .inl h

def Universal (s : State) (T P i j : Nat) : Prop :=
  T≤i ∧ i<T+P ∧ T≤j ∧ j<T+P ∧ ∀ α β : Nat, 0<β →
    (Strip s T α β ↔ anyTest α β (run s i).pos
      (run s (middle P j)).pos (run s (last P i)).pos=true)

private theorem make (hi : T≤i) (hi' : i<T+P) (hj : T≤j) (hj' : j<T+P)
    (h : ∀ α β : Nat, 0<β → Pass s P i j α β → Strip s T α β) :
    Universal s T P i j := by
  refine ⟨hi,hi',hj,hj',?_⟩
  intro α β hβ
  rw [any_iff hβ]
  refine ⟨?_,h α β hβ⟩
  have hm : T≤middle P j := by unfold middle;omega
  have hl : T≤last P i := by unfold last;omega
  rintro (g|g)
  · exact .inl (g.prefixes.samples _ _ _ hi hm hl)
  · have he := g.prefixes.samples _ _ _ hi hm hl
    rw [rotate_run,rotate_run,rotate_run] at he
    exact .inr he

/-- The *same* three times work for every price, both coefficient
orders, and both orientations at once. No finite-support hypothesis. -/
theorem universal (hp : 0<P) (hh : HighwayFrom s t P (m,n))
    (hm : m≠0) (hn : n≠0) (ht : t≤T) : ∃ i j, Universal s T P i j := by
  have hh' : HighwayFrom s T P (m,n) := fun k hk => hh k (by omega)
  by_cases ho : Opposite m n
  · obtain ⟨i,j,hi,hi',hj,hj',h⟩ := directed hp hh' ho
    exact ⟨i,j,make hi hi' hj hj' (fun _ _ hβ hw => .inl (h _ _ hβ hw))⟩
  · have hr : HighwayFrom (rotateState .east s) T P (n,-m) := hh'.rotate .east
    have hg : Opposite n (-m) := by unfold Opposite at *;omega
    obtain ⟨i,j,hi,hi',hj,hj',h⟩ := directed hp hr hg
    exact ⟨i,j,make hi hi' hj hj' (fun _ _ hβ hw => .inr (h _ _ hβ hw.rotate))⟩

theorem Universal.horizon (h : Universal s T P i j) :
    T≤i ∧ i<T+P+P*P ∧ T≤middle P j ∧ middle P j<T+P+P*P ∧
    T≤last P i ∧ last P i<T+P+P*P := by
  obtain ⟨_,_,_,_,_⟩ := h
  have h₁ := Nat.mul_le_mul_left P (show P/2≤P by omega)
  have h₂ := Nat.mul_le_mul_left P (show P/2+P/2≤P by omega)
  unfold middle last
  omega

def Uniform (s : State) : Prop :=
  ∃ t P, ∀ T, t≤T → ∃ i j, Universal s T P i j

theorem Uniform.of_translation (h : NonAxialTail s) : Uniform s := by
  obtain ⟨t,P,m,n,hp,hm,hn,hh⟩ := h
  exact ⟨t,P,fun _ ht => universal hp hh hm hn ht⟩

theorem Universal.bounded (h : Universal s T P i j) : ∃ α, Strip s T α 1 := by
  let a := (run s i).pos
  let b := (run s (middle P j)).pos
  let c := (run s (last P i)).pos
  let lo := min (linear 1 1 a) (min (linear 1 1 b) (linear 1 1 c))
  let hi := max (linear 1 1 a) (max (linear 1 1 b) (linear 1 1 c))
  let w := (hi-lo).toNat
  refine ⟨w,(h.2.2.2.2 w 1 (by decide)).mpr ((any_iff (by decide)).mpr (.inl ?_))⟩
  refine ⟨1,1,w,lo,by decide,by decide,by simp,?_⟩
  change Inside 1 1 w lo a ∧ Inside 1 1 w lo b ∧ Inside 1 1 w lo c
  unfold Inside w lo hi
  omega

theorem uniform_iff (hf : FiniteSupport s.board) : Uniform s ↔ NonAxialTail s := by
  refine ⟨?_,Uniform.of_translation⟩
  rintro ⟨t,P,h⟩
  obtain ⟨i,j,hu⟩ := h t (Nat.le_refl _)
  obtain ⟨_,h₀|h₀⟩ := hu.bounded
  · exact (nonaxial_iff hf).mpr (.inl ⟨t,_,h₀.prefixes.samples.cone (by decide)⟩)
  · exact (nonaxial_iff hf).mpr (.inr ⟨t,_,h₀.prefixes.samples.cone (by decide)⟩)


private theorem pullback {α β : Nat} (hp : 0<P) (hh : HighwayFrom s t P (m,n))
    (h : Exact s T α β) : Exact s t α β := by
  obtain ⟨a,b,W,B,ha,hb,hw,hB⟩ := h
  have hz := hB.tangent hh
  refine ⟨a,b,W,B,ha,hb,hw,?_⟩
  intro i hi
  have hr : HighwayFrom s i P (m,n) := fun j hj => hh j (by omega)
  have hk := Nat.le_mul_of_pos_left T hp
  have he := hB (i+P*T) (by omega)
  rw [linear_blocks hr,hz,Int.mul_zero,Int.add_zero] at he
  exact he

theorem eventual {α β : Nat} (hp : 0<P) (hh : HighwayFrom s t P (m,n)) :
    (∃ T, Strip s T α β) ↔ Strip s t α β := by
  constructor
  · rintro ⟨T,h|h⟩
    · exact .inl (pullback hp hh h)
    · exact .inr (pullback hp (hh.rotate .east) h)
  · exact fun h => ⟨t,h⟩

theorem all_thresholds (hp : 0<P) (hh : HighwayFrom s t P (m,n)) (hm : m≠0) (hn : n≠0) :
    ∃ i j, Universal s t P i j ∧ ∀ α β : Nat, 0<β →
      ((∃ T, Strip s T α β) ↔ anyTest α β (run s i).pos
        (run s (middle P j)).pos (run s (last P i)).pos=true) := by
  obtain ⟨i,j,h⟩ := universal hp hh hm hn (Nat.le_refl _)
  exact ⟨i,j,h,fun α β hβ => (eventual hp hh).trans (h.2.2.2.2 α β hβ)⟩

/-- Fitting one finite prefix of this length already fits the whole tail. -/
theorem window {α β : Nat} (hp : 0<P) (hh : HighwayFrom s t P (m,n))
    (hm : m≠0) (hn : n≠0) (hβ : 0<β) (ht : t≤T) :
    Strip s T α β ↔ ∃ a b, Prefix s T (T+P+P*P-1) α β a b ∨
      Prefix (rotateState .east s) T (T+P+P*P-1) α β a b := by
  constructor
  · rintro (h|h)
    · obtain ⟨a,b,W,B,ha,hb,hw,hbnd⟩ := h.prefixes (T+P+P*P-1)
      exact ⟨a,b,.inl ⟨ha,hb,W,B,hw,hbnd⟩⟩
    · obtain ⟨a,b,W,B,ha,hb,hw,hbnd⟩ := h.prefixes (T+P+P*P-1)
      exact ⟨a,b,.inr ⟨ha,hb,W,B,hw,hbnd⟩⟩
  · obtain ⟨i,j,hu⟩ := universal hp hh hm hn ht
    obtain ⟨hi,hi',hj,hj',hk,hk'⟩ := hu.horizon
    rw [hu.2.2.2.2 α β hβ,any_iff hβ]
    rintro ⟨a,b,⟨ha,hb,W,B,hw,hc⟩|⟨ha,hb,W,B,hw,hc⟩⟩
    · exact .inl ⟨a,b,W,B,ha,hb,hw,hc _ hi (by omega),hc _ hj (by omega),hc _ hk (by omega)⟩
    · have he : Fit α β (run (rotateState .east s) i).pos
          (run (rotateState .east s) (middle P j)).pos
          (run (rotateState .east s) (last P i)).pos :=
        ⟨a,b,W,B,ha,hb,hw,hc _ hi (by omega),hc _ hj (by omega),hc _ hk (by omega)⟩
      rw [rotate_run,rotate_run,rotate_run] at he
      exact .inr he

#print axioms eventual
#print axioms all_thresholds
#print axioms window
#print axioms lower
#print axioms close
#print axioms universal
#print axioms Universal.horizon
#print axioms Universal.bounded
#print axioms uniform_iff
end LangtonsAnt.Oblique.Chord.Tripod
