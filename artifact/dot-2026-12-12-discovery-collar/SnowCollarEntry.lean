import SnowCollarIndex

/-!
# Winding as seen from a concave entrance

Delete the first and last edges from the crossing sum.  The
remaining arc avoids both the knot and its entering predecessor,
so it permits an exact change of viewpoint.  The four endpoint
edges and the difference of direction labels then contribute
exactly −4 turns together.  All intervals count departures only.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Collar
variable {c : Path} {n : Nat}

theorem shifted (h : c.Loop n) : (c.suffix 1).Simple (n+2) := by
  intro i j hi hj
  change c.p (1+i)≠c.p (1+j)
  by_cases he : 1+j=n+2
  · rw [he,h.closes]
    exact (h.simple 0 (1+i) (by omega) (by omega)).symm
  exact h.simple _ _ (by omega) (by omega)

theorem slide (h : c.Loop n) (hn : 0<n) :
    total n (fun i => c.B i (n+1)) + c.A n (n+1) + c.B n (n+2) =
      c.B 0 (n+1) + c.A 1 (n+1) + total n (fun i => c.B (i+1) (n+2)) := by
  cases n with
  | zero => omega
  | succ k =>
    have a (i j : Nat) : (c.suffix 1).A i j=c.A (i+1) (j+1) := by
      simp only [Path.A,Path.chord,Path.suffix,Nat.add_comm 1]
    have b (i j : Nat) : (c.suffix 1).B i j=c.B (i+1) (j+1) := by
      simp only [Path.B,Path.chord,Path.suffix,Nat.add_comm 1]
    have ht := (c.suffix 1).strip (m:=k) (j:=k+1) (shifted h) (by omega) (by omega)
    simp only [a,b] at ht
    rw [total_head,total]
    simp only [Nat.zero_add,show k+1+2=k+1+1+1 by rfl] at ht ⊢
    omega

theorem join (n : Nat) (a b : Nat → Int) :
    total n (fun i => a i+b i)=total n a+total n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total,ih]
    omega

theorem middle (h : c.Loop n) :
    index c (c.p 0) 1 n=total n (fun i => c.A 0 (i+1))+
      total n (fun i => c.B (i+1) (n+2)) := by
  rw [←join]
  simp only [index,edge,Path.A,Path.B,Path.chord,h.closes]

theorem arc (h : c.Loop n) (hn : 0<n) :
    c.turns (n+2)=weight (c.b 0) + label (c.d (n+1))-label (c.d 0)+
      4*(index c (c.p 0) 1 n+c.B 0 (n+1)+c.A 1 (n+1)) := by
  have hh := c.lift h.simple
  have ha := c.angle n
  have ht := slide h hn
  have he := middle h
  have hc : c.turns (n+2)=weight (c.b 0)+total n (fun i => weight (c.b (i+1)))+
      weight (c.b (n+1)) := by
    unfold Path.turns
    rw [total,total_head]
  omega

theorem sides (c : Path) (q : Point) (n : Nat) :
    index c q 0 (n+2) = index c q 1 n +
      edge q (c.p 0) (c.d 0) + edge q (c.p (n+1)) (c.d (n+1)) := by
  unfold index
  rw [total,total_head]
  simp only [Nat.add_zero]
  omega

#print axioms slide
#print axioms arc
end LangtonsAnt.Oblique.Clock.Snow.Winding.Collar

/-!
# Exact corner correction and confinement

A positive loop arriving through a concave corner encloses the
start of the simple prefix, in the sense of the doubled index.
For a knot at time zero we only use the path length.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Collar
variable {s c : Path} {i n : Nat}

theorem adjust (r : Point) (g : Direction) {z y a : Point} {d e : Direction}
    (hz : z=move r g) (hd : d=turn false g) (he : e=neg g)
    (hy : y=move z d) (ha : a=move z g) :
    weight true + label e - label d + 4*(cross (gap z a) (neg d)+
      cross (gap y a) e + edge a r g - edge y r g - edge r z d - edge r a e) = -4 := by
  subst y a z d e
  have h0 : gap r r=(0,0) := (gap_zero _ _).mpr rfl
  simp only [edge,gap_left,gap_right,h0]
  cases g <;> rfl

theorem entrance (h : c.Loop n) (hn : 0<n) {r : Point} {g : Direction}
    (h₀ : c.b 0=true) (hz : c.p 0=move r g) (hd : c.d 0=turn false g)
    (hr : ∀ k, k≤n+2 → r≠c.p k) :
    c.turns (n+2)=4*index c r 0 (n+2)-4 := by
  have hj := h.turns
  rw [h₀,hd] at hj
  have he : c.d (n+1)=neg g := by
    cases g <;> cases ht : c.d (n+1) <;>
      simp [turn,Direction.right,Direction.left,neg,ht] at hj ⊢
  have ha : c.p (n+1)=move (c.p 0) g := by
    have hx : move (c.p (n+1)) (neg g)=c.p 0 := by rw [←he,←c.walk,h.closes]
    rw [←hx]
    cases g <;> simp [neg,move] <;> omega
  have hc := adjust r g hz hd he (c.walk 0) ha
  rw [Nat.zero_add] at hc
  have hp := transport c r g 1 n fun k hk =>
    ⟨hr _ (by omega),by rw [←hz];exact h.simple 0 _ (by omega) (by omega)⟩
  rw [←hz] at hp
  have ht := arc h hn
  rw [h₀] at ht
  unfold Path.A Path.B Path.chord at ht
  have hs := sides c r n
  omega

theorem inner (h : s.Knot (i+1) n)
    (ht : h.ring.turns (n+2)=4)
    (hb : s.b (i+1)=false) (he : h.fix (s.b (i+1+(n+2)))=true) :
    index h.ring (s.p 0) 0 (n+2)=2 := by
  have hd : h.ring.d 0=turn false (s.d i) := by
    change s.d (i+1)=_
    rw [s.bend,hb]
  have hh := entrance h.closure h.wide he (s.walk i) hd
    (fun k hk => avoid h i k (by omega) hk)
  rw [along h i (by omega)]
  omega

theorem box (h : s.Knot i n)
    (ht : h.ring.turns (n+2)=4)
    (hb : 0<i → s.b i=false ∧ h.fix (s.b (i+(n+2)))=true)
    (k : Nat) (hk : k≤n+2) :
    Near (s.p 0) (s.p (i+k)) (n+2) := by
  cases i with
  | zero =>
    rw [Nat.zero_add]
    exact close s (by omega) hk
  | succ i =>
    have hh := hb (by omega)
    exact trapped h.closure (q:=s.p 0) (by rw [inner h ht hh.1 hh.2];decide) k hk

#print axioms adjust
#print axioms entrance
#print axioms inner
#print axioms box
end LangtonsAnt.Oblique.Clock.Snow.Winding.Collar
