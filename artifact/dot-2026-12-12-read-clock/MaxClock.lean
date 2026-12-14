import SixteenClock

/-!
# Sharp moduli for linear endpoint clocks

`Additive` requires a one-turn identity for a site cost, with arbitrary
weights on flips and an arbitrary pose potential. Coefficients may be
tailored to either conserved axis class. The two sharpness claims do
not concern nonlinear decoders.
-/
namespace LangtonsAnt.ReadClock

def Additive (m a : Int) (C W : Point → Int) (P : Point → Direction → Int) : Prop :=
  ∀ (q : Point) (d : Direction), (weight q + if d.horizontal then 1 else 0) % 2 = a % 2 →
    ∀ b, (C q + -P (move q (turn b d)) (turn b d) - -P q d - turnSign b * W q) % m = 0

def unitAt (p q : Point) : Int := if q=p then 1 else 0

def face (a : Int) (q : Point) : Int := if weight q % 2 = a % 2 then -1 else 1

private theorem face_eq {a : Int} {q : Point} {d : Direction}
    (h : (weight q + if d.horizontal then 1 else 0) % 2 = a % 2) :
    face a q = if d.horizontal then 1 else -1 := by
  unfold face
  cases hd : d.horizontal <;> simp [hd] at h ⊢ <;> omega

theorem attainable (a : Int) :
    Additive 16 a (fun _ => 1) (fun q => ink q (face a q)) pose := by
  intro q d h b
  dsimp only
  rw [face_eq h]
  exact tick_sixteen q d b

theorem attainable_local (a : Int) (p : Point) :
    Additive 4 a (unitAt p)
      (fun q => if q=p then face a q else if Rays p q then 2 else 0)
      (fun q d => -(2*inlet p q d)) := by
  intro q d h b
  dsimp only
  rw [face_eq h,Int.neg_neg,Int.neg_neg]
  exact tick_local p q d b

private def opposite : Direction → Direction
  | .north => .south
  | .east => .west
  | .south => .north
  | .west => .east

private theorem transport {m a b : Int} (h : m ∣ a) (e : a = b) : m ∣ b := e ▸ h

theorem coefficient_order {m a : Int} {C W : Point → Int} {P : Point → Direction → Int}
    (h : Additive m a C W P) (q : Point) (d : Direction)
    (hd : (weight q + if d.horizontal then 1 else 0) % 2 = a % 2) :
    m ∣ 4 * W q := by
  have he : (weight q + if (opposite d).horizontal then 1 else 0) % 2 = a % 2 := by
    cases d <;> exact hd
  have pair (dir : Direction)
      (hx : (weight q + if dir.horizontal then 1 else 0) % 2 = a % 2) :=
    Int.dvd_sub (Int.dvd_of_emod_eq_zero (h q dir hx true))
      (Int.dvd_of_emod_eq_zero (h q dir hx false))
  apply transport (Int.dvd_add (pair d hd) (pair (opposite d) he))
  cases d <;> simp [opposite,turnSign,turn,Direction.left,Direction.right] <;> omega

/-- Four white turns around a square cancel the pose potential.
Multiplying by four cancels all four site coefficients. -/
theorem square_order {m a : Int} {C W : Point → Int} {P : Point → Direction → Int}
    (h : Additive m a C W P) (p : Point) (hp : (weight p + 1) % 2 = a % 2) :
    m ∣ 4 * (C p + C (move p .south) + C (move (move p .south) .west) +
      C (move p .west)) := by
  let q := move p .south
  let r := move q .west
  let z := move p .west
  have hq : (weight q + if Direction.south.horizontal then 1 else 0) % 2 = a % 2 := by
    simp [q,move,weight,Direction.horizontal] at hp ⊢
    omega
  have hr : (weight r + if Direction.west.horizontal then 1 else 0) % 2 = a % 2 := by
    simp [r,q,move,weight,Direction.horizontal] at hp ⊢
    omega
  have hz : (weight z + if Direction.north.horizontal then 1 else 0) % 2 = a % 2 := by
    simp [z,move,weight,Direction.horizontal] at hp ⊢
    omega
  have ha := Int.dvd_add
    (Int.dvd_add (coefficient_order h p .east hp) (coefficient_order h q .south hq))
    (Int.dvd_add (coefficient_order h r .west hr) (coefficient_order h z .north hz))
  have hb := Int.dvd_add
    (Int.dvd_add (Int.dvd_of_emod_eq_zero (h p .east hp false))
      (Int.dvd_of_emod_eq_zero (h q .south hq false)))
    (Int.dvd_add (Int.dvd_of_emod_eq_zero (h r .west hr false))
      (Int.dvd_of_emod_eq_zero (h z .north hz false)))
  have hc : m ∣ C p+C q+C r+C z - W p - W q - W r - W z := by
    apply transport hb
    change (C p + -P q .south - -P p .east - 1*W p +
      (C q + -P r .west - -P q .south - 1*W q) +
      (C r + -P (move r .north) .north - -P r .west - 1*W r +
        (C z + -P (move z .east) .east - -P z .north - 1*W z))) = _
    rw [show move z .east = p by simp [z,move],
      show move r .north = z by simp [z,r,q,move]]
    omega
  have hd := Int.dvd_add hc hc
  change m ∣ 4 * (C p+C q+C r+C z)
  exact transport (Int.dvd_add ha (Int.dvd_add hd hd)) (by omega)

theorem divides_sixteen {m a : Int} {W : Point → Int} {P : Point → Direction → Int}
    (h : Additive m a (fun _ => 1) W P) : m ∣ 16 :=
  square_order h (a-1,0) (by simp [weight])

theorem divides_four {m a : Int} {W : Point → Int} {P : Point → Direction → Int}
    {p : Point} (h : Additive m a (unitAt p) W P) : m ∣ 4 := by
  by_cases hp : (weight p+1)%2 = a%2
  · apply transport (square_order h p hp)
    simp [unitAt,move,Prod.ext_iff] <;> (repeat' first | split | omega)
  · have hq : (weight (p.1,p.2+1)+1)%2 = a%2 := by
      unfold weight at hp ⊢
      omega
    apply transport (square_order h (p.1,p.2+1) hq)
    simp [unitAt,move,Prod.ext_iff] <;> (repeat' first | split | omega)

theorem sharp (a : Int) :
    (∃ W P, Additive 16 a (fun _ => 1) W P) ∧
    ∀ m W P, Additive m a (fun _ => 1) W P → m ∣ 16 :=
  ⟨⟨_,_,attainable a⟩,fun _ _ _ h => divides_sixteen h⟩

theorem sharp_local (a : Int) (p : Point) :
    (∃ W P, Additive 4 a (unitAt p) W P) ∧
    ∀ m W P, Additive m a (unitAt p) W P → m ∣ 4 :=
  ⟨⟨_,_,attainable_local a p⟩,fun _ _ _ h => divides_four h⟩

end LangtonsAnt.ReadClock
