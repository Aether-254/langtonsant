import SnowSquare

/-!
# Comparing two supporting slopes

A product-order proof works even when the determinant is not one.
We track equality for each endpoint as well.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Square

variable {a b x y n t V m p q r s : Nat}

private theorem cancel (hb : 0<b) : b*x=b*y ↔ x=y := by
  exact ⟨Nat.eq_of_mul_eq_mul_left hb,fun he => congrArg (b*·) he⟩

private theorem cross (hn : t≤n) (hx : x≤y) :
    x*n+y*t≤y*n+x*t ∧ (x*n+y*t=y*n+x*t ↔ t=n ∨ x=y) := by
  have h := Nat.mul_le_mul_right (n-t) hx
  rw [Nat.mul_sub,Nat.mul_sub] at h
  have ha := Nat.mul_le_mul_left x hn
  have hb := Nat.mul_le_mul_left y hn
  constructor
  · omega
  constructor
  · intro he
    by_cases h0 : t=n
    · exact .inl h0
    right
    apply Nat.eq_of_mul_eq_mul_right (show 0<n-t by omega)
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  · rintro (h₁|h₁) <;> subst_vars <;> omega

private theorem tilt (hb : 0<b) (hq : 0<q)
    (hl : b*V+a*t≤a*n+b*m)
    (hh : (t≤n ∧ a*q≤b*p) ∨ (n≤t ∧ b*p≤a*q)) :
    q*V+p*t≤p*n+q*m ∧
    (q*V+p*t=p*n+q*m ↔ b*V+a*t=a*n+b*m ∧ (n=t ∨ a*q=b*p)) := by
  have hc : a*q*n+b*p*t≤b*p*n+a*q*t ∧
      (a*q*n+b*p*t=b*p*n+a*q*t ↔ n=t ∨ a*q=b*p) := by
    rcases hh with ⟨hn,ha⟩|⟨hn,ha⟩
    · have := cross hn ha
      omega
    · have := cross hn ha
      omega
  have h₁ := Nat.mul_le_mul_left q hl
  have h₂ := cancel (x:=b*V+a*t) (y:=a*n+b*m) hq
  have h₃ := cancel (x:=q*V+p*t) (y:=p*n+q*m) hb
  simp only [Nat.mul_add,Nat.mul_left_comm q a,Nat.mul_left_comm q b] at h₁ h₂
  simp only [Nat.mul_add] at h₃
  simp only [Nat.mul_assoc] at hc
  constructor
  · apply Nat.le_of_not_lt
    intro hh'
    have h₄ := Nat.mul_lt_mul_of_pos_left hh' hb
    simp only [Nat.mul_add] at h₄
    omega
  omega

theorem sandwich (hb : 0<b) (hs : 0<s) (hq : 0<q)
    (hp : a*q≤b*p) (hr : s*p≤r*q)
    (hl : b*V+a*t≤a*n+b*m) (hu : s*V+r*t≤r*n+s*m) :
    q*V+p*t≤p*n+q*m ∧
    (q*V+p*t=p*n+q*m ↔
      n=t ∧ V=m ∨ (a*q=b*p ∧ b*V+a*t=a*n+b*m) ∨
      (s*p=r*q ∧ s*V+r*t=r*n+s*m)) := by
  have go : q*V+p*t≤p*n+q*m ∧
      (q*V+p*t=p*n+q*m → n=t ∧ V=m ∨ (a*q=b*p ∧ b*V+a*t=a*n+b*m) ∨
        (s*p=r*q ∧ s*V+r*t=r*n+s*m)) := by
    rcases Nat.le_total t n with hn|hn
    · have h := tilt hb hq hl (.inl ⟨hn,hp⟩)
      refine ⟨h.1,fun he => ?_⟩
      obtain ⟨he',ht|ha⟩ := h.2.mp he
      · subst n
        exact .inl ⟨rfl,Nat.eq_of_mul_eq_mul_left hq (by omega)⟩
      exact .inr (.inl ⟨ha,he'⟩)
    · have h := tilt hs hq hu (.inr ⟨hn,hr⟩)
      refine ⟨h.1,fun he => ?_⟩
      obtain ⟨he',ht|ha⟩ := h.2.mp he
      · subst n
        exact .inl ⟨rfl,Nat.eq_of_mul_eq_mul_left hq (by omega)⟩
      exact .inr (.inr ⟨ha.symm,he'⟩)
  refine ⟨go.1,go.2,?_⟩
  rintro (⟨rfl,rfl⟩|⟨hx,he⟩|⟨hx,he⟩)
  · omega
  · exact (tilt (p:=p) hb hq hl (by omega)).2.mpr ⟨he,.inr hx⟩
  · exact (tilt (p:=p) hs hq hu (by omega)).2.mpr ⟨he,.inr hx.symm⟩

#print axioms sandwich
end LangtonsAnt.Oblique.Clock.Snow.Square
