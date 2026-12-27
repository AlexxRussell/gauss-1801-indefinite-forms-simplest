import Init

namespace GaussTwo

abbrev Mat := Int × Int × Int × Int
abbrev Form := Int × Int × Int

def det (m : Mat) : Int := m.1*m.2.2.2 - m.2.1*m.2.2.1

def mul (m n : Mat) : Mat :=
  let (a,b,c,d) := m
  let (x,y,z,w) := n
  (a*x + b*z, a*y + b*w, c*x + d*z, c*y + d*w)

def inv (m : Mat) : Mat := (m.2.2.2,-m.2.1,-m.2.2.1,m.1)

def act (f : Form) (m : Mat) : Form :=
  let (a,b,c) := f
  let (x,y,z,w) := m
  (a*x*x+2*b*x*z+c*z*z, a*x*y+b*(x*w+y*z)+c*z*w, a*y*y+2*b*y*w+c*w*w)

def ident : Mat := (1,0,0,1)

/-- For D=3 the new middle coefficient b satisfies 2 - |a| ≤ b ≤ 1.
    An incoming step stops precisely when the absolute coefficients stop decreasing. -/
def descent (f : Form) : List Int → Option (Form × Mat)
  | [] => if f.1.natAbs ≤ f.2.2.natAbs then some (f,ident) else none
  | k :: ks =>
    let s : Mat := (0,-1,1,k)
    let g := act f s
    if g.2.1 ≤ 1 ∧ 2 ≤ g.2.1 + (g.1.natAbs : Int) ∧
        (ks.isEmpty = true ∨ g.2.2.natAbs < g.1.natAbs) then
      (descent g ks).map (fun t => (t.1,mul s t.2))
    else none

/-- Both starting forms have middle coefficient outside the reduced range. -/
def trace (f : Form) (ks : List Int) : Option (Form × Mat) :=
  if f.2.1*f.2.1-f.1*f.2.2 = 3 ∧ f.2.1 ≠ 1 ∧ ks ≠ [] then descent f ks else none

def start := mul (-1,-2,-2,-5) (inv (-3,4,-1,1))
def unit : Mat := (2-3,2,-3,2+3)

def walk (s : Mat) : Nat → Mat
  | 0 => start
  | n+1 => mul s (walk s n)

def orbit : Int → Mat
  | .ofNat n => walk unit n
  | .negSucc n => walk (inv unit) (n+1)

def score (v : Mat) : Nat × Nat × Nat :=
  let a := v.1.natAbs
  let b := v.2.1.natAbs
  let c := v.2.2.1.natAbs
  let d := v.2.2.2.natAbs
  (a*a+b*b+c*c+d*d,max (max a b) (max c d),a+b+c+d)

def better (u v : Mat) : Prop :=
  (score u).1 < (score v).1 ∧ (score u).2.1 < (score v).2.1 ∧
  (score u).2.2 < (score v).2.2

theorem big (v : Mat) (hb : 20 ≤ v.2.1) : better (orbit (-2)) v := by
  have h : 20 ≤ v.2.1.natAbs := by omega
  have m := Nat.mul_le_mul h h
  change 63 < (score v).1 ∧ 6 < (score v).2.1 ∧ 13 < (score v).2.2
  simp only [score]
  omega

theorem right (n : Nat) :
    20 ≤ (walk unit n).2.2.2 ∧ (walk unit n).2.1 ≤ (walk unit n).2.2.2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 20 ≤ -3 * (walk unit n).2.1 + 5 * (walk unit n).2.2.2 ∧
      -1 * (walk unit n).2.1 + 2 * (walk unit n).2.2.2 ≤
      -3 * (walk unit n).2.1 + 5 * (walk unit n).2.2.2
    omega

theorem left (n : Nat) :
    let m := walk (inv unit) (n+3)
    20 ≤ m.2.1 ∧ 0 ≤ m.2.2.2 ∧ m.2.2.2 ≤ m.2.1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let x := (walk (inv unit) (n+3)).2.1
    let y := (walk (inv unit) (n+3)).2.2.2
    change 20 ≤ x ∧ 0 ≤ y ∧ y ≤ x at ih
    change 20 ≤ 5*x + -2*y ∧ 0 ≤ 3*x + -1*y ∧ 3*x + -1*y ≤ 5*x + -2*y
    omega

theorem sharp :
    trace (-3,3,-2) [-2,2] = some ((1,1,-2),(-1,-2,-2,-5)) ∧
    trace (1,-5,22) [-1,-2,-2,-2] = some ((1,1,-2),(-3,4,-1,1)) ∧
    act (-3,3,-2) start = (1,-5,22) ∧
    act (-3,3,-2) unit = (-3,3,-2) ∧
    det start = 1 ∧ det unit = 1 ∧
    score (orbit (-2)) = (63,6,13) ∧
    ∀ e : Int, e ≠ -2 → better (orbit (-2)) (orbit e) := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  intro e he
  cases e with
  | ofNat n =>
    cases n with
    | zero =>
      change 63 < 687 ∧ 6 < 23 ∧ 13 < 43
      decide
    | succ n =>
      apply big
      have h := right n
      change 20 ≤ -1 * (walk unit n).2.1 + 2 * (walk unit n).2.2.2
      omega
  | negSucc n =>
    cases n with
    | zero =>
      change 63 < 70 ∧ 6 < 7 ∧ 13 < 14
      decide
    | succ n =>
      cases n with
      | zero => exact False.elim (he rfl)
      | succ n => exact big _ (left n).1

end GaussTwo
