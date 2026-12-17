module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
/-!
# Four moves and the price of separation

A step flips the addressed bit. A missing destination stops the machine.
Unit gain is required on every edge, and span covers every pair of states.
Run tracks memory. Path forgets memory between successive arcs.
-/
noncomputable section
namespace Gap
variable {k : ℕ}
inductive Q (k : ℕ)
| s
| a (i : Fin k)
| b (i : Fin k)
| c (i : Fin k)
| d (i : Fin k)
open Q
abbrev Bit (k : ℕ) := Fin (k+1)
abbrev Mem (k : ℕ) := Bit k → Bool
def addr : Q k → Bit k
| s => 0
| a i | b i | d i => i.castSucc
| c i => i.succ
def dest : Q k → Bool → Option (Q k)
| s, false => some s
| s, true => if h : 0 < k then some (a ⟨0,h⟩) else none
| a i, false => some (d i)
| a i, true => some (b i)
| b i, true => some (c i)
| c i, false => some (a i)
| d i, false => if h : i.val+1 < k then some (a ⟨_,h⟩) else some s
| _, _ => none
def flip (x : Mem k) (i : Bit k) : Mem k :=
  Function.update x i (!x i)
def UnitGain (R : Q k → Mem k → ℝ) :=
  ∀ q x r, dest q (x (addr q)) = some r → R q x + 1 ≤ R r (flip x (addr q))
def Span (R : Q k → Mem k → ℝ) (v : ℝ) :=
  ∀ q x r y, R q x - R r y ≤ v
def sep (J : Q k → ℝ) (F : Mem k → ℝ) := fun q x => J q + F x
def w (n : ℕ) : ℝ := 4*2^n-3
def price (n : ℕ) : ℝ := 12*2^n-3*(n:ℝ)-11
def field (x : Mem k) : ℝ := ∑ i, if x i then w i.val else 0
inductive Run : ℕ → Q k → Mem k → Prop
| nil (q x) : Run 0 q x
| step {q x r n} : dest q (x (addr q)) = some r →
    Run n r (flip x (addr q)) → Run (n+1) q x

inductive Path : Q k → Q k → Prop
| refl (q) : Path q q
| arc {q r} (t) : dest q t = some r → Path q r
| join {q r u} : Path q r → Path r u → Path q u


/-- The best score with access to the addressed bit matches the longest run.
The separated optimum ranges over all memory functions. -/
theorem separation (hk : 3 ≤ k) :
    (∀ v : ℝ, (∃ (J : Q k → ℝ) (F : Mem k → ℝ),
      UnitGain (sep J F) ∧ Span (sep J F) v) ↔ price k ≤ v) ∧
    (∃ (q : Q k) (x : Mem k), Run 4 q x) ∧
    (∀ (q : Q k) x n, Run n q x → n ≤ 4) ∧
    (∃ K : Q k → Bool → ℝ, UnitGain (fun q x => K q (x (addr q))) ∧
      Span (fun q x => K q (x (addr q))) 4) ∧
    (∀ (R : Q k → Mem k → ℝ) (v : ℝ), UnitGain R → Span R v → 4 ≤ v) ∧
    (∀ q r : Q k, Path q r) :=
  by sorry

/-- Equality fixes the memory function up to translation across control tables. -/
theorem rigidity (hk : 3 ≤ k) (J : Q k → ℝ) (F : Mem k → ℝ)
    (g : UnitGain (sep J F)) (h : Span (sep J F) (price k)) :
    ∃ t, ∀ x, F x = t + field x :=
  by sorry

end Gap

/-! General one-register Boolean rules. A rule applies on every background p. -/
namespace Binary
open Matrix Function Finset
variable {Q A : Type} [Fintype Q] [Fintype A] [DecidableEq A] [DecidableEq Q]
variable (rule : Q → A → Bool → Q → Bool → Prop)

abbrev Edge := {e : Q × A × Bool × Q × Bool //
  rule e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2}

def unitAt {X : Type} [DecidableEq X] (a j : X) : ℝ := if j = a then 1 else 0

def row (q : Q) (z : A) (i : Bool) (r : Q) (j : Bool) (n : Q ⊕ A) : ℝ :=
  unitAt (.inl r) n - unitAt (.inl q) n +
    ((if j then unitAt (.inr z) n else 0) - (if i then unitAt (.inr z) n else 0))

def gain : Matrix (Edge rule) (Q ⊕ A) ℝ := Matrix.of fun e =>
  row e.val.1 e.val.2.1 e.val.2.2.1 e.val.2.2.2.1 e.val.2.2.2.2

def bit (v : Q ⊕ A → ℝ) (z : A) (b : Bool) := if b then v (.inr z) else 0

def valid (J : Q → ℝ) (F : (A → Bool) → ℝ) :=
  ∀ q z i r j, rule q z i r j → ∀ p : A → Bool,
    J q + F (update p z i) + 1 ≤ J r + F (update p z j)

def total (f : A → Bool → ℝ) (p : A → Bool) := ∑ z, f z (p z)

/-- Supporting bound for Boolean rules. The witness may use new control scores. -/
theorem upper (J : Q → ℝ) (F : (A → Bool) → ℝ) (h : valid rule J F) :
    (gain rule).rank ≤ Fintype.card Q + Fintype.card A ∧
    ∃ v : Q ⊕ A → ℝ, valid rule (fun q => v (.inl q)) (total (bit v)) ∧
      (∀ n, |v n| ≤ 2^(gain rule).rank) ∧
      ∀ q r x y, v (.inl q) + total (bit v) x - (v (.inl r) + total (bit v) y) ≤
        (Fintype.card A + 2 : ℝ) * 2^(gain rule).rank :=
  by sorry
end Binary
