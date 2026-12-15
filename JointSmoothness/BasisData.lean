module

public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith

/-!
# Thinning the colours in reflected sign and smoothness laws

The definitions are repeated in the independent statement file. This module
keeps the import order and compiler-generated proof names consistent.
-/

open Finset Real Filter
open scoped Classical Topology ContDiff
noncomputable section
namespace JointSmoothness
@[expose] public section
variable {α β γ Ω ι V : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype Ω]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] {s k : ℕ}

/-- Counts of distinguishable objects receiving a given colour. -/
def hits (a : Fin k → Fin s) (j : Fin s) := #{i | a i=j}

/-- Unnormalised joint factorial moment of the named colours. -/
def total (k : ℕ) (t : Finset (Fin s)) :=
  ∑ a : Fin k → Fin s,∏ j ∈ t,hits a j

/-- The marking weight. A missing colour kills the product. -/
def weight (θ : ℝ) (a : Fin k → Fin s) :=
  ∏ j,(hits a j : ℝ)*θ^(hits a j-1)

/-- Dividing the descending factorial by the alphabet size to its order. -/
def q (θ : ℝ) (s k : ℕ) := (k.descFactorial s:ℝ)/s^s * θ^(k-s)

/-- The selected colour contributes one distinguished occurrence. -/
def mark (θ : ℝ) (n : ℕ) := (n:ℝ)*θ^(n-1)

/-- Exactly the colours in T are active. Among them the subset U is
marked. Only active colours incur damping. -/
def value (θ : ℝ) (u : Finset (Fin s)) (a : Fin k → Fin s) (j : Fin s) :=
  if j∈u then mark θ (hits a j) else θ^hits a j

/-- Mark only the subset U and damp all colours in T. -/
def partialWeight (θ : ℝ) (t u : Finset (Fin s)) (a : Fin k → Fin s) :=
  ∏ j∈t,value θ u a j

/-- Weight of an assignment with the inactive colours simply ignored. -/
def thinned (θ : ℝ) (t : Finset (Fin s)) (a : Fin k → Fin s) :=
  ∏ j∈t,mark θ (hits a j)

/-- Total over all independent assignments of k objects to s colours. -/
def aggregate (θ : ℝ) (t u : Finset (Fin s)) (k : ℕ) :=
  ∑ a : Fin k → Fin s, partialWeight θ t u a

/-- Descending factorial with the residual damping. -/
def falling (D : ℝ) (k m : ℕ) := (k.descFactorial m:ℝ)*D^(k-m)

/-- Effective damping when m of s equally likely colours are active. -/
def damping (θ : ℝ) (s m : ℕ) := 1-(1-θ)*m/s

/-- The occupancy penalty, before restoring the harmonic masses. -/
def penalty (θ : ℝ) (s m k : ℕ) :=
  (k.descFactorial m:ℝ)/s^m * (damping θ s m)^(k-m)

/-- Uniform expectation on a finite type. -/
def uniformMean {α : Type} [Fintype α] (f : α → ℝ) := (∑ x,f x)/Fintype.card α

/-- Dispatch just the objects in X to their colours. -/
def picked (θ : ℝ) (t : Finset (Fin s)) (X : Finset α) (a : α → Fin s) :=
  thinned θ t (fun i : Fin X.card => a (X.equivFin.symm i))

/-- Collect objects which divide an integer, once each. -/
def objects (p : α → ℕ) (n : ℕ) := univ.filter fun i => p i∣n

/-- Two-site product for one prime block. -/
def doubleWeight (θ : ℝ) (t : Finset (Fin s)) (p : α → ℕ) (u v : ℕ) (a : α → Fin s) :=
  picked θ t (objects p u) a*picked θ t (objects p v) a

/-- Expected weight of the two sites in one block. -/
def doubleMean (θ : ℝ) (t : Finset (Fin s)) (p : α → ℕ) (u v : ℕ) :=
  penalty θ s t.card (objects p u).card * penalty θ s t.card (objects p v).card

/-- Inverse cost after normalizing by an ideal mass H/s in each
active colour. D denotes the effective damping. -/
def expense (H D : ℝ) (m k : ℕ) := H^m/((k.descFactorial m:ℝ)*D^(k-m))

/-- Limiting cost at scaled object and active-colour counts. -/
def rate (D x z : ℝ) := z+(x-z)*log ((x-z)/D)-x*log x

/-- Limit of the two summands and two block costs, when the number
of active colours is half the harmonic mass and the palette has size
asymptotic to twice that mass. -/
def limitCost : ℝ := (4/25)*(1+log (512/769))

/-- Number of all colours when m of them are active. -/
def palette (m : ℕ) := 4*m-8

/-- Effective damping at the chosen palette size. -/
def thinD (m : ℕ) := damping (1/256) (palette m) m

/-- Range for the mass parameter after rounding. -/
def band (H : ℝ) (m : ℕ) := 8≤m ∧ (2*m-3:ℝ)≤H ∧ H≤(2*m+1:ℝ)

/-- Retained counts within the indicated tolerance of the limiting ratio. -/
def central (H : ℝ) (m k : ℕ) (v : ℝ) := m<k ∧ |(k:ℝ)/H-m/H-1/2|≤v

/-- Joint normalization factor for both sites of one prime block. -/
def pairPrice (H : ℝ) (m k l : ℕ) :=
  expense H (thinD m) m k * expense H (thinD m) m l

/-- The reduced representatives strictly between zero and the modulus. -/
def primitiveResidues (T : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 T).filter (fun u => u.Coprime T)

/-- A predicate that depends only on the residue class modulo M. -/
def periodic (M : ℕ) (P : ℕ → Prop) := ∀ n m, n ≡ m [MOD M] → (P n ↔ P m)

/-- Number of accepted representatives between zero and N minus one. -/
def resHits (N : ℕ) (P : ℕ → Prop) := #{n ∈ range N | P n}

/-- Test on one square modulus, defined periodically beyond the total. -/
def passes (N p n : ℕ) := ¬p^2∣n ∧ ¬ n ≡ N [MOD p^2]

/-- Test all prescribed square moduli. -/
def safe (N : ℕ) (S : Finset ℕ) (n : ℕ) := ∀ p∈S,passes N p n

/-- The product of the prescribed square moduli. -/
def period (S : Finset ℕ) := ∏ p∈S,p^2

/-- Number of excluded residues in a square period. -/
def forbidden (N p : ℕ) := if p^2∣N then 1 else 2

/-- Local density for one prime. -/
def factor (N p : ℕ) : ℝ := 1 - (forbidden N p:ℝ)/(p:ℝ)^2

/-- The finite squarefree Euler product. -/
def density (N z : ℕ) := ∏ p∈z.primesLE,factor N p

/-- Euler product in increasing order of the primes. -/
def singular (N : ℕ) := ⨅ z,density N z

/-- Positive integers up to N divisible by at least one prescribed modulus. -/
def strikes (N : ℕ) (S : Finset ℕ) (d : ℕ → ℕ) :=
  S.biUnion fun p => {n ∈ Ioc 0 N | d p ∣ n}

/-- All integers up to N divisible by the square of an integer greater than z. -/
def squareTail (N z : ℕ) := strikes N (Ioc z N) (fun k => k^2)

/-- Both reflected integers are squarefree. -/
def pairFree (N n : ℕ) := Squarefree n ∧ Squarefree (N-n)

/-- Discrepancy of the actual Möbius second moments against the moving main term. -/
def weightedError (f : ℝ → ℝ) (N : ℕ) :=
  (∑ n∈Ioo 0 N, f (n/N)*((ArithmeticFunction.moebius n:ℝ)^2*
    (ArithmeticFunction.moebius (N-n):ℝ)^2))/N - singular N * ∫ t in (0:ℝ)..1, f t

/-- The entire part supported on primes up to B, including all their multiplicities. -/
def small (B : ℝ) (n : ℕ) : ℕ :=
  (n.primeFactorsList.filter (fun p : ℕ => (p:ℝ) ≤ B)).prod

/-- Liouville with the two local factors computed on the small part. -/
def corrected (u : ℕ → ℤ) (B : ℝ) (n : ℕ) :=
  ArithmeticFunction.liouville n * u (small B n) * ArithmeticFunction.liouville (small B n)

/-- Multiplicativity on coprime arguments, with normalization at one. -/
def ordinary (u : ℕ → ℤ) := u 1 = 1 ∧ ∀ n m : ℕ, n.Coprime m → u (n*m) = u n * u m

/-- Only prime deviations above the cutoff and below the range end can matter. -/
def badPrimes (u : ℕ → ℤ) (B : ℝ) (N : ℕ) :=
  N.primesLE.filter (fun p : ℕ => B < (p:ℝ) ∧ u p ≠ -1)

/-- Disagreements with the correction on positive integers up to and including N. -/
def errors (u : ℕ → ℤ) (B : ℝ) (N : ℕ) :=
  {n∈Ioc 0 N | u n ≠ corrected u B n}

/-- The product of the selected primes. -/
def modulus (D : Finset ℕ) := ∏ p∈D,p

/-- The harmonic sum of a finite set. -/
def reciprocalMass (P : Finset ℕ) := ∑ p∈P,1/(p:ℝ)

/-- The same sum after a Rankin tilt. -/
def tilted (P : Finset ℕ) (t : ℝ) := ∑ p∈P,(p:ℝ)^t/p

/-- Boolean finite difference of a test at the empty set. -/
def difference (F : Finset ℕ → ℝ) (D : Finset ℕ) :=
  ∑ E∈D.powerset,(-1:ℝ)^(#D-#E)*F E

/-- The subset of observed primes dividing the argument. -/
def supportAt (P : Finset ℕ) (n : ℕ) := {p∈P | p∣n}

/-- Mass of a subset when each prime is drawn independently with probability 1/p. -/
def bernoulli (P D : Finset ℕ) : ℝ :=
  (∏ p∈D,1/(p:ℝ)) * ∏ p∈P\D,(1-1/(p:ℝ))

/-- Ordinary proportion whose distinct prime count satisfies an event. -/
def frequency (N : ℕ) (P : Finset ℕ) (E : ℕ → Prop) :=
  (#{n∈Ioc 0 N | E #(supportAt P n)}:ℝ)/N

/-- A positive sign is encoded by true. -/
def signOf (a : Bool) : ℝ := if a then 1 else -1

/-- State indicator at one summand. -/
def state (i σ x a : Bool) : ℝ := if x=i ∧ a=σ then 1 else 0

/-- Proposed mass for the smoothness flag. -/
def chance (i : Bool) (r : ℝ) : ℝ := if i then r else 1-r

/-- The three source tests in Section 8. -/
def source (r : ℝ) (x a : Bool) (l : Fin 3) : ℝ :=
  if l=0 then (if x then 1 else 0)-r else
  if l=1 then signOf a else if x then signOf a else 0

/-- The four permitted terminal tests. -/
def target (x a : Bool) (l : Fin 4) : ℝ :=
  if l=0 then 1 else if l=1 then (if x then 1 else 0) else
  if l=2 then signOf a else if x then signOf a else 0

/-- Coefficients for twice a centred state indicator. -/
def leftCoeff (i σ : Bool) (l : Fin 3) :=
  if l=0 then signOf i else if l=1 then (if i then 0 else signOf σ) else signOf i * signOf σ

/-- Coefficients for twice a raw state indicator. -/
def rightCoeff (i σ : Bool) (l : Fin 4) : ℝ :=
  if l=0 then (if i then 0 else 1) else if l=1 then signOf i else
  if l=2 then (if i then 0 else signOf σ) else signOf i * signOf σ

/-- Fifteen tested moments. The outer masks and all normalization can be included in w. -/
def moments (U : Finset ι) (w : ι → ℝ) (x a y b : ι → Bool) (r u E : ℝ) :=
    (∀ l m, |∑ n∈U,w n*source r (x n) (a n) l*target (y n) (b n) m|≤E) ∧
    (∀ m, |∑ n∈U,w n*source u (y n) (b n) m|≤E)

/-- The real smooth test class with compact support inside the open unit interval. -/
def interiorTest (f : ℝ → ℝ) :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Ioo 0 1

/-- The model mass of a test on the unit interval. -/
def area (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, f t

/-- Open, closed and half-open intervals are treated simultaneously. -/
def between (a b : ℝ) (I : Set ℝ) :=
  0≤a ∧ a≤b ∧ b≤1 ∧ Set.Ioo a b ⊆ I ∧ I ⊆ Set.Icc a b

/-- The grid includes zero and one. -/
def gridPoint {K : ℕ} (j : Fin (K+1)) := (j.val:ℝ)/K

/-- The normalized grid sum at positive integers strictly below the total. -/
def discrete (N : ℕ) (f : ℝ → ℝ) := (∑ n∈Ioo 0 N,f (n/N))/N

/-- Sample against a real weight, including the normalization by the outer total. -/
def sample (N : ℕ) (h : ℕ → V) (f : ℝ → ℝ) :=
  (1/(N:ℝ)) • ∑ n∈Ioo 0 N, f (n/N) • h n

/-- Uniform convergence for each fixed smooth test. Neither the constants nor the weights
are required to have pointwise limits. -/
def smoothArrays (h : ℕ → ι → ℕ → V) (v : ℕ → ι → V) :=
  ∀ f,interiorTest f → ∀ ε : ℝ,0<ε → ∀ᶠ N in atTop,∀ j,
    dist (sample N (h N j) f) (area f • v N j) ≤ ε

/-- Uniform error on all intervals, including one-point sets and either endpoint convention. -/
def intervalArrays (h : ℕ → ι → ℕ → V) (v : ℕ → ι → V) :=
  ∀ ε : ℝ,0<ε → ∀ᶠ N in atTop,∀ j a b I,between a b I →
    dist (sample N (h N j) (I.indicator 1)) ((b-a) • v N j) ≤ ε

/-- The nonprincipal real character modulo three. -/
def chi (n : ℕ) : ℤ := if n%3=0 then 0 else if n%3=1 then 1 else -1

/-- The completely multiplicative sign of the 3-free part, with value zero at zero. -/
def unitSign (n : ℕ) := chi (n/3^n.factorization 3)

/-- Inclusive partial sum starting at zero. -/
def initialSum (f : ℕ → ℤ) (n : ℕ) := ∑ i∈range (n+1),f i

/-- Inclusive unit-sign sum. Its recurrence counts ternary ones. -/
def ones (n : ℕ) := initialSum unitSign n

/-- Ordinary additive convolution including the endpoints. -/
def convolution (f g : ℕ → ℤ) (n : ℕ) := ∑ i∈range (n+1),f i * g (n-i)

/-- Linear smoothing at an integer cutoff. -/
def cesaro (f : ℕ → ℤ) (x : ℕ) := ∑ n∈range x, (x-(n:ℤ))*convolution f f n

end
end JointSmoothness
end
