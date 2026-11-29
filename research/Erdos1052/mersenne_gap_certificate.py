"""Write a standalone Lean certificate for every subset of the eight small Mersenne roots.

Usage: python3 mersenne_gap_certificate.py > /path/to/MersenneGap.lean
The default file includes the chain lemmas, checker, certificates, and final gap theorem.
Use --cases-only to generate the separate mersenne_gap_cases import instead.
"""
import argparse
from fractions import Fraction
from functools import cache
from math import prod
from pathlib import Path
import subprocess

from mersenne_chain_search import possible_prime

ROOTS = tuple(2**k - 1 for k in (2, 3, 5, 7, 13, 17, 19, 31))
CAP = (1 + Fraction(1, 2**30)) / (1 - Fraction(1, 2**35))


@cache
def divisor(n):
    if possible_prime(n):
        return 0
    candidates = subprocess.check_output(["factor", str(n)], text=True).split(":")[1].split()
    d = int(candidates[0])
    assert 1 < d < n and n % d == 0
    return d


def certificate(cells, low, high, depth=0):
    if (prod(cells) * low.denominator < low.numerator << depth
            or prod(v - 1 for v in cells) * high.denominator > high.numerator << depth):
        return 'G'
    assert depth < 160, cells
    i = min(range(len(cells)), key=cells.__getitem__)
    v = 2 * cells[i]
    d = divisor(v - 1)

    def child(new):
        return certificate(cells[:i] + (new,) + cells[i+1:], low, high, depth+1)

    even = child(v)
    odd = 'G' if d else child(v - 1)
    return f'(F {i} {d} {even} {odd})'


def main():
    folder = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cases-only', action='store_true')
    cases_only = parser.parse_args().cases_only
    checker = (folder / 'dyadic_boxes.lean').read_text()
    if cases_only:
        print(checker)
    else:
        print((folder / 'one_chain.lean').read_text())
        print(checker.removeprefix('import Mathlib'))
    print('''
namespace OMA.DyadicBoxes.Mersenne
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
local notation "G" => Cert.gap
local notation "F" => Cert.fork

def band (rs : List ℕ) : Band :=
  let n := (rs.map (·+1)).prod
  ⟨n,2,n*(2^30+1)*2^35,2*2^30*(2^35-1)⟩

def Excluded (rs : List ℕ) : Prop := ∀ xs : List ℚ, List.Forall₂ Fits rs xs →
  ¬ (((band rs).lowNum:ℚ) ≤ xs.prod*(band rs).lowDen ∧
     xs.prod*(band rs).highDen ≤ ((band rs).highNum:ℚ))

theorem excluded_of_check {rs : List ℕ} {c : Cert} (ok : check (band rs) c rs 1 = true) :
    Excluded rs := by
  intro xs fits h
  exact sound (band rs) c ok fits (by simpa using h.1) (by simpa using h.2)
''')
    lists = []
    for mask in range(256):
        roots = tuple(r for i, r in enumerate(ROOTS) if mask & (1 << i))
        lists.append(str(list(roots)))
        low = Fraction(prod(p + 1 for p in roots), 2)
        term = certificate(roots, low, low * CAP)
        print(f'private def cert{mask} : Cert := {term}')
        print(f'private theorem case{mask} : Excluded {lists[-1]} := '
              f'excluded_of_check (c := cert{mask}) (by decide +kernel)')
    all_sets = '[' + ','.join(lists) + ']'
    print(f'theorem all_subsets : ∀ rs ∈ ({list(ROOTS)} : List ℕ).sublists, Excluded rs := by')
    print(f'  have sets : ({list(ROOTS)} : List ℕ).sublists = {all_sets} := by decide +kernel')
    print('  rw [sets]')
    term = '(by simp)'
    for mask in reversed(range(256)):
        term = f'(List.forall_mem_cons.mpr ⟨case{mask},{term}⟩)'
    print('  exact ' + term)
    print('end OMA.DyadicBoxes.Mersenne\n#print axioms OMA.DyadicBoxes.Mersenne.all_subsets')

    if not cases_only:
        final = (folder / 'mersenne_gap.lean').read_text()
        print(final.removeprefix('import one_chain\nimport mersenne_gap_cases\n'))


if __name__ == '__main__':
    main()
